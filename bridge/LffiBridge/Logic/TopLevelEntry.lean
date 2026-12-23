/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CallSpec.TopLevel
import VerifiedCC.Proof.CStep.HandoffAligned

/-!
# The level invariant of an invocation

Inside an invocation entered from `.wait stk m`, no state is a waiting
state with the empty stack. A call in does not push a frame; an external
call or an `asm` block pushes one non-internal frame (`waitDepth`); a
return to the environment keeps the stack. So, after a trace whose open
invocations number `d` (`invDepth`), a running state's stack has
`waitDepth stk + d` non-internal frames, and a waiting state's one more
(`Lvl`). A waiting state's stack is then never empty.
-/

namespace LffiBridge.Logic.TopLevelEntry

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem
open VerifiedCC.Proof.CStep (waitDepth)

/-- An event that neither opens nor closes an invocation. -/
def NoInv (ev : Event) : Prop :=
  (∀ fa args ops lo top, ev ≠ .callIn fa args ops lo top) ∧ ∀ r sn, ev ≠ .retOut r sn

/-- A state with no memory, and no step. -/
def Term : State → Prop
  | .wrong | .envWrong | .halted | .trapped => True
  | _ => False

/-- **The level invariant**, relative to the waiting depth `w₀` of the
entry's stack, with `d` open invocations inside the entry's. -/
def Lvl (w₀ d : Nat) : State → Prop
  | .stmt _ _ _ S _ | .expr _ _ _ _ S _ | .ret _ _ _ S _ => waitDepth S = w₀ + d
  | .wait S _ => waitDepth S = w₀ + d + 1
  | .emit evs s => Term s ∨ ((∀ ev ∈ evs, NoInv ev) ∧ Lvl w₀ d s)
  | .wrong | .envWrong | .halted | .trapped => True

theorem lvl_term {w₀ d : Nat} {s : State} (h : Term s) : Lvl w₀ d s := by
  cases s <;> simp_all [Term, Lvl]

/-- No state at the level invariant is a waiting state with the empty
stack. -/
theorem lvl_ne_wait_nil {w₀ d : Nat} {s : State} (h : Lvl w₀ d s) : ∀ m, s ≠ .wait [] m := by
  rintro m rfl
  simp [Lvl] at h

theorem volRMW_noInv {T : Target} {P : Program} {r : RExpr} {m : Mem} {evs : List Event} {r' : RExpr} {m' : Mem}
    (h : VolRMW T P r m evs r' m') : ∀ ev ∈ evs, NoInv ev := by
  cases h <;> simp [NoInv]

theorem volStep_noInv {L : Linked} {r : RExpr} {m : Mem} {ev : Event} {r' : RExpr} {m' : Mem}
    (h : VolStep L r m ev r' m') : NoInv ev := by
  cases h <;> simp [NoInv]

theorem atomicVolStep_noInv {L : Linked} {a : Act} {r : RExpr} {m : Mem} {ev : Event} {r' : RExpr} {m' : Mem}
    (h : AtomicVolStep L a r m ev r' m') : NoInv ev := by
  cases h <;> simp [NoInv]

/-- An event that neither opens nor closes an invocation keeps the count. -/
theorem invDepth_noInv {ev : Event} (h : NoInv ev) (d : Nat) (t : List Event) :
    invDepth d (ev :: t) = invDepth d t := by
  obtain ⟨h1, h2⟩ := h
  cases ev <;> first | rfl | exact absurd rfl (h1 _ _ _ _ _) | exact absurd rfl (h2 _ _) | (cases d <;> rfl)

theorem callStep_lvl {L : Linked} {E : EnvSpec} {log e c k a stk m l s} {w₀ d d' : Nat}
    (h : CallStep L E log e c k a stk m l s) (hl : waitDepth stk = w₀ + d)
    (hd : invDepth d l.toList = some d') : Lvl w₀ d' s := by
  cases h <;> simp_all [Lvl, invDepth]

/-- **A step keeps the level invariant**, at the open invocations after
its label. -/
theorem lvl_step {L : Linked} {E : EnvSpec} {log s l s'} {w₀ d d' : Nat} (h : Step L E log s l s')
    (hl : Lvl w₀ d s) (hd : invDepth d l.toList = some d') : Lvl w₀ d' s' := by
  cases h
  case call => exact callStep_lvl ‹CallStep _ _ _ _ _ _ _ _ _ _ _› (by simpa [Lvl] using hl) hd
  case volRMW =>
    simp only [Lvl, Option.toList, invDepth, Option.some.injEq] at hl hd ⊢
    subst hd
    exact .inr ⟨volRMW_noInv ‹_›, by simpa using hl⟩
  case emitCons =>
    simp only [Lvl] at hl ⊢
    rcases hl with hl | ⟨hn, hl⟩
    · exact .inl hl
    · have h1 := hn _ (List.mem_cons_self ..)
      simp only [Option.toList, invDepth_noInv h1, invDepth, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨fun ev hev => hn ev (List.mem_cons_of_mem _ hev), hl⟩
  case emitNil =>
    simp only [Lvl, Option.toList, invDepth, Option.some.injEq] at hl hd ⊢
    subst hd
    rcases hl with hl | ⟨-, hl⟩
    · exact lvl_term hl
    · exact hl
  case vol =>
    simp only [Lvl, Option.toList, invDepth_noInv (volStep_noInv ‹_›), invDepth, Option.some.injEq] at hl hd ⊢
    subst hd; simpa using hl
  case atomicVol =>
    simp only [Lvl, Option.toList, invDepth_noInv (atomicVolStep_noInv ‹_›), invDepth, Option.some.injEq] at hl hd ⊢
    subst hd; simpa using hl
  all_goals first
    | (simp_all [Lvl, invDepth, Term]; done)
    | (simp_all [Lvl, invDepth]; omega)
    | (split <;> simp_all [Lvl, invDepth])
    | (rcases d with _ | d <;> simp_all [Lvl, invDepth] <;> omega)

/-- The count after a concatenation. -/
theorem invDepth_append : ∀ (t₁ t₂ : List Event) (d : Nat),
    invDepth d (t₁ ++ t₂) = (invDepth d t₁).bind (invDepth · t₂)
  | [], _, _ => rfl
  | ev :: t, t₂, d => by
    cases ev <;> cases d <;> simp [invDepth, invDepth_append t t₂]

theorem term_no_step {L : Linked} {E : EnvSpec} {log : List Event} {s : State} {l : Option Event} {s' : State}
    (h : Term s) : ¬ Step L E log s l s' := by
  intro hs
  cases s <;> simp only [Term] at h <;> cases hs

theorem no_silent_wait_nil {L : Linked} {E : EnvSpec} {log : List Event} {m : Mem} {s' : State} :
    ¬ Step L E log (.wait [] m) none s' := by
  intro h
  cases h

theorem silent_wait {L : Linked} {E : EnvSpec} {log : List Event} {stk : List Frame} {m : Mem} {s' : State}
    (h : Step L E log (.wait stk m) none s') : s' = .wait stk m ∨ s' = .trapped := by
  cases h <;> simp

/-! ### Executions -/

section

variable {σ ε : Type} {T : LTS σ ε}

theorem star_cons_split {x z : σ} {ev : ε} {t : List ε} (h : Star T x (ev :: t) z) :
    ∃ y w, Star T x [] y ∧ T.step y (some ev) w ∧ Star T w t z := by
  generalize ht : ev :: t = tr at h
  induction h with
  | refl => cases ht
  | @step x x' z l tr' hs hrest ih =>
    cases l with
    | none =>
      obtain ⟨y, w, h1, h2, h3⟩ := ih (by simpa using ht)
      exact ⟨y, w, by simpa using Star.step hs h1, h2, h3⟩
    | some ev' =>
      simp only [Option.toList, List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨x, x', .refl _, hs, hrest⟩

theorem star_append_split : ∀ {x z : σ} (t₁ : List ε) {t₂ : List ε}, Star T x (t₁ ++ t₂) z →
    ∃ y, Star T x t₁ y ∧ Star T y t₂ z
  | x, _, [], _, h => ⟨x, .refl _, h⟩
  | _, _, ev :: t, _, h => by
    obtain ⟨y, w, h1, h2, h3⟩ := star_cons_split h
    obtain ⟨y', h4, h5⟩ := star_append_split t h3
    exact ⟨y', by simpa using h1.trans (Star.step h2 h4), h5⟩

end

theorem star_term {L : Linked} {E : EnvSpec} {x z : State × List Event} {t : List Event}
    (h : Star (openLTS L E) x t z) (hx : Term x.1) : t = [] ∧ z = x := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => exact absurd hs.1 (term_no_step hx)

section

open VerifiedCC.Proof.CallSpec

variable {L : Linked} {c : String → Contract} {a : AsmInfo → AsmContract} {i : Nat → Prop}
  {tl tl' : List Event → SharedView → SharedView → Event → Prop}

/-- **Silent steps carry over**: none starts at a waiting state with the
empty stack, and the top-level caller judges no other. -/
theorem silent_transfer {x y : State × List Event} (h : Star (openLTS L (envWith c a i tl')) x [] y) :
    Star (openLTS L (envWith c a i tl)) x [] y := by
  generalize ht : ([] : List Event) = tr at h
  induction h with
  | refl => exact .refl _
  | @step x x' y l tr' hs _ ih =>
    cases l with
    | some _ => simp at ht
    | none =>
      have hne : ∀ m, x.1 ≠ .wait [] m := by
        intro m hm
        have h' := hs.1
        rw [hm] at h'
        exact no_silent_wait_nil h'
      have hs' : (openLTS L (envWith c a i tl)).step x none x' := ⟨step_tl_of_ne hne hs.1, hs.2⟩
      simpa using Star.step hs' (ih (by simpa using ht))

/-- Before its first event, an execution from a waiting state stays
there, or traps. -/
theorem pre_silent {E : EnvSpec} {stk : List Frame} {m : Mem} {x y : State × List Event}
    (h : Star (openLTS L E) x [] y) (hx : x.1 = .wait stk m) : (y.1 = .wait stk m ∧ y.2 = x.2) ∨ y.1 = .trapped := by
  generalize ht : ([] : List Event) = tr at h
  induction h with
  | refl => exact .inl ⟨hx, rfl⟩
  | @step x x' y l tr' hs hrest ih =>
    cases l with
    | some _ => simp at ht
    | none =>
      have h' := hs.1
      rw [hx] at h'
      rcases silent_wait h' with h₁ | h₁
      · rcases ih h₁ (by simpa using ht) with ⟨h₂, h₃⟩ | h₂
        · exact .inl ⟨h₂, by rw [h₃, hs.2]; simp⟩
        · exact .inr h₂
      · obtain ⟨-, rfl⟩ := star_term hrest (by rw [h₁]; trivial)
        exact .inr h₁

/-- **An execution at the level invariant carries over**, while it stays
inside the invocation: none of its states is a waiting state with the
empty stack. -/
theorem star_lvl {x y : State × List Event} {tr : List Event} (h : Star (openLTS L (envWith c a i tl')) x tr y)
    {w₀ d : Nat} (hl : Lvl w₀ d x.1) (hd : invDepth d tr ≠ none) :
    Star (openLTS L (envWith c a i tl)) x tr y ∧ ∀ d', invDepth d tr = some d' → Lvl w₀ d' y.1 := by
  induction h generalizing d with
  | refl => exact ⟨.refl _, fun d' h => by simp only [invDepth, Option.some.injEq] at h; subst h; exact hl⟩
  | @step x x' y l tr' hs hrest ih =>
    rw [invDepth_append] at hd ⊢
    cases hl₁ : invDepth d l.toList with
    | none => simp [hl₁] at hd
    | some d₁ =>
      simp only [hl₁, Option.bind_some] at hd ⊢
      obtain ⟨h₁, h₂⟩ := ih (lvl_step hs.1 hl hl₁) hd
      exact ⟨Star.step ⟨step_tl_of_ne (lvl_ne_wait_nil hl) hs.1, hs.2⟩ h₁, h₂⟩

/-- **The entry step**: at the empty stack, a call in that the wider
top-level caller permits, at an outcome of its operations, is one the
narrower permits (`ht`); otherwise the step is the environment's violation
or its placement fallback. -/
theorem entry_step {log : List Event} {stk : List Frame} {m : Mem} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    {lo top : Nat} {s' : State}
    (ht : stk = [] → ∀ m₁, m.EnvOps ((envWith c a i tl).area log) ops m₁ →
      tl' (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0) →
      tl (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0))
    (h : Step L (envWith c a i tl') log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    Lvl (waitDepth stk) 0 s' ∧
      (Step L (envWith c a i tl) log (.wait stk m) (some (.callIn fa args ops lo top)) s' ∨ s' = .envWrong ∨
        (s' = .wrong ∧ EnvPlaceStep (envWith c a i tl') (.wait stk m, log) (some (.callIn fa args ops lo top)))) := by
  refine ⟨by cases h <;> simp [Lvl], ?_⟩
  by_cases hs : stk = []
  · subst hs
    cases h
    case envBad => exact .inr (.inl rfl)
    case asmBad => exact .inr (.inl rfl)
    case envPlaceUB => exact .inr (.inr ⟨rfl, _, _, _, _, rfl, rfl, ‹_›, ‹_›, ‹_›⟩)
    case callIn => exact .inl (by apply Step.callIn <;> first | assumption | exact ht rfl _ ‹_› ‹_›)
    case callInVol => exact .inl (by apply Step.callInVol <;> first | assumption | exact ht rfl _ ‹_› ‹_›)
    case callInUB => exact .inl (by apply Step.callInUB <;> first | assumption | exact ht rfl _ ‹_› ‹_›)
  · exact .inl (step_tl_of_ne (fun m' h => hs (by injection h)) h)

/-- The entry's premise on the two top-level callers, at an outcome of its
operations. -/
abbrev EntryOK (tl tl' : List Event → SharedView → SharedView → Event → Prop) (i : Nat → Prop) (stk : List Frame)
    (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) : Prop :=
  stk = [] → ∀ m₁, m.EnvOps ((envWith c a i tl).area log) ops m₁ →
    tl' (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0) →
    tl (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0)

/-- **An execution of the call in the wider environment**, while inside
the call, is one in the narrower, at the level invariant; or its entry was
the environment's violation or its placement fallback, and it ends there. -/
theorem run {stk : List Frame} {m : Mem} {log : List Event} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    {lo top : Nat} {t : List Event} {z : State × List Event}
    (ht : EntryOK (c := c) (a := a) tl tl' i stk m log fa args ops)
    (h : Star (openLTS L (envWith c a i tl')) (.wait stk m, log) (.callIn fa args ops lo top :: t) z)
    (hd : invDepth 0 t ≠ none) :
    (Star (openLTS L (envWith c a i tl)) (.wait stk m, log) (.callIn fa args ops lo top :: t) z ∧
        ∀ d, invDepth 0 t = some d → Lvl (waitDepth stk) d z.1) ∨
      (t = [] ∧ (z.1 = .envWrong ∨
        (z.1 = .wrong ∧ EnvPlaceStep (envWith c a i tl') (.wait stk m, log) (some (.callIn fa args ops lo top))))) := by
  obtain ⟨y, w, h1, h2, h3⟩ := star_cons_split h
  rcases pre_silent h1 rfl with ⟨hy1, hy2⟩ | hy
  · have hy : y = (.wait stk m, log) := Prod.ext hy1 hy2
    subst hy
    obtain ⟨hl, hs | hs | ⟨hs, hp⟩⟩ := entry_step ht h2.1
    · left
      obtain ⟨h4, h5⟩ := star_lvl h3 hl hd
      have h2' : (openLTS L (envWith c a i tl)).step (.wait stk m, log) (some (.callIn fa args ops lo top)) w :=
        ⟨hs, h2.2⟩
      exact ⟨by simpa using (silent_transfer h1).trans (Star.step h2' h4), h5⟩
    · right
      obtain ⟨rfl, rfl⟩ := star_term h3 (by rw [hs]; trivial)
      exact ⟨rfl, .inl hs⟩
    · right
      obtain ⟨rfl, rfl⟩ := star_term h3 (by rw [hs]; trivial)
      exact ⟨rfl, .inr ⟨hs, hp⟩⟩
  · have h' := h2.1
    rw [hy] at h'
    exact absurd h' (term_no_step trivial)

theorem inCall_of_append {t t' : List Event} (h : invDepth 0 (t ++ t') ≠ none) : invDepth 0 t ≠ none := by
  rw [invDepth_append] at h
  intro h'
  simp [h'] at h

/-- `run`, for an execution whose last event is inside the call or closes
it. -/
theorem run_snoc {stk : List Frame} {m : Mem} {log : List Event} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    {lo top : Nat} {t : List Event} {ev : Event} {z : State × List Event}
    (ht : EntryOK (c := c) (a := a) tl tl' i stk m log fa args ops)
    (h : Star (openLTS L (envWith c a i tl')) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [ev]) z)
    (hd : invDepth 0 t ≠ none) :
    Star (openLTS L (envWith c a i tl)) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [ev]) z := by
  obtain ⟨y, h1, h2⟩ := star_append_split _ h
  rcases run ht h1 hd with ⟨h3, h4⟩ | ⟨-, hz⟩
  · obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp hd
    obtain ⟨y', w, h5, h6, h7⟩ := star_cons_split h2
    obtain ⟨h8, h9⟩ := star_lvl h5 (h4 d hd') (by simp [invDepth])
    have hl := h9 d rfl
    have h6' : (openLTS L (envWith c a i tl)).step y' (some ev) w :=
      ⟨step_tl_of_ne (lvl_ne_wait_nil hl) h6.1, h6.2⟩
    simpa using h3.trans (h8.trans (Star.step h6' (silent_transfer h7)))
  · exfalso
    rcases hz with hz | ⟨hz, -⟩ <;> exact absurd (star_term h2 (by rw [hz]; trivial)).1 (by simp)

end

end LffiBridge.Logic.TopLevelEntry

open LffiBridge.Logic.TopLevelEntry VerifiedCC.Proof.CallSpec VerifiedCC.Sem VerifiedCC.C in
open VerifiedCC.Proof.CStep (waitDepth) in
/-- **A binding proved for one top-level caller holds for another that
agrees with it at the binding's own entry** (lean-verified-c-compiler
#1181): with the same contracts of the external functions and `asm`
blocks and the same image area, if, at an entry the binding covers (a
well-formed memory, the symbol at the call's address, `spec.pre` of the
call, an outcome of its operations), the top-level caller of `E'`
permitting the call in implies `E`'s permitting it, then `CImplementsFrom
L E Inv sym spec` gives `CImplementsFrom L E' Inv sym spec`.

The top-level caller's contract is read only at the empty stack
(`ContractOK`). Inside the call no state is a waiting state with the
empty stack (`Lvl`), so every step there is the same in both
environments; the entry itself is covered by `ht`, or is the
environment's violation or its placement fallback in `E'`, which the
obligations excuse or which ends the execution. After the call's
matching return, the obligations read only that return's state. -/
theorem VerifiedCC.C.CImplementsFrom.topLevel_entry {L : Linked} {E E' : EnvSpec} {Inv : Mem → Prop} {sym : Sym}
    {spec : CallSpec} (h : CImplementsFrom L E Inv sym spec) (hc : E'.contract = E.contract) (ha : E'.asm = E.asm)
    (hi : E'.imageArea = E.imageArea)
    (ht : ∀ m log fa args ops m₁, MInv m → SymAddr L E m ops sym fa →
      spec.pre ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ → m.EnvOps (E.area log) ops m₁ →
      E'.topLevel (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0) →
      E.topLevel (Event.eraseLog (m₁.histView log)) m₁.lastView m₁.sharedView (.callIn fa args ops 0 0)) :
    CImplementsFrom L E' Inv sym spec := by
  obtain ⟨c, a, i, tl⟩ := E
  obtain ⟨c', a', i', tl'⟩ := E'
  simp only at hc ha hi ht
  subst c' a' i'
  intro stk m log fa args ops lo top hs hm hinv hsym hok hpre hadm
  have ht' : EntryOK (c := c) (a := a) tl tl' i stk m log fa args ops :=
    fun _ m₁ hops => ht m log fa args ops m₁ hm hsym hpre hops
  have hok' : ∃ m₁, m.EnvOps ((envWith c a i tl).area log) ops m₁ ∧
      ContractOK L (envWith c a i tl) log m₁ stk (.callIn fa args ops lo top) := by
    obtain ⟨m₁, hops, hk⟩ := hok
    refine ⟨m₁, hops, ?_⟩
    by_cases hs0 : stk = []
    · subst hs0
      exact ht' rfl m₁ hops hk
    · exact (contractOK_tl_of_ne hs0).mp hk
  obtain ⟨tot, keep⟩ := h stk m log fa args ops lo top hs hm hinv hsym hok' hpre hadm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `safe`
    intro t c₀ l c₁ hst hxy hin hub
    rcases t with _ | ⟨e, t⟩
    · obtain ⟨t', ht1, hic⟩ := hin
      cases l with
      | none => simp at ht1
      | some ev =>
        simp only [Option.toList, List.nil_append, List.cons.injEq] at ht1
        obtain ⟨rfl, rfl⟩ := ht1
        rcases pre_silent hst rfl with ⟨hc1, hc2⟩ | hc0
        · have : c₀ = (.wait stk m, log) := Prod.ext hc1 hc2
          subst this
          obtain ⟨-, hs' | hs' | ⟨-, hp⟩⟩ := entry_step ht' hxy.1
          · exact tot.safe [] _ _ _ (silent_transfer hst) ⟨hs', hxy.2⟩ ⟨[], rfl, hic⟩ hub
          · exfalso
            have hub' : match c₁.1 with | .wrong => True | _ => False := hub
            rw [hs'] at hub'
            exact hub'
          · exact hp
        · have h' := hxy.1
          rw [hc0] at h'
          exact absurd h' (term_no_step trivial)
    · obtain ⟨t', ht1, hic⟩ := hin
      simp only [List.cons_append, List.cons.injEq] at ht1
      obtain ⟨rfl, rfl⟩ := ht1
      rcases run ht' hst (inCall_of_append hic) with ⟨h3, h4⟩ | ⟨-, hz⟩
      · obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp (inCall_of_append hic)
        exact tot.safe _ _ _ _ h3 ⟨step_tl_of_ne (lvl_ne_wait_nil (h4 d hd')) hxy.1, hxy.2⟩ ⟨_, rfl, hic⟩ hub
      · exfalso
        have h' := hxy.1
        rcases hz with hz | ⟨hz, -⟩ <;> rw [hz] at h' <;> exact absurd h' (term_no_step trivial)
  · -- `noStuck`
    intro t c₁ hst hin hstk
    rcases run ht' hst hin with ⟨h3, -⟩ | ⟨-, hz | ⟨hz, -⟩⟩
    · exact tot.noStuck t c₁ h3 hin (stuck_of_tl hstk)
    · exact hstk.2.2.2.1 (by show match c₁.1 with | .envWrong => True | _ => False; rw [hz]; trivial)
    · exact hstk.2.1 (by show match c₁.1 with | .wrong => True | _ => False; rw [hz]; trivial)
  · -- `ret`
    intro t r sn c₁ stk' m' hst hd hc₁
    exact tot.ret t r sn c₁ stk' m' (run_snoc ht' hst (by rw [hd]; simp)) hd hc₁
  · -- `halt`
    intro t c₀ l c₁ hst hxy hin hc₁
    rcases run ht' hst (inCall_of_append hin) with ⟨h3, h4⟩ | ⟨-, hz⟩
    · obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp (inCall_of_append hin)
      exact tot.halt t c₀ l c₁ h3 ⟨step_tl_of_ne (lvl_ne_wait_nil (h4 d hd')) hxy.1, hxy.2⟩ hin hc₁
    · exfalso
      have h' := hxy.1
      rcases hz with hz | ⟨hz, -⟩ <;> rw [hz] at h' <;> exact absurd h' (term_no_step trivial)
  · -- `trap`
    intro t c₀ l c₁ hst hxy hin hc₁
    rcases run ht' hst (inCall_of_append hin) with ⟨h3, h4⟩ | ⟨-, hz⟩
    · obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.mp (inCall_of_append hin)
      exact tot.trap t c₀ l c₁ h3 ⟨step_tl_of_ne (lvl_ne_wait_nil (h4 d hd')) hxy.1, hxy.2⟩ hin hc₁
    · exfalso
      have h' := hxy.1
      rcases hz with hz | ⟨hz, -⟩ <;> rw [hz] at h' <;> exact absurd h' (term_no_step trivial)
  · -- `total`
    intro c₁ hst x hin hprog
    rcases run ht' hst (by simp [invDepth]) with ⟨h3, h4⟩ | ⟨-, hz⟩
    · have hlv : ∀ n d, invDepth 0 (x.traceUpTo n) = some d → Lvl (waitDepth stk) d (x.st n).1 := by
        intro n
        induction n with
        | zero =>
          intro d hd
          simp only [InfExec.traceUpTo_zero, invDepth, Option.some.injEq] at hd
          subst hd
          rw [x.start]
          exact h4 0 rfl
        | succ n ih =>
          intro d hd
          rw [InfExec.traceUpTo_succ, invDepth_append] at hd
          cases hn : invDepth 0 (x.traceUpTo n) with
          | none => simp [hn] at hd
          | some d₀ =>
            simp only [hn, Option.bind_some] at hd
            exact lvl_step (x.steps n).1 (ih d₀ hn) hd
      let xE : InfExec (openLTS L (envWith c a i tl)) c₁ :=
        { st := x.st, lbl := x.lbl, start := x.start
          steps := fun n => by
            obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hin n)
            exact ⟨step_tl_of_ne (lvl_ne_wait_nil (hlv n d hd)) (x.steps n).1, (x.steps n).2⟩ }
      exact tot.total c₁ h3 xE hin hprog
    · have h' := (x.steps 0).1
      rw [x.start] at h'
      rcases hz with hz | ⟨hz, -⟩ <;> rw [hz] at h' <;> exact absurd h' (term_no_step trivial)
  · -- `yield`
    intro t ev c₁ stk' m' hst hin hy hc₁
    exact keep.yield t ev c₁ stk' m' (run_snoc ht' hst hin) hin hy hc₁
  · -- `ret` of `KeepsInv`
    intro t r sn c₁ stk' m' hst hd hc₁
    exact keep.ret t r sn c₁ stk' m' (run_snoc ht' hst (by rw [hd]; simp)) hd hc₁
