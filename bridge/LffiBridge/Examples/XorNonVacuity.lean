/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
**Non-vacuity of `LeanCImplements`**: the included `lffi_xor` unit does
not implement the identity on `UInt64`. One call in, with the argument 0,
returns `0x5555…`, which `LeanFnSpec.of`'s postcondition for
`fun x => x` rules out. The call in passes the top-level gate
(`gate0`): `lffi_xor` is the one call-in target at 64, it is admitted,
and 0 meets its spec's `Pre`. The gate refuses a call to a target that is
not admitted (`gate_unadmitted`) and a call at an address with no target
(`gate_no_target`).
-/
import LffiBridge.Examples.XorStatement
import VerifiedCC.C.SemTestsCallSpec
import LeanFFI.Logic.Gate

namespace LffiBridge.Examples.XorNonVacuity

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.CallIn
open LffiBridge LffiBridge.Examples.Xor VerifiedCC.C.SemTests VerifiedCC.C.SemTestsCallSpec

/-- The identity on `UInt64`, which `lffi_xor` does not implement. -/
def idSpec : LeanFFI.LeanFnSpec := LeanFFI.LeanFnSpec.of ⟨[.uint64], .uint64⟩ (fun x : UInt64 => x)

/-- The post-intake link of the included unit. -/
abbrev LXi : Linked := LeanFFI.linkOf [XorIncluded.unit]

/-- The environment `LeanCImplements` gives, at the empty area. -/
abbrev EXi : EnvSpec := LeanFFI.LeanEnv LXi (fun _ => False) [("lffi_xor", idSpec)]

/-- The included unit's one function, and its body at the file's positions. -/
def dXi : FunctionDecl := (LeanFFI.intake XorIncluded.unit).1.functions[0]!
abbrev bXi : FunctionBody := xBodyAt "src/lffi_xor.c" 0

theorem hdef : LXi.funDefIn 0 "lffi_xor" = some (dXi, bXi) := rfl
theorem hdefs : LXi.funDefs ⟨none, "lffi_xor"⟩ = [(0, dXi, bXi)] := rfl
theorem hdecls : LXi.funDecls xSym = [(0, dXi)] := rfl

/-- The memory: `lffi_xor`'s function block, shared, at 64. -/
abbrev m0 : Mem := fnMem "lffi_xor"

theorem symAddr : SymAddr LXi EXi m0 [] ⟨none, "lffi_xor"⟩ 64 :=
  ⟨0, dXi, bXi, hdefs, fun _ h => by
    cases h; exact ⟨⟨0, _, "lffi_xor", rfl, rfl, rfl, rfl, rfl, hdef, rfl⟩, fun _ _ _ ht => fn_target hdef ht⟩⟩

/-- The argument 0 meets the identity's `Pre`, at any entry that passes it. -/
theorem pre0 {e : CallEntry} (he : e.args = [.mk 64 0]) : idSpec.toCSpec.pre e :=
  LeanFFI.LeanFnSpec.of_pre.mpr ⟨[.u64 0], ((0 : UInt64), ()), he, ⟨rfl, trivial⟩, ⟨trivial, trivial⟩⟩

/-- **The gate admits the call in**: at 64, with the argument 0, from
`m0` (no operations), whatever the trace and the view at the last
handoff. -/
theorem gate0 (log : List Event) (V₀ : SharedView) :
    LeanFFI.topGate LXi [("lffi_xor", idSpec)] log V₀ m0.sharedView (.callIn 64 [.mk 64 0] [] 0 0) :=
  LeanFFI.Logic.Gate.topGate_of_symAddr (A := EXi.imageArea) symAddr (fun _ h => h) .nil
    (pre0 (e := ⟨[], [.mk 64 0], [], m0.sharedView, m0.lastView⟩) rfl) rfl 0 0 V₀

/-- `lffi_xor`, of unit 0, is a call-in target at 64 in `m0`'s view. -/
theorem target0 : LeanFFI.CallTargetIn LXi m0.sharedView 64 0 "lffi_xor" :=
  LeanFFI.Logic.Gate.callTargetIn_of (d := dXi) ⟨0, _, "lffi_xor", rfl, rfl, rfl, rfl, rfl, hdef, rfl⟩

/-- **The gate refuses a target that is not admitted**: with only
`other` admitted, the call in at 64, whose one target is `lffi_xor`, is
refused. -/
theorem gate_unadmitted (log : List Event) (V₀ : SharedView) (args : List VerifiedCC.C.AbiVal) :
    ¬ LeanFFI.topGate LXi [("other", idSpec)] log V₀ m0.sharedView (.callIn 64 args [] 0 0) := by
  rintro ⟨u, f, -, huniq, -, ⟨p, hp, hpf⟩, -⟩
  obtain ⟨-, rfl⟩ := huniq 0 "lffi_xor" target0
  rw [List.mem_singleton] at hp
  subst hp
  exact absurd hpf (by decide)

/-- **The gate refuses an address with no target**: `m0` has no
function block at 72. -/
theorem gate_no_target (admitted : List (String × LeanFFI.LeanFnSpec)) (log : List Event) (V₀ : SharedView)
    (args : List VerifiedCC.C.AbiVal) :
    ¬ LeanFFI.topGate LXi admitted log V₀ m0.sharedView (.callIn 72 args [] 0 0) := by
  rintro ⟨u, f, hT, -⟩
  obtain ⟨d, body, ⟨b, blk, f', hb, -, -, hadr, -⟩, -⟩ := LeanFFI.Logic.Gate.callInTarget_of hT
  obtain ⟨rfl, rfl⟩ := fnMem_block hb
  simp [blk0] at hadr

/-- The decoding of the argument 0. -/
theorem decode : OfAbiList LXi.target (LXi.comps 0) (LXi.enums 0) m0
    (bXi.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 0] m0 [.int 0] :=
  .cons (OfAbi.int (k := .ulong) (n := 8) (v := 0) (by decide) rfl rfl) .nil

theorem decode_unique {m₂ vs} (h : OfAbiList LXi.target (LXi.comps 0) (LXi.enums 0) m0
    (bXi.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 0] m₂ vs) : m₂ = m0 ∧ vs = [.int 0] := by
  cases h with
  | cons h hs =>
    cases hs
    generalize hx : AbiVal.mk 64 0 = x at h
    cases h with
    | int _ _ hn =>
      cases hn
      cases hx
      exact ⟨rfl, rfl⟩

/-- `x`'s cell (block 1, 8 bytes) can be placed at 128. -/
theorem consistent {ty : DeclTy} :
    Mem.Consistent (m0.alloc 8 8 ty (.object true) .unit false).1 (fun b => if b = 0 then 64 else 128) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [Mem.alloc, Mem.update, fnMem, mem1]⟩
  · by_cases h0 : b = 0
    · subst h0; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [blk0, Block.Fits, Mem.addrBound]
    · by_cases h1 : b = 1
      · subst h1; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [Block.Fits, Mem.addrBound]
      · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
  · by_cases h0 : b = 0
    · subst h0
      have h1 : b' = 1 := by
        by_cases h1 : b' = 1
        · exact h1
        · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h1] at hb'
      subst h1
      simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]
    · have h1 : b = 1 := by
        by_cases h1 : b = 1
        · exact h1
        · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
      subst h1
      have h0' : b' = 0 := by
        by_cases h0' : b' = 0
        · exact h0'
        · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h0'] at hb'
      subst h0'
      simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]

/-- The binding of `x` to 0. -/
theorem bind : ∃ a' m₃ bs, BindParams LXi (Act.start 0 dXi bXi) m0 bXi.params.toList [.int 0] a' m₃ bs :=
  ⟨_, _, _, .cons (v := .int 0) rfl rfl ⟨_, consistent⟩
    (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

theorem admits : CallAdmits LXi EXi m0 64 [.mk 64 0] [] := by
  intro u d body m₁ m₂ vs dest ht _ hops ha
  cases hops
  obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
  obtain ⟨hd, rfl⟩ := ha.scalar_of_retInMem rfl
  obtain ⟨rfl, rfl⟩ := decode_unique hd
  exact bind

/-- A finite run of an `Exec` proof: every execution reaches `Q`, so one
does. -/
theorem exec_star {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {s : State}
    (h : Exec L E log Q s) : ∃ s', Q s' ∧ Star (openLTS L E) (s, log) [] (s', log) := by
  induction h with
  | done hq => exact ⟨_, hq, .refl _⟩
  | step hp _ _ ih =>
    obtain ⟨s', hs⟩ := hp
    obtain ⟨s'', hq, hst⟩ := ih s' hs
    have h1 : (openLTS L E).step (_, log) none (s', log) := ⟨hs, by simp⟩
    exact ⟨s'', hq, by simpa using Star.step h1 hst⟩

/-- **The call in at 64 with the argument 0 returns `0 ^^^ xorConst`.** -/
theorem runs : ∃ sn c, Star (openLTS LXi EXi) (.wait [] m0, [])
    [.callIn 64 [.mk 64 0] [] 0 0, .retOut (some (.mk 64 (0 ^^^ xorConst))) sn] c ∧ ∃ stk' m', c.1 = .wait stk' m' := by
  obtain ⟨a', m₃, bs, hb⟩ := bind
  have h1 : (openLTS LXi EXi).step (.wait [] m0, []) (some (.callIn 64 [.mk 64 0] [] 0 0))
      (.stmt bXi.body (.endBlock bs .stop) a' (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) m₃,
        [.callIn 64 [.mk 64 0] [] 0 0]) :=
    ⟨Step.callIn (gate0 _ _) ⟨0, _, "lffi_xor", rfl, rfl, rfl, rfl, rfl, hdef, rfl⟩ (by decide +kernel) .nil (.scalar rfl decode) rfl hb
      (Mem.not_envMeets_zero _ _), rfl⟩
  obtain ⟨w, hw, hE⟩ := xor_body "src/lffi_xor.c" 0 _ _ EXi dXi [] [] 64 [.mk 64 0] [] 0 0 m0 m0 [.int 0] a' m₃ bs
    decode hb
  simp only [List.cons.injEq, VerifiedCC.C.AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hw
  subst hw
  obtain ⟨s₂, ⟨x, k, rfl, hk, hx⟩, h2⟩ := exec_star hE
  have hf : RetFacts LXi a' 8 := by
    obtain ⟨hfn, -, hrd⟩ := bindParams_act hb
    unfold RetFacts
    rw [hfn, hrd]
    exact ⟨rfl, xor_not_noreturn _ _ dXi rfl rfl hdecls, .ulong, rfl, rfl⟩
  obtain ⟨hw₃, hc₃⟩ := bindParams_freeAll hb (fnMem_minv _) (fnMem_closed _)
  rw [← hk] at hw₃ hc₃
  have hs : CallerStack (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) := CallIn.callerStack_recordEv (stk := []) trivial _
  obtain ⟨l, s', h3⟩ := ret_has_step (log := [] ++ [.callIn 64 [.mk 64 0] [] 0 0]) (E := EXi) (x := x) hs hf hw₃ ⟨_, expose_int_done hc₃⟩
  obtain ⟨sn, m₄, rfl, -, -, rfl⟩ := ret_step hs hf ⟨_, expose_int_done hc₃⟩ h3
  rw [hx] at h3
  have h3' : (openLTS LXi EXi).step (.ret (.int x) k a' (recordEv [] (.callIn 64 [.mk 64 0] [] 0 0)) m₃,
      [] ++ [.callIn 64 [.mk 64 0] [] 0 0]) (some (.retOut (some (.mk 64 (0 ^^^ xorConst))) sn))
      (_, [.callIn 64 [.mk 64 0] [] 0 0, .retOut (some (.mk 64 (0 ^^^ xorConst))) sn]) := ⟨h3, rfl⟩
  have hstar := Star.step h1 (Star.trans h2 (Star.single h3'))
  simp only [Option.toList_some, List.nil_append, List.cons_append] at hstar
  exact ⟨sn, _, hstar, _, _, rfl⟩

/-- **`LeanCImplements` is not vacuous**: the included `lffi_xor` unit does
not implement the identity on `UInt64`. -/
theorem not_leanCImplements_id : ¬ LeanFFI.LeanCImplements [XorIncluded.unit] "lffi_xor" idSpec := by
  rintro ⟨-, -, -, hI⟩
  have hpre : idSpec.toCSpec.pre ⟨Event.eraseLog (m0.histView []), [.mk 64 0], [], m0.sharedView, m0.lastView⟩ :=
    pre0 rfl
  obtain ⟨hT, -⟩ := hI (fun _ => False) trivial [] m0 [] 64 [.mk 64 0] [] 0 0 trivial (fnMem_minv _)
    (fun _ h => by cases h; exact fnMem_closed _) symAddr ⟨_, .nil, gate0 _ _⟩ hpre admits
  obtain ⟨sn, c, hst, stk', m', hc⟩ := runs
  have hpost := hT.ret [] _ sn c stk' m' hst rfl hc
  obtain ⟨r', hr', hspec⟩ := hpost [.u64 0] rfl ⟨((0 : UInt64), ()), ⟨rfl, trivial⟩, ⟨trivial, trivial⟩⟩
  obtain ⟨v, rfl, hv⟩ := hspec ((0 : UInt64), ()) ⟨rfl, trivial⟩ ⟨trivial, trivial⟩
  change v = .u64 0 at hv
  subst hv
  simp only [Option.map_some, Option.some.injEq, LeanObjectModel.AbiVal.toC] at hr'
  exact absurd hr' (by decide)

end LffiBridge.Examples.XorNonVacuity
