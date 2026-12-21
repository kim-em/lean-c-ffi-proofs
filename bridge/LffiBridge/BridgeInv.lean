/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
The call-in bridge for bodies with locals, relative to an invariant:
`C.CImplementsFrom L E (EnvClosed ∧ Inv)` from an `Exec` proof of the
body that reaches a return in some activation of the function (a block
binds its locals in the activation, `AllocLocals`) and re-establishes
`Inv` in the memory the return leaves.

lvcc's `VerifiedCC.Logic.CallIn.cImplementsFrom_of_exec`
(`TrackerTheorems/Logic/CallIn.lean`) proves this from `BodyOKWith Pre
Post`, whose return condition asks `Post` of every memory the return's
sharing closure can leave. This file is the adapter the examples use:
`BodyOKIn Inv` asks for a return whose freed memory is closed (so its
only closure is itself, `retOK_of_envClosed`) and satisfies `Inv`.

Why an `Inv` at all: under the baseline invariant `EnvClosed` alone
(`CImplements`), a body that declares a local has no proof at lvcc
e216d58b: entering the local's block is undefined unless the
memory after the allocation has a consistent placement (`AllocLocals`,
`Step.blockUB`, VerifiedCCSpec/C/Step.lean:600, 1500), and an
arbitrary entry memory (`MInv`, `EnvClosed`) can record a placement
constraint (`Mem.constraints`) on the block the local will get that no
placement meets once it is allocated; `CallInTotal.safe` excuses only
the environment's placement fallback. `LffiBridge.Logic.ConsBelow`
(constraints about allocated blocks only) excludes those memories; it is
the `Inv` the examples use.
-/
import TrackerTheorems.Logic.CallIn

namespace LffiBridge

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.CallIn

variable {L : Linked} {E : EnvSpec}

/-- **The return a body with locals reaches**: a return of an integer
to `stk`, in an activation of the function of `a` (blocks bind their
locals in it) of its unit, whose freed memory is well formed, closed, satisfies
`Inv`, and meets `P` at the result. -/
def RetIn (Inv : Mem → Prop) (a : Act) (stk : List Frame) (n : Nat) (P : AbiVal → Mem → Prop) (st : State) : Prop :=
  ∃ (x : Int) (k : Cont) (a₁ : Act) (m : Mem), st = .ret (.int x) k a₁ stk m ∧ a₁.fn = a.fn ∧ a₁.unit = a.unit ∧ a₁.resDest = a.resDest ∧
    MInv (m.freeAll k.scopes) ∧ (m.freeAll k.scopes).EnvClosed ∧ Inv (m.freeAll k.scopes) ∧
    P (abiInt n x) (m.freeAll k.scopes)

theorem RetIn.retOK {Inv : Mem → Prop} {a : Act} {stk : List Frame} {n : Nat} {P : AbiVal → Mem → Prop} {st : State}
    (h : RetIn Inv a stk n P st) : RetOK a stk n (fun r mf => P r mf ∧ Inv mf) st := by
  obtain ⟨x, k, a₁, m, he, hfn, -, hrd, hw, hc, hi, hp⟩ := h
  exact retOK_of_envClosed he ⟨hfn, hrd⟩ hw hc ⟨hp, hi⟩

/-- **What the examples prove of a body, relative to `Inv`**: lvcc's
`BodyOKWith Inv Inv`, with `RetIn Inv` for its return condition, from
the entry's memories and their relation (`EnvOps`), its stack, `spec.pre`,
the decoding and the binding (the other premises of `BodyOKWith` are
not passed on). -/
def BodyOKIn (Inv : Mem → Prop) (L : Linked) (E : EnvSpec) (spec : CallSpec) (u : Nat) (d : FunctionDecl)
    (body : FunctionBody) (n : Nat) : Prop :=
  ∀ (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId), CallerStack stk → MInv m₁ →
    m₁.EnvClosed → Inv m₁ → m.EnvOps (E.area log) ops m₁ → spec.pre (entryOf m log args ops) →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
    Exec L E (log ++ [.callIn fa args ops lo top])
      (RetIn Inv a' (recordEv stk (.callIn fa args ops lo top)) n
        (PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top)))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃)

theorem BodyOKIn.bodyOKWith {Inv : Mem → Prop} {spec : CallSpec} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {n : Nat} (hB : BodyOKIn Inv L E spec u d body n) : BodyOKWith Inv Inv L E spec u d body n :=
  fun stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs _ hw₁ hc hi _ _ hops _ _ hp _ hd hb =>
    (hB stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw₁ hc hi hops hp hd hb).mono fun _ h => h.retOK

/-- **The call-in bridge, relative to an invariant `Inv`** that the
return's recorded mask preserves: lvcc's `cImplementsFrom_of_exec`, from
`BodyOKIn Inv`. -/
theorem cImplementsFrom_of_exec {Inv : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false)
    (hf : RetFacts L (Act.start u d body) n) (hB : BodyOKIn Inv L E spec u d body n)
    (hI : ∀ m, Inv m → Inv m.recordRet) :
    CImplementsFrom L E (fun m => m.EnvClosed ∧ Inv m) sym spec :=
  VerifiedCC.Logic.CallIn.cImplementsFrom_of_exec hdefs hvol hf hB.bodyOKWith hI

end LffiBridge
