/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement
import VerifiedCC.Proof.CStep.Mem

/-!
# The top-level gate at a binding's own entry

`topGate_of_symAddr`: at a call in that `C.CImplementsFrom` covers for
`sym` (`SymAddr` gives the call's address `fa` and the definition there,
which is both the one `funDefIn` selects at the target and the one
definition `funDefs` finds of the external symbol, and `pre` the
arguments), the singleton list's gate (`topGate L [(sym,
spec)]`) holds of the memory after the call's operations. This needs no
fact about any other admitted list. The singleton's top level at a
binding's own entry is what `LeanCImplementsFrom.transport` needs
(`CImplementsFrom.topLevel_entry`), and the fixtures' non-vacuity runs
(`XorNonVacuity`) use it to enter the call.

The view's call-in targets (`CallTargetIn`) are the memory's
(`CallInTarget`): a live shared block with an address is in the view at
that address, with the kind its block kind gives (`Block.shKind`), and
conversely (`callTargetIn_of`, `callInTarget_of`).
-/

namespace LffiBridge.Logic.Gate

open LeanFFI VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The definition `funDefIn u f` finds is named `f`. -/
theorem symbol_of_funDefIn {L : Linked} {u : Nat} {f : String} {d : FunctionDecl} {body : FunctionBody}
    (h : L.funDefIn u f = some (d, body)) : d.symbol = f := by
  unfold Linked.funDefIn at h
  split at h
  · split at h
    · rename_i fd hfd
      have := List.find?_some hfd
      cases hb : fd.body with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using this
    · cases h
  · cases h

/-- A definition of the external symbol `sym` is named `sym`. -/
theorem symbol_of_funDefs {L : Linked} {sym : String} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (h : (u, d, body) ∈ L.funDefs ⟨none, sym⟩) : d.symbol = sym := by
  simp only [Linked.funDefs, Linked.funDecls, List.mem_filterMap, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨⟨u', f⟩, ⟨_, _, f', ⟨_, hs⟩, hf⟩, hb⟩ := h
  simp only [Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  cases hfb : f'.body with
  | none => simp [hfb] at hb
  | some b =>
    simp only [hfb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl, -⟩ := hb
    unfold symOf at hs
    split at hs <;> cases hs <;> rfl

/-- A call-in target of the memory is one of its shared view. -/
theorem callTargetIn_of {L : Linked} {m : Mem} {fa u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (h : CallInTarget L m fa u d body) : CallTargetIn L m.sharedView fa u d.symbol := by
  obtain ⟨b, blk, f, hb, hal, hsh, hadr, hk, hdef, hvar⟩ := h
  have hf := symbol_of_funDefIn hdef
  subst hf
  refine ⟨⟨fa, blk.size, blk.shKind⟩, ⟨b, ?_⟩, rfl, ?_, d, body, hdef, hvar⟩
  · simp [Mem.shBlock?, hb, hal, hsh, hadr]
  · simp [Block.shKind, Block.viewKind, hk]

/-- A call-in target of the shared view is one of the memory. -/
theorem callInTarget_of {L : Linked} {m : Mem} {fa u : Nat} {f : String}
    (h : CallTargetIn L m.sharedView fa u f) :
    ∃ d body, CallInTarget L m fa u d body ∧ d.symbol = f := by
  obtain ⟨B, ⟨b, hb⟩, hbase, hk, d, body, hdef, hvar⟩ := h
  unfold Mem.shBlock? at hb
  split at hb
  · rename_i blk hblk
    split at hb
    · rename_i hals
      simp only [Bool.and_eq_true] at hals
      cases ha : blk.addr with
      | none => simp [ha] at hb
      | some a =>
        simp only [ha, Option.map_some, Option.some.injEq] at hb
        subst hb hbase
        have hkind : blk.kind = .function (some u) f := by
          simp only [Block.shKind, Block.viewKind] at hk
          cases hbk : blk.kind <;> simp_all
        exact ⟨d, body, ⟨b, blk, f, hblk, hals.1, hals.2, ha, hkind, hdef, hvar⟩, symbol_of_funDefIn hdef⟩
    · cases hb
  · cases hb

/-- **The singleton gate at a binding's own entry**: at a call in at the
address `SymAddr` gives `sym`, from a memory whose operations (over an
area containing the image's) lead to `m₁`, with an entry whose arguments
meet `spec`'s `pre`, `topGate L [(sym, spec)]` admits the call in the
view of `m₁`. -/
theorem topGate_of_symAddr {L : Linked} {E : EnvSpec} {m : Mem} {ops : List EnvOp} {sym : String} {fa : Nat}
    {spec : LeanFnSpec} {m₁ : Mem} {A : Nat → Prop} (hsym : SymAddr L E m ops ⟨none, sym⟩ fa)
    (hA : ∀ x, E.imageArea x → A x) (hops : m.EnvOps A ops m₁) {e : CallEntry} (hpre : spec.toCSpec.pre e)
    {log : List Event} {args : List VerifiedCC.C.AbiVal} (hargs : e.args = args) (lo top : Nat)
    (V₀ : SharedView) :
    topGate L [(sym, spec)] log V₀ m₁.sharedView (.callIn fa args ops lo top) := by
  obtain ⟨u, d, body, hdefs, hT⟩ := hsym
  obtain ⟨hct, huniq⟩ := hT m₁ (VerifiedCC.Proof.CStep.envOps_mono hA hops)
  have hd : d.symbol = sym := symbol_of_funDefs (by rw [hdefs]; exact List.mem_singleton_self _)
  have hdi : L.funDefIn u sym = some (d, body) := by
    obtain ⟨_, _, f, -, -, -, -, -, hdef, -⟩ := hct
    rw [← hd, symbol_of_funDefIn hdef]
    exact hdef
  refine ⟨u, sym, hd ▸ callTargetIn_of hct, fun u' f' h' => ?_, ⟨d, body, hdi, hdefs⟩,
    ⟨_, List.mem_singleton_self _, rfl⟩, fun p hp _ => ?_⟩
  · obtain ⟨d', body', hct', hsy⟩ := callInTarget_of h'
    obtain ⟨rfl, rfl, rfl⟩ := huniq u' d' body' hct'
    exact ⟨rfl, hsy.symm.trans hd⟩
  · rw [List.mem_singleton] at hp
    subst hp
    obtain ⟨vs, h1, h2⟩ := hpre
    exact ⟨vs, hargs ▸ h1, h2⟩

end LffiBridge.Logic.Gate
