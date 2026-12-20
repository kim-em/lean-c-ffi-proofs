/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Examples.SipHashLeanHTyped
import LffiBridge.Examples.SipHashStatement

/-!
# SipHash-1-3 against `<lean/lean.h>`: the statement

`lffi_siphash13`, frozen from `c/src/siphash13.c` (the fixture as
written, with `<lean/lean.h>`), implements `siphash13` for a Lean caller:
the statement `SipHashStatement.lean` proves of the `<stdint.h>` copy,
for the unit that includes lean.h. The body proof is the same one
(`SipHash.sip_impl_at`, for any source positions), at the positions of
this unit (`psLeanH`); the facts about the unit are kernel reductions
through `intakeL` (`intake_eq_intakeL`), checked by the kernel
(`kernel_rfl`).
-/

namespace LffiBridge.Examples.SipHashLeanH

open LeanCFrontend LeanFFI LeanObjectModel LffiBridge.Examples.SipHash

theorem link_fst : (linkOf [unit]).units = [post] := by
  simp only [linkOf, VerifiedCC.Main.srcOf, List.map_cons, List.map_nil, intake_fst]

/-- The link of the unit, with its units as `post`. -/
noncomputable abbrev L : VerifiedCC.C.Linked := ⟨T, [post], (linkOf [unit]).profile⟩

theorem linkOf_eq : linkOf [unit] = L := by
  unfold L; rw [← link_fst]; rfl

set_option maxRecDepth 100000 in
theorem hdecls : VerifiedCC.C.Linked.funDecls L fSym = [(0, dF)] := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hdefs : VerifiedCC.C.Linked.funDefs L fSym = [(0, dF, fBody psLeanH)] := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem dF_facts : dF.type = fType ∧ dF.symbol = "lffi_siphash13" ∧ dF.noreturn = false :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- The block `lffi_rotl` resolves to in unit 0. -/
noncomputable def bfR : VerifiedCC.C.BlockId := (VerifiedCC.C.Linked.resolve L 0 "lffi_rotl").getD 0

set_option maxRecDepth 100000 in
theorem hres : VerifiedCC.C.Linked.resolve L 0 "lffi_rotl" = some bfR := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hdefR : VerifiedCC.C.Linked.funDefIn L 0 "lffi_rotl" = some (dR, rBody psLeanH) := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem dR_facts : dR.type = rotlFT ∧ dR.noreturn = false ∧ dR.linkage = .internal :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- **`lffi_siphash13`, with `<lean/lean.h>`, implements `siphash13` for
a Lean caller, relative to `ConsBelowFn`**: as
`SipHashStatement.lffi_siphash13_leanCImplementsFrom` for the
`<stdint.h>` copy. -/
theorem lffi_siphash13_leanH_leanCImplementsFrom :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [unit])) [unit] "lffi_siphash13"
      (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ siphash13) := by
  refine ⟨?_, ⟨0, dF, fBody psLeanH, by rw [linkOf_eq]; exact hdefs⟩,
    List.forall_mem_singleton.mpr unit_wellTyped, fun area _ => ?_⟩
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact unit_intake
  · rw [linkOf_eq]
    exact sip_impl_at (ps := psLeanH) _ _ _ _
      (fun ent w₀ w₁ w₂ _ hargs mf tr => SipHashStatement.of_sip_post ent w₀ w₁ w₂ hargs mf tr)
      dF dF_facts.1 dF_facts.2.1 dF_facts.2.2 hdecls hdefs hres hdefR dR_facts.1 dR_facts.2.1 dR_facts.2.2

end LffiBridge.Examples.SipHashLeanH
