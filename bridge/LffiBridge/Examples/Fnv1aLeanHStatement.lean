/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Examples.Fnv1aLeanHTyped
import LffiBridge.Examples.Fnv1aStatement

/-!
# FNV-1a against `<lean/lean.h>`: the statement

`lffi_fnv1a_word`, frozen from `c/src/fnv1a.c` (the fixture as written,
with `<lean/lean.h>`), implements `fnv1aWord` for a Lean caller: the
statement `Fnv1aStatement.lean` proves of the `<stdint.h>` copy, for the
unit that includes lean.h. The body proof is the same one
(`Fnv1a.fnv_body`, for any source positions), at the positions of this
unit (`psLeanH`); the facts about the unit are kernel reductions through
`intakeL` (`intake_eq_intakeL`), checked by the kernel (`kernel_rfl`).
-/

namespace LffiBridge.Examples.Fnv1aLeanH

open LeanCFrontend LeanFFI LeanObjectModel LffiBridge.Examples.Fnv1a

theorem link_fst : (linkOf [unit]).units = [post] := by
  simp only [linkOf, VerifiedCC.Main.srcOf, List.map_cons, List.map_nil, intake_fst]

set_option maxRecDepth 100000 in
theorem hdecls : VerifiedCC.C.Linked.funDecls ⟨T, [post], (linkOf [unit]).profile⟩ fSym = [(0, dL)] := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem hdefs : VerifiedCC.C.Linked.funDefs ⟨T, [post], (linkOf [unit]).profile⟩ fSym = [(0, dL, fBody psLeanH)] := by
  kernel_rfl

set_option maxRecDepth 100000 in
theorem dL_facts : dL.type = fType ∧ dL.symbol = "lffi_fnv1a_word" ∧ dL.noreturn = false :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

theorem linkOf_eq : linkOf [unit] = ⟨T, [post], (linkOf [unit]).profile⟩ := by
  rw [← link_fst]; rfl

/-- **`lffi_fnv1a_word`, with `<lean/lean.h>`, implements `fnv1aWord` for
a Lean caller, relative to `ConsBelow`**: as
`Fnv1aStatement.lffi_fnv1a_word_leanCImplementsFrom` for the `<stdint.h>`
copy. -/
theorem lffi_fnv1a_word_leanH_leanCImplementsFrom :
    LeanCImplementsFrom LffiBridge.Logic.ConsBelow [unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord) := by
  refine ⟨?_, ⟨0, dL, fBody psLeanH, by rw [linkOf_eq]; exact hdefs⟩,
    List.forall_mem_singleton.mpr unit_wellTyped, fun area _ => ?_⟩
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact unit_intake
  · rw [linkOf_eq]
    exact fnv_impl_at (ps := psLeanH) _ _ _ _
      (fun ent w _ hargs mf tr => Fnv1aStatement.of_fnv_post ent w hargs mf tr)
      dL dL_facts.1 dL_facts.2.1 dL_facts.2.2 hdecls hdefs

/-- **`lffi_fnv1a_word`, with `<lean/lean.h>`, implements `fnv1aWord` for
a Lean caller, relative to `ConsBelowFn`**: as
`Fnv1aStatement.lffi_fnv1a_word_leanCImplementsFrom_fn`. -/
theorem lffi_fnv1a_word_leanH_leanCImplementsFrom_fn :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [unit])) [unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord) := by
  refine ⟨lffi_fnv1a_word_leanH_leanCImplementsFrom.1, lffi_fnv1a_word_leanH_leanCImplementsFrom.2.1,
    lffi_fnv1a_word_leanH_leanCImplementsFrom.2.2.1, fun area _ => ?_⟩
  rw [linkOf_eq]
  exact fnv_impl_at_fn (ps := psLeanH) _ _ _ _
    (fun ent w _ hargs mf tr => Fnv1aStatement.of_fnv_post ent w hargs mf tr)
    dL dL_facts.1 dL_facts.2.1 dL_facts.2.2 hdecls hdefs

end LffiBridge.Examples.Fnv1aLeanH
