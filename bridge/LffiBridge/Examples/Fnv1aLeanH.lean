/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement
import LffiBridge.Examples.Fnv1a
import LffiBridge.KernelRfl

/-!
# FNV-1a against `<lean/lean.h>`: the intake, in the kernel

The fixture `c/src/fnv1a.c`, which includes `<lean/lean.h>` as an extern
does, frozen under `c/lean.json` (the `usr` root bound by a machine-local
`c/lean.local.json`). The unit has 1504 functions (628 of them the
headers' `static inline` bodies), 876 after intake. Its intake check,
`decide +kernel` of lvcc's `SystemFiles.intake` (its classification of
the system headers and `Slice.intake`), takes about 4 s and 2 GB, and
the lookup of the post-intake function about 3 s. (For the earlier
profile's 1531-function unit it took 124 s and 21.5 GB, until lvcc #942
made the intake's loops linear in the kernel.)

The statement is in `Fnv1aLeanHStatement.lean`, the `WellTyped`
conjunct, about 20 s (46 s and 7.3 GB under the earlier profile), in `Fnv1aLeanHTyped.lean`
(lean-c-frontend #409 and #410 are to make it cheap).
-/

namespace LffiBridge.Examples.Fnv1aLeanH

open LeanCFrontend

set_option maxRecDepth 100000 in
/-- The unit, frozen from `c/src/fnv1a.c` under `c/lean.json`. -/
noncomputable def unit : Embed.Included := include_c "fnv1a.c" using "../../c/lean.json"

/-- **The intake rejects nothing** (`LeanCImplements`'s first conjunct). -/
theorem unit_intake : (LeanFFI.intake unit).2 = #[] := by
  decide +kernel

/-- The post-intake unit has one declaration of `lffi_fnv1a_word`, a
definition (with a body), among 876 functions. -/
theorem unit_fn : ((LeanFFI.intake unit).1.functions.toList.filter
      (fun d => d.symbol == "lffi_fnv1a_word" && d.body.isSome)).length = 1 ∧
    ((LeanFFI.intake unit).1.functions.toList.filter (·.symbol == "lffi_fnv1a_word")).length = 1 ∧
    (LeanFFI.intake unit).1.functions.size = 876 := by
  decide +kernel

end LffiBridge.Examples.Fnv1aLeanH

namespace LffiBridge.Examples.Fnv1aLeanH

open LeanCFrontend LeanCFrontend.Ast LeanFFI

/-- The source positions of `src/fnv1a.c`'s unit, as a shift of
`src/fnv1a_stdint.c`'s (`Fnv1a.psStdint`): the function's text is the
same, three lines higher. Offsets are within the file's own preprocessed
text (lean-c-frontend #448), so lean.h's bytes do not shift them. -/
def psLeanH (l c o : Nat) : SrcPos := { file := "src/fnv1a.c", line := l - 3, col := c, offset := o }

/-- The post-intake program. -/
noncomputable def post : Ast.Program :=
  (intake unit).1

theorem intake_fst : (intake unit).1 = post := rfl

/-- The post-intake definition of `lffi_fnv1a_word`. -/
noncomputable def dL : FunctionDecl :=
  (post.functions.toList.filter (·.symbol == "lffi_fnv1a_word")).head!

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dL_body : dL.body = some (Fnv1a.fBody psLeanH) := by kernel_rfl

end LffiBridge.Examples.Fnv1aLeanH
