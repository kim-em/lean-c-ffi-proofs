/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement

/-!
# FNV-1a against `<lean/lean.h>`: the intake, in the kernel

The fixture `c/src/fnv1a.c`, which includes `<lean/lean.h>` as an extern
does, frozen under `c/lean.json` (the `usr` root bound by a machine-local
`c/lean.local.json`). The unit has 1531 functions (650 of them the
header's `static inline` bodies), 882 after intake. Its intake check took
124 s and 21.5 GB with lvcc's `Slice.intake` reduced in the kernel; with
`LeanFFI.intake_eq_intakeL` it takes about 2 s and 1.7 GB, and the
lookup of the post-intake function about 1 s.

Not here yet: the body proof and the statement (the AST's source
positions are those of `src/fnv1a.c`), and `WellTyped` of the frozen
program, 46 s and 7.3 GB in the kernel (bridge/README.md, *The lean.h
unit*).
-/

namespace LffiBridge.Examples.Fnv1aLeanH

open LeanCFrontend

set_option maxRecDepth 100000 in
/-- The unit, frozen from `c/src/fnv1a.c` under `c/lean.json`. -/
noncomputable def unit : Embed.Included := include_c "fnv1a.c" using "../../c/lean.json"

/-- **The intake rejects nothing** (`LeanCImplements`'s first conjunct). -/
theorem unit_intake : (LeanFFI.intake unit).2 = #[] := by
  rw [LeanFFI.intake_eq_intakeL]; decide +kernel

/-- The post-intake unit defines `lffi_fnv1a_word` once, among 882
functions. -/
theorem unit_fn : ((LeanFFI.intake unit).1.functions.toList.filter (·.symbol == "lffi_fnv1a_word")).length = 1 ∧
    (LeanFFI.intake unit).1.functions.size = 882 := by
  rw [LeanFFI.intake_eq_intakeL]; decide +kernel

end LffiBridge.Examples.Fnv1aLeanH
