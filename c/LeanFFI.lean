/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFI.Statement
import LeanFFI.Coverage
import LeanFFI.Logic.TopLevelEntry
import LeanFFI.Logic.Gate
import LeanFFI.Transport

/-! `c`'s statement layer (PLAN.md, *The statement*, *Milestone 1's form*):
`LeanCImplements` and what it is built from (`LeanFFI.Statement`), its
transport to one admitted environment per image (`LeanFFI.Transport`),
the coverage of `LeanFnSpec.of` (`LeanFFI.Coverage`), and the lemmas they
use (`LeanFFI.Logic.Gate`, `LeanFFI.Logic.TopLevelEntry`). A library of
its own, apart from `LeanFFIC`, so that importing it needs no header lock:
it freezes no C. -/
