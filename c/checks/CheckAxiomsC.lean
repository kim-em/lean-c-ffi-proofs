/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanFFI
import LeanFFIC
import LeanFFICTests
import AxiomCheck

/-! The axiom check of `c`'s libraries and tests (`scripts/check-c.sh`). -/

#check_axioms_under LeanFFI
#check_axioms_under LeanFFIC
#check_axioms_under LeanFFICTests
