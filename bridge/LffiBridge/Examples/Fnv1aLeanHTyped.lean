/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Examples.Fnv1aLeanH
import LeanCFrontend.Check.Soundness

/-!
# The lean.h FNV-1a unit is well typed

`LeanCImplements`'s `WellTyped` conjunct for `Fnv1aLeanH.unit`: one kernel
reduction of the frontend's checker, about 20 s to build the module
(2026-12-21, under `c`'s `minimalMath` profile; 46 s and 7.3 GB under
the earlier profile and frontend), nearly all of it the headers' 628
`static inline` bodies. In its own
module, so that Lake builds it once and in parallel with the rest.
lean-c-frontend #409 (lean.h's parts proved once, a unit as lean.h
extended) and #410 (the per-body cost) are to make it cheap.
-/

namespace LffiBridge.Examples.Fnv1aLeanH

open LeanCFrontend

set_option maxHeartbeats 0 in
theorem unit_wellTyped : Check.WellTyped Target.x86_64_linux unit.elaborated.program :=
  Check.wellTyped_of_isOk (by decide +kernel)

end LffiBridge.Examples.Fnv1aLeanH
