/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Startup
import LffiBridge.Examples.Fnv1aLeanHStatement
import LffiBridge.Examples.SipHashLeanHStatement

/-!
# Startup for the lean.h units

`LeanStartup` of `ConsBelowFn` for each lean.h unit, as
`StartupFixtures.lean` proves for the `<stdint.h>` units: every startup
memory of the unit's link is a waiting state the statement covers
(`StartupOK`, and `StartupEstablishes` of `EnvClosed ∧ ConsBelowFn`), by
kernel evaluation of `noStaticsCheck` and `fnBlocksCheck` on the
post-intake link (`linkOf_eq`, through `intakeL`).
-/

namespace LffiBridge.Examples.LeanHStartup

open LeanFFI LffiBridge.Logic LffiBridge.Startup

set_option maxRecDepth 100000 in
theorem fnv_leanH_leanStartup :
    LeanStartup (ConsBelowFn (linkOf [Fnv1aLeanH.unit])) [Fnv1aLeanH.unit] :=
  leanStartup_of_checks (by rw [Fnv1aLeanH.linkOf_eq]; decide +kernel)
    (by rw [Fnv1aLeanH.linkOf_eq]; decide +kernel)

set_option maxRecDepth 100000 in
theorem sip_leanH_leanStartup :
    LeanStartup (ConsBelowFn (linkOf [SipHashLeanH.unit])) [SipHashLeanH.unit] :=
  leanStartup_of_checks (by rw [SipHashLeanH.linkOf_eq]; decide +kernel)
    (by rw [SipHashLeanH.linkOf_eq]; decide +kernel)

end LffiBridge.Examples.LeanHStartup
