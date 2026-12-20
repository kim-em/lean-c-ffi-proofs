/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Startup
import LffiBridge.Examples.StartupFixtures
import LffiBridge.Examples.Fnv1aLeanHStatement
import LffiBridge.Examples.SipHashLeanHStatement

/-!
# Startup for the lean.h units

As `StartupFixtures.lean` for the `<stdint.h>` units: for each lean.h
unit, `LeanStartup` of `ConsBelowFn` (`StartupOK` of every memory, and
`EnvClosed ∧ ConsBelowFn` established in every startup memory, so that
startup supplies the statement's invariant), by kernel evaluation of
`noStaticsCheck` and `fnBlocksCheck` on the post-intake link
(`linkOf_eq`, through `intakeL`); and a startup memory (`C.InitMem`)
meeting the invariant. Intake leaves lean.h's declarations, but the
link's symbols are only the definitions and the declarations they use:
`lffi_fnv1a_word` alone, and `lffi_rotl` and `lffi_siphash13`, as for
the `<stdint.h>` units, so the memories are the same (`mF`, `mS`).

That the link meets `openInit`'s other requirements (`Linked.WF`), and
that a call from such a memory meets `CImplementsFrom`'s admission
premises, is not shown here.
-/

namespace LffiBridge.Examples.LeanHStartup

open LeanFFI LffiBridge.Logic LffiBridge.Startup LffiBridge.Examples.StartupFixtures VerifiedCC.C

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

set_option maxRecDepth 100000 in
theorem syms_FL : (linkOf [Fnv1aLeanH.unit]).syms = [⟨none, "lffi_fnv1a_word"⟩] := by
  rw [Fnv1aLeanH.linkOf_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem strs_FL : (linkOf [Fnv1aLeanH.unit]).strs = [] := by
  rw [Fnv1aLeanH.linkOf_eq]; decide +kernel

/-- **FNV-1a's lean.h unit has a defined startup, and it meets the
invariant** of `lffi_fnv1a_word_leanH_leanCImplementsFrom_fn`. -/
theorem fnv_leanH_start : ∃ m, InitMem (linkOf [Fnv1aLeanH.unit]) m ∧ StartupOK (linkOf [Fnv1aLeanH.unit]) m ∧
    m.EnvClosed ∧ ConsBelowFn (linkOf [Fnv1aLeanH.unit]) m :=
  have hi : InitMem (linkOf [Fnv1aLeanH.unit]) mF :=
    mF_init_of syms_FL strs_FL (by rw [Fnv1aLeanH.linkOf_eq]; exact Fnv1aLeanH.hdefs)
  ⟨mF, hi, fnv_leanH_leanStartup.1 mF, fnv_leanH_leanStartup.2 mF hi (fnv_leanH_leanStartup.1 mF)⟩

set_option maxRecDepth 100000 in
theorem syms_SL : (linkOf [SipHashLeanH.unit]).syms = [⟨some 0, "lffi_rotl"⟩, ⟨none, "lffi_siphash13"⟩] := by
  rw [SipHashLeanH.linkOf_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem strs_SL : (linkOf [SipHashLeanH.unit]).strs = [] := by
  rw [SipHashLeanH.linkOf_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem hdefsR : Linked.funDefs SipHashLeanH.L ⟨some 0, "lffi_rotl"⟩ =
    [(0, SipHashLeanH.dR, SipHash.rBody SipHashLeanH.psLeanH)] := by
  kernel_rfl

/-- **SipHash-1-3's lean.h unit has a defined startup, and it meets the
invariant** of `lffi_siphash13_leanH_leanCImplementsFrom`. -/
theorem sip_leanH_start : ∃ m, InitMem (linkOf [SipHashLeanH.unit]) m ∧ StartupOK (linkOf [SipHashLeanH.unit]) m ∧
    m.EnvClosed ∧ ConsBelowFn (linkOf [SipHashLeanH.unit]) m :=
  have hi : InitMem (linkOf [SipHashLeanH.unit]) mS :=
    mS_init_of syms_SL strs_SL (by rw [SipHashLeanH.linkOf_eq]; exact hdefsR)
      (by rw [SipHashLeanH.linkOf_eq]; exact SipHashLeanH.hdefs)
  ⟨mS, hi, sip_leanH_leanStartup.1 mS, sip_leanH_leanStartup.2 mS hi (sip_leanH_leanStartup.1 mS)⟩

end LffiBridge.Examples.LeanHStartup
