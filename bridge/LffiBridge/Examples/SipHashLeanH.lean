/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Statement
import LffiBridge.Examples.SipHash
import LffiBridge.KernelRfl

/-!
# SipHash-1-3 against `<lean/lean.h>`: the intake, in the kernel

The fixture `c/src/siphash13.c`, which includes `<lean/lean.h>` as an
extern does, frozen under `c/lean.json` (the `usr` root bound by a
machine-local `c/lean.local.json`), as `Fnv1aLeanH.lean` does for FNV-1a.
Its intake and lookups are kernel reductions through `intakeL`
(`LeanFFI.intake_eq_intakeL`); the facts about its two functions are
checked by the kernel (`kernel_rfl`).

The statement is in `SipHashLeanHStatement.lean`, the `WellTyped`
conjunct in `SipHashLeanHTyped.lean`.
-/

namespace LffiBridge.Examples.SipHashLeanH

open LeanCFrontend LeanCFrontend.Ast LeanFFI

set_option maxRecDepth 100000 in
/-- The unit, frozen from `c/src/siphash13.c` under `c/lean.json`. -/
noncomputable def unit : Embed.Included := include_c "siphash13.c" using "../../c/lean.json"

/-- **The intake rejects nothing** (`LeanCImplements`'s first conjunct). -/
theorem unit_intake : (intake unit).2 = #[] := by
  rw [intake_eq_intakeL]; decide +kernel

/-- The source positions of `src/siphash13.c`'s unit, as a shift of
`src/siphash13_stdint.c`'s (`SipHash.psStdint`): the functions' text is
the same, three lines higher, after lean.h's preprocessed bytes. The
frontend's offsets after the `LFFI_SIPROUND` definition (stdint lines
18–24) are 7 bytes lower in this unit than before it, relative to the
stdint unit's: offsets count the preprocessed unit's bytes, which the
skipped multi-line definition fills in differently (lean-c-frontend #402
makes them offsets in the original file). -/
def psLeanH (l c o : Nat) : SrcPos :=
  { file := "src/siphash13.c", line := l - 3, col := c, offset := o + if l ≤ 16 then 204691 else 204684 }

/-- The post-intake program, through `intakeL`. -/
noncomputable def post : Ast.Program :=
  (LffiBridge.KernelIntake.intakeL (fun f => (systemFiles unit.record).contains f) unit.elaborated.program).1

theorem intake_fst : (intake unit).1 = post := by rw [intake_eq_intakeL]; rfl

/-- The post-intake definition of `name`. -/
noncomputable def defOf (name : String) : FunctionDecl :=
  (post.functions.toList.filter (·.symbol == name)).head!

/-- `lffi_rotl` and `lffi_siphash13`, after intake. -/
noncomputable def dR : FunctionDecl := defOf "lffi_rotl"
noncomputable def dF : FunctionDecl := defOf "lffi_siphash13"

set_option maxRecDepth 100000 in
theorem dR_body : dR.body = some (SipHash.rBody psLeanH) := by kernel_rfl

set_option maxRecDepth 100000 in
theorem dF_body : dF.body = some (SipHash.fBody psLeanH) := by kernel_rfl

end LffiBridge.Examples.SipHashLeanH
