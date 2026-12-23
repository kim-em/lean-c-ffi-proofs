/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lake
open Lake DSL

/-! The bridge (README.md): the call-in bridge and the fixtures' proofs of
milestone 1's statement (`c`'s `LeanFFI.Statement`), against
lean-verified-c-compiler. -/

package «lffi-bridge» where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩]

-- The `c` package of this repository: the statement layer (`LeanFFI.Statement`,
-- `LeanFFI.Transport`) the fixtures' proofs are stated in.
require leanffi_c from "../c"

require «verified-c-compiler» from git
  "https://github.com/kim-em/lean-verified-c-compiler" @ "5a92895f036708b864a5f521afd31702ab7afd89"

-- The object model (scalar `LeanRepr`, `AbiVal`, `Own`), for the
-- milestone-1 statement layer (`LffiBridge/Statement.lean`), pinned to a commit
-- of its main.
require lean_object_model from git
  "https://github.com/kim-em/lean-object-model" @ "6c9b322117483ebd5d322508f376278f63e8812d"

/-- The header lock of the units the library freezes with `include_c`
(as `c`'s `cRecords`; the frontend's docs/INTERFACE.md, *Embedding C in
Lean*, *Rebuilds*): the replay of every expected record of each manifest
the library uses. Its trace is the digest `lean-cfront-embed check`
prints, over the manifest, the records, every lookup and the raw bytes of
every recorded file, so a changed C file, header or record rebuilds the
modules that use `include_c`, which then report the drift. -/
target cRecords : Unit := do
  let some exe ← findLeanExe? `«lean-cfront-embed» | error "lean-cfront-embed not found"
  let job ← exe.exe.fetch
  let sysroot ← getLeanSysroot
  let dir : System.FilePath := __dir__
  job.mapM fun path => do
    let mut digests := #[]
    for m in #["c/lffi.json", "c/lean.json"] do
      -- `check` reports a drift on the standard error and still exits 0:
      -- fail on either, so a record no module opens yet is checked too.
      let out ← IO.Process.output
        { cmd := path.toString, args := #["check", "--sysroot", sysroot.toString, m], cwd := dir }
      if out.exitCode != 0 || !out.stderr.isEmpty then
        error s!"header lock: the records of bridge/{m} do not replay:\n{out.stderr}"
      digests := digests.push out.stdout
    setTrace (.ofHash (pureHash digests) "cfrontend records")

@[default_target]
lean_lib LffiBridge where
  extraDepTargets := #[`cRecords]
