# Status of lean-c-ffi-proofs

## Toolchain

`leanprover/lean4:v4.38.0-rc2` (`c/lean-toolchain`,
`bridge/lean-toolchain`), shared with `lean-c-frontend` (kim-em/lean-c-frontend#432) and `lean-verified-c-compiler`
(kim-em/lean-verified-c-compiler#955); `asm_extern` moved in kim-em/asm_extern#135 (the rc1 moves were
kim-em/lean-verified-c-compiler#253 and kim-em/asm_extern#121). `lean_object_model` stays at 6c9b322, whose own
`lean-toolchain` names rc1; it builds unchanged on rc2.

## Milestones complete

None yet.

## In progress

- **Milestone 1, `c`:** the parts that need only `lean-c-frontend`. The
  package `c/` (`leanffi_c`, library `LeanFFIC`), requiring `core`
  (`lean_object_model`, kim-em/lean-object-model) and `lean-c-frontend`
  by commit (see *Open items*, *Deviations*). The header lock: one manifest, `c/csrc/lean.json` (GNU C17,
  `-DNDEBUG`, x86_64-linux, rejecting the profile class `bit-field-type`
  as `verified_extern`'s manifests do; the frontend's minimal `<math.h>`,
  `"minimalMath":true`, lean-c-frontend #299, PLAN.md's *Header profile*;
  roots: the toolchain's `include`, the
  frontend's own headers, the toolchain's Clang headers, and the host's
  C library headers as the machine root `usr`), with the expected
  records of its three primary files checked in (`c/csrc/lean.records/`),
  replayed by `lean-cfront-embed check` in the library's
  `extraDepTargets`, as the frontend documents, and by
  `scripts/check-c.sh`, with a self-test (in an isolated copy of the workspace,
  with the records unchanged, one changed byte of a C library header is
  reported by `check` and fails the incremental build of the
  already-built library, with the artifact cache off). `LeanFFIC` is the
  package's default target. The scalar fixtures:
  SipHash-1-3 and FNV-1a on a `UInt64` word, in C against `lean.h`
  (`c/csrc/src/siphash13.c`, `fnv1a.c`), frozen by `include_c`
  (`LeanFFIC.Fixtures.SipHash.unit`, `Fnv1a.unit`), with their Lean
  definitions (`siphash13`, `fnv1aWord`) checked on published vectors;
  theorems, decided by kernel reduction of the frozen literals (`decide
  +kernel`, lean-c-frontend #255; no `native_decide`), that each frozen
  AST defines exactly its symbol with external
  linkage (no other function or object, tentative definitions included),
  with its `uint64_t` prototype and a body, declares `lean.h`'s runtime
  prototypes with independently stated types and no definition, and
  defines its read accessors, with no diagnostic, all three units
  reading the same `lean.h`, and that `lean.h`'s unit has the minimal
  `<math.h>`'s six helpers (`isnan` and `signbit` for `float`, `double`
  and `long double`, names the default wrapper also uses; that their
  bodies are the minimal ones is the records' hash of `frontend/math.h`)
  and none of the default wrapper's other helpers, no pragma in a
  function body's outermost block and no `STDC` pragma outside the
  bodies (each well under 2 s in the kernel); that
  each of the three frozen ASTs is well typed (`Check.WellTyped` on
  `x86_64-linux`, `LeanFFICTests.WellTyped`: the evidence PLAN.md's
  `FrozenUnits` is to carry), by the frontend's checker in
  the kernel in parts (`Check.wellTyped_of_parts`, lean-c-frontend #270):
  per unit, the program's facts, its object and 47, 47 and 48 chunks of
  32 functions (1503, 1504 and 1505 functions), each a `decide +kernel`
  (alone, each at most 4.6 s of user CPU time and 1.42 GiB peak, 0.76 GiB
  of it the imports; 108 to 116 s of user CPU time per unit), in six
  modules that Lake builds in parallel (the 21 modules in 29 s of wall
  time, none above 1.45 GiB); the C itself, compiled by the host `cc` against the
  toolchain's `lean.h` and run on 2090 inputs, which `scalarcheck`
  regenerates in Lean, agrees with the Lean definitions
  (`scripts/c-fixtures.sh`, with self-tests). The axiom check
  covers `LeanFFI`, `LeanFFIC` and `LeanFFICTests`; the audit covers `c/` and `bridge/`.
  The statement layer is in `c`, its library `LeanFFI`, which requires
  lean-verified-c-compiler 5a92895f and its frontend (d4fe3bf7,
  kim-em/lean-verified-c-compiler#1168): `LeanEnv`, `LeanCImplements` and `LeanFnSpec.of`
  (`c/LeanFFI/Statement.lean`), the coverage proofs
  (`c/LeanFFI/Coverage.lean`) and `transport` (`c/LeanFFI/Transport.lean`).
  The rest of the milestone (`link` for the two fixture units, the
  generic `LeanCImplements.link` waiting on compiler link monotonicity,
  kim-em/lean-verified-c-compiler#913, and the exit: `LeanCImplementsAll` for the two fixtures,
  `StartupOK` and `StartupEstablishes`) is proved in `bridge/`, which
  requires `c`, for `bridge/`'s own frozen units (the `<stdint.h>`
  copies, and for FNV-1a and SipHash-1-3 the fixtures as written). The
  proofs over `c`'s own frozen units wait on decision 19; see *Waiting on*.
- **Milestone 2, `c`, the `lean.h` smoke test, its first half:**
  `#include <lean/lean.h>` with `-DNDEBUG` (`c/csrc/src/lean_h.c`)
  elaborates through `include_c` in the pinned environment with no
  diagnostic (`LeanFFIC.leanH`), and its frozen AST holds the runtime
  prototypes and read accessors above. Its second half, that the layout
  lemmas still hold, comes with those lemmas (milestone 2). Its record
  uses the minimal `math.h` wrapper that milestone 2's profile pins
  (lean-c-frontend #299, closing kim-em/lean-c-frontend#296): `lean.h`'s
  float min and max call its pragma-free `isnan` helper. Its frozen AST
  has 27 fewer functions than under the default wrapper (1503, the
  default wrapper's `fpclassify`, `isinf`, `isfinite`, `isunordered` and
  comparison helpers gone) and, printed by the frontend's C printer
  (`Emit.emitC`, a one-off check, not in `scripts/check-c.sh`), no
  `FENV_ACCESS` or `FENV_ROUND` pragma and no infinity constant
  (`__builtin_inf`), which the default wrapper's helpers had;
  `Frozen.lean`'s theorems check the cheap part of that in the kernel.

## Available

- `c` (`leanffi_c`): the header lock, the scalar fixtures frozen by
  `include_c` with their Lean definitions, and the `lean.h` smoke
  test's elaboration (`scripts/check-c.sh`).
- `c`'s library `LeanFFI`: milestone 1's statement layer
  (`LeanCImplements`, `LeanFnSpec.of`, `LeanEnv`), its coverage proofs
  and `transport`, against lean-verified-c-compiler 5a92895f
  (`scripts/check-c.sh`).
- `bridge/`: the proofs of `c`'s statement for the fixtures, over units
  frozen in `bridge/` (`scripts/check-bridge.sh`; see *Waiting on*).
- `scripts/audit.sh` (with `scripts/audit-selftest.sh`),
  `scripts/check-c.sh` and `scripts/check-bridge.sh` run locally
  everything CI runs.

## Open items

- **Deviations PLAN.md states (decision 13, PR #22):**
  - **The frontend pin.** `c` takes lean-c-frontend d4fe3bf7, the
    compiler's pin since kim-em/lean-verified-c-compiler#1168 (package
    `LeanCFrontend`; before that 650ee909, lvcc #1096, before that a467f1b8 (lvcc #978, where `c` first matched lvcc's pin), and before that 85c8b06, lean-c-frontend #299, the
    minimal `<math.h>`, which includes #291, the
    header cache's aliases, #284, the predefined-macro set each
    record hashes, #272, `inline_c`, #271, the header cache's bundled
    headers only, the frontend's headers on disk and the manifest
    locator, and #270, the
    kernel-friendly `WellTyped` checker and its compositional entry,
    with #255, kernel reduction of frozen ASTs, and #254, roots files),
    with the same `hardwarefloat` revision as the compiler (c992de6c).
    The pins are now equal, as PLAN.md requires before `c` requires the
    compiler. The move to d4fe3bf7, with the toolchain move to
    v4.38.0-rc2, re-recorded the three header records with
    `lean-cfront-embed update`: the hash of the toolchain's `version.h`
    changes, and each record gains the frontend's feature-query digest
    (`queries`); the manifest and predefined-macro digests are unchanged.
  - **The dialect.** GNU C17, PLAN.md's header profile: the frontend's
    ISO modes act as `-pedantic-errors` and reject `lean.h`'s
    `LEAN_CASSERT(...);` at lean.h:155 (an extra `;`,
    `parse.empty-declaration`). `verified_extern`'s C backend (its
    branch `c-backend`, verified_extern #18) compiles with `-std=gnu17`
    too (`pinnedFlags`, `c/lakefile.lean`:178).
- **The header lock's C library headers.** The records hash the host's
  glibc headers that `lean.h` reaches (34 files, through `<stdint.h>`,
  `<limits.h>`, `<math.h>` and `mimalloc.h`'s `<assert.h>`), recorded on
  Amazon Linux 2023 with `glibc-devel` 2.34-231.amzn2023.0.8, whose
  `linux/limits.h` is also that of its `kernel-headers`. CI's `c` job
  runs in that image, pinned by digest, with that `glibc-devel`; this
  stands in for the hashed header tree that compiler milestone 14 is to
  pin (PLAN.md, *Header profile*). On another host, `include_c` reports
  the first header that differs. The local binding of the root `usr`
  (`c/csrc/lean.local.json`) is not checked in; `scripts/check-c.sh`
  writes it. A workspace that has `leanffi_c` in its `.lake/packages`
  binds it from its root directory, with a roots file
  `cfrontend-roots.local.json` (lean-c-frontend #252, from #254); a
  checkout of `leanffi_c` outside the workspace (required by a path) is
  bound in that checkout, by `c/csrc/lean.local.json` or a roots file.

## Waiting on

- **Milestone 5, concurrency:** `lean-verified-c-compiler` milestone 10 (the concurrent
  per-invocation source statement, a `[from lean-ffi-proofs]` request
  on kim-em/lean-verified-c-compiler#236). The interference statement in
  lean-object-model's `Interference.lean`, and its concurrent interface
  (`GlobalInv`, `RelyRC`, the `GlobalInv` domains; main e98bdea), do not depend on
  it; the theorems about calls made from several threads, and the visibility half of
  `SafelyPublished` (PLAN.md, *Concurrency*), wait on it. No Lean release is
  waited on: the `m_rc` premise (lean-object-model's decision 32 b) replaces the
  relaxed-atomic RC change.

- **`c` package, milestone 1's statement and proofs.**
  lean-verified-c-compiler (lvcc) has published `CImplements`, `CallInTotal`, `CImplementsFrom` (#495) and `c_exec` (#704). The statement layer is in `c` (`c/LeanFFI/Statement.lean`, with `Transport`, `Coverage`, `Logic/Gate` and `Logic/TopLevelEntry`), which requires lvcc 5a92895f; the proofs are in `bridge/`, which requires `c` and lvcc 5a92895f:
  - `LeanCImplements`, `LeanFnSpec.of` and `LeanEnv`;
  - the call-in bridge is lvcc's (`TrackerTheorems/Logic/CallIn.lean`, from #884 for #729), with the expression rules it was drafted with here (`TrackerTheorems/Logic/Call*.lean` and the rest); `bridge/` keeps `BridgeInv.lean`, an adapter from its `RetIn` form to lvcc's `BodyOKWith`, `Call2`, a two-argument specialisation of lvcc's `CallN` that the assignment rules use, its rules for assignments from calls (`AssignCall`, `AssignInternal`), the `do` rules and `FnBlocks`, which lvcc does not have, and local versions, still in use, of rules lvcc now has in its own form (the compound assignment, lvcc's `Cpd`; `ConsBelow m`, lvcc's `ConsBelow m m.next`);
  - `lffi_xor`, FNV-1a and SipHash-1-3 proved end to end.

  The statement's shape is decision 18's (a): the 3-argument form, with the interim deviations PLAN.md lists (*The statement*, *Milestone 1's form*), and a `WellTyped` conjunct, proved for each fixture unit (7ca4cc9).

  The definitions have moved into `c` (PLAN.md, *Milestone 1's form*, item 5). What remains is the fixtures' proofs over `c`'s own frozen units, once each of these is met:
  - ~~**equal frontend pins:**~~ met: `c` and lvcc both pin lean-c-frontend d4fe3bf7 (lvcc #1168), on Lean v4.38.0-rc2; `c`'s header records were re-recorded for the move (the toolchain's `version.h`, and the records' new feature-query digest);
  - ~~**the intake classification:**~~ met: the statement's `intake` is lvcc's `SystemFiles.intake` (lvcc #853, for #731) of each unit's frozen manifest and record (`Embed.Included.manifest`, lean-c-frontend #463, at the pin d4fe3bf7), not the interim filename set (`Statement.lean`, deviation 2). This aligns the statement with the compiler's intake; that intake is itself not yet occurrence-aware (a header reached through both a user and a system path is classified user, conservatively), which stays open on lvcc's side (PLAN.md, milestone 1's needs);
  - ~~**the top-level gate:**~~ met: `LeanEnv`'s top level is the gate `topGate` (`Statement.lean`, deviation 3). Since lvcc #1122 (for #1072) the shared view names each function block's unit and function, and the gate allows a call in only at an address with exactly one call-in target (`CallTargetIn`, lvcc's `CallInTarget` as a contract sees it), that target an admitted symbol, with arguments meeting the `Pre` of every admitted entry for it. `LeanEnv` takes the link; the bindable statements' signatures are unchanged. `transport` uses `CImplementsFrom.topLevel_entry`, the entry-only transfer requested as lvcc #1181, proved here (`c/LeanFFI/Logic/TopLevelEntry.lean`). The fixtures' proofs are generic in the environment and hold under the gate unchanged; the non-vacuity run enters through it (`XorNonVacuity.gate0`), and it refuses an unadmitted target and an address with none (`gate_unadmitted`, `gate_no_target`);
  - **the fixtures' include (decision 19):** the compiler's intake of a `lean.h` unit took 124 s and 21.5 GB in the kernel; since lvcc #942 (linear loops, since lvcc 4f01568c) `decide +kernel` of lvcc's own intake takes 1.8 s (4.0 s with `SystemFiles.intake`'s classification), and the bridge's copy (`intakeL`) is gone. FNV-1a and SipHash-1-3 are proved for the fixtures as written, with `<lean/lean.h>` (`bridge/c/src/fnv1a.c`, `siphash13.c`, frozen in `bridge/`), as well as for their `<stdint.h>` copies. `check-bridge.sh` checks that those copies are `c/csrc/src`'s byte for byte. What remains is that these are `bridge/`'s units, not `c`'s: the frontend pins differed until lvcc #978, and the header profiles until `bridge/c/lean.json` took `c/csrc/lean.json`'s `minimalMath` (now checked byte-equal by `check-bridge.sh`). Since the d4fe3bf7 re-record, `bridge/`'s FNV-1a and SipHash-1-3 records match `c`'s byte for byte, `queries` included (before it they differed in that field only). The port is mechanical, but the intake and AST facts must still be rechecked against `c`'s units when they move. These are single-unit statements, with each unit's `LeanStartup` obligation and a startup memory meeting the invariant (`LeanHStartup.lean`); the combined link and the shared image (`Link`, `FixturesImage`) still use the `<stdint.h>` units. Each lean.h unit's `WellTyped` takes about 20 s in the kernel (lean-c-frontend #409, #410).

  Until lvcc #799 is fixed, plain `CImplements` is false for any function with a local or an internal call. So FNV-1a and SipHash are proved under `CImplementsFrom (EnvClosed ∧ ConsBelow ∧ FnBlocks)`.

  lvcc #913's bridge-only `link` (carrying a single-unit statement to a larger image) is deferred to milestone 2 (Kim, 2026-12-20; PLAN.md, *One admitted environment per image*); milestone 1's two-unit links are proved directly (`bridge/LffiBridge/Examples/Link.lean`). Its final premises (https://github.com/kim-em/lean-verified-c-compiler/issues/913#issuecomment-7884850274) need no change to `LeanEnv`: call-free source units (`L.NoCalls`, which SipHash-1-3's internal call fails until lvcc #944), and an invariant `NVa` on `va_arg` slots beside `ConsBelowFn`.
- **`c` package:** `lean-c-frontend` milestone 16 (kim-em/lean-c-frontend#225:
  `include_c`, pinned environments, the frozen AST, typedef names; and
  declaration provenance, kim-em/lean-c-frontend#194) is published and
  used by `c` (milestone 1's header lock and fixtures). It is no longer a
  blocker.

## Coordination

- kim-em/asm_extern#124, what asm_extern is expected to do with `core`,
  is tracked in lean-object-model's STATUS.md.
