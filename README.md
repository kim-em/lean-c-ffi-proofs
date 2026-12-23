# lean-c-ffi-proofs

The C side of proving that foreign functions written against Lean's
runtime compute their Lean definitions and follow Lean's
reference-counting discipline. It reads Lean's object model against C
that uses `lean.h`, frozen by `lean-c-frontend`'s `include_c`, and states
milestone 1's `LeanCImplements`, proved in `lean-verified-c-compiler`'s C
semantics. At `verified_extern`'s default `clang` level the proof stops
there, and clang and the frontend's C printer are trusted; at the `lvcc`
level `lean-cc`'s correctness theorem carries it to the bytes of an
image that passed the image check.

The object model itself (the heap model, object layouts, `LeanRepr`, the
RC discipline and the runtime contracts) is
[lean-object-model](https://github.com/kim-em/lean-object-model), Lake
package `lean_object_model`, namespace `LeanObjectModel`. This
repository requires it by git, from `c/` and from `bridge/`, pinned to
commit 6c9b322 of its main.

See [PLAN.md](PLAN.md) for the plan, [TRUST.md](TRUST.md) for what a
user trusts, and [STATUS.md](STATUS.md) for what exists.

## Layout

- `c/`: the Lake package `leanffi_c`: the library `LeanFFI` (the statement
  layer, namespace `LeanFFI`, below) and the library `LeanFFIC`: the header lock (`c/csrc/`), the scalar fixtures
  SipHash-1-3 and FNV-1a in C, frozen with `include_c`, the frozen
  `lean.h` of the smoke test, and their tests.
- `c/LeanFFI/Statement.lean` and its support (`Transport`, `Coverage`,
  `Logic/Gate`, `Logic/TopLevelEntry`): milestone 1's statement layer
  (`LeanCImplements`, `LeanFnSpec.of`, `LeanEnv`), `c`'s library `LeanFFI`
  (no header lock: it freezes no C). `c` requires lean-verified-c-compiler
  5a92895f and its frontend (d4fe3bf7).
- `bridge/`: a Lake project against lean-verified-c-compiler 5a92895f
  that requires `c` by its path here. The call-in bridge's adapter, and
  the proofs of `c`'s statement for `lffi_xor`, FNV-1a and SipHash-1-3. Its
  FNV-1a and SipHash-1-3 proofs cover both a `<stdint.h>` copy of each
  fixture and the fixture as written, with `<lean/lean.h>`, each frozen
  in `bridge/`, as single-unit statements with their startup
  obligations and startup memories (the combined link and the shared
  image are checked for the `<stdint.h>` units only); neither
  is about `c`'s own frozen units (decision 19, STATUS.md).
  [bridge/README.md](bridge/README.md) describes it.
- `scripts/`: the checks below.

## Checking

CI runs three jobs, each one script:
- `scripts/check-c.sh`: the header lock and its self-test, the library
  and its tests (which check the frozen ASTs), the axiom check of
  `LeanFFI`, `LeanFFIC` and `LeanFFICTests`, and the fixtures' C
  (`scripts/c-fixtures.sh`, which needs a host C compiler). The header
  lock's records hash the host's glibc headers, so on a host other than
  Amazon Linux 2023 with `glibc-devel` 2.34-231.amzn2023.0.8 it reports
  the first header that differs (STATUS.md, *Open items*).
- `scripts/check-bridge.sh`: builds `bridge/` and checks that every
  result `bridge/Axioms.lean` prints depends on the standard axioms only.
- `scripts/audit.sh`, with its self-test `scripts/audit-selftest.sh`:
  the forbidden-construct audit of the Lean sources of `c/` and
  `bridge/`.

Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and
[NOTICE](NOTICE).
