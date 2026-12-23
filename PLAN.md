# lean-c-ffi-proofs: proving C that uses Lean's object model

## Goal

Make it possible to prove, in Lean 4, that a foreign function written
against Lean's runtime computes a Lean definition, and releases and
produces references as Lean's calling convention requires. The functions
are C written against `lean.h`, proved in `lean-verified-c-compiler`'s C
semantics and compiled by clang or by `lean-cc`.

The meaning of Lean values in memory, the reference-counting
discipline and the contracts of the runtime functions that compiled code
calls are the object model's: the Lake package `lean_object_model` of
[lean-object-model](https://github.com/kim-em/lean-object-model), called
`core` below. This repository reads them against C, and provides the
proof tools. It has no attribute and does not read Lean's IR. Binding a
proved function to a Lean declaration is `verified_extern`'s job.

The main product is one statement shape, `LeanCImplements units sym
spec`: calling `sym` with arguments that represent Lean values, under the
stated ownership of each argument, returns a result that represents the
specified value, with the reference counts balanced and every object the
caller can still see unchanged. It is a statement about the C source.
`verified_extern` uses the same proof at two guarantee levels (its
decision 6d, kim-em/verified_extern#8):
- **`clang`**, the default: clang compiles the frozen unit, and is
  trusted;
- **`lvcc`**: `lean-cc` compiles it, and `lean-verified-c-compiler`'s
  `CImplements.toImage`, with the image check, makes it a statement
  about the loaded image.

Nothing in this repository depends on the level: `LeanCImplements` and
every milestone are the same at both. The level changes only what is
trusted (*The trust story*).

## Components

Two Lake packages, in two repositories:

| Package | Depends on | Provides |
|---|---|---|
| `core`: [lean-object-model](https://github.com/kim-em/lean-object-model) (Lake package `lean_object_model`, library `LeanObjectModel`) | Lean core and `Std` only | the heap model, object layouts, value representation, RC discipline, runtime contracts over the heap model |
| `c/`, here (Lake package `leanffi_c`, library `LeanFFIC`) | `core`, `lean-c-frontend`, `lean-verified-c-compiler` | layouts proved from `lean.h`'s AST, `LeanEnv`, the `lean.h` specification library, `rc_balance`, `LeanCImplements`, the `lean.h` smoke test |

`asm_extern` requires `core` only, so it does not pull in the C
toolchain, the frontend, the compiler or a second Kraken.
`verified_extern` requires both.

`c/` is a directory of this repository, and `core` is the root package of
lean-object-model. Lake reuses packages by name, so the package names are
distinct from `verified_extern`'s. Library and module names are
proposals. The namespace is `LeanFFI` (`core`'s is `LeanObjectModel`).

Labels such as Q-B or Q-E name the design questions that were settled
when the four-repository split (`lean-c-frontend`,
`lean-verified-c-compiler`, `lean-ffi-proofs`, `verified_extern`) was
approved; the text here states each answer.

## Ground rules

- **Licence:** Apache-2.0. Add `LICENSE` (the full Apache License 2.0
  text) and a `NOTICE` file with copyright "Lean FRO, LLC" in the first
  commit. Every Lean file starts with:

  ```
  /-
  Copyright (c) 2026 Lean FRO, LLC.
  Released under the Apache License 2.0; see LICENSE and NOTICE.
  -/
  ```

  Every file in this repository is original work.
- **Sources.** Work from this plan and the sources recorded in
  lean-object-model's `docs/SOURCES.md`. It starts with:
  - the pinned toolchain's `include/lean/lean.h`, `config.h` and
    `mimalloc.h`;
  - Lean's own sources at the pinned toolchain: the compiler's layout and
    signature code (`ToImpureType`, `EmitC`, `InferBorrow`), the runtime
    (`src/runtime`), and its RC model (`tests/verif/Verif/runtime/RC.lean`);
  - the companion repositories: `lean-c-frontend`,
    `lean-verified-c-compiler` and `asm_extern`, with their documentation;
  - the ISO C standards (N1570, the C17 final draft), the System V AMD64
    psABI and the ELF gABI.
- **Excluded.** The same exclusion as `lean-verified-c-compiler`'s
  *Ground rules*: do not use any publication whose primary subject is an
  existing verified C compiler, its memory models, or systems derived from
  it, and do not read, run or adapt any existing C compiler, verified
  compiler, formal C semantics or port of one, or their proofs. Design the
  heap model, the RC discipline and the proof tools from the requirements
  here. Tools are not excluded: the companion `lean-cc`, and the pinned
  toolchain's own compiler for building fixture harnesses and the
  runtime, are used as tools, never as sources.
- **Language and dependencies:** Lean 4 and Lake. No Mathlib.
  - **Toolchain:** the pin shared with `asm_extern`, `lean-c-frontend` and
    `lean-verified-c-compiler`, now `leanprover/lean4:v4.38.0-rc2`. Bump it
    together with them.
  - `c` takes `lean-c-frontend` at the commit `lean-verified-c-compiler`
    pins, so the build has one frontend: `c` requires
    `lean-verified-c-compiler` (for the statement layer), and both pin
    lean-c-frontend d4fe3bf7 (lean-verified-c-compiler #1168). Before
    `c` required the compiler it pinned a later frontend commit than the
    compiler's for a while (STATUS.md, *Deviations*); the pins were made
    equal first.
  - Dependencies are pinned by commit and fetched from GitHub, never
    through local paths. The one exception is `bridge/`'s requirement of
    `c`, a directory of this repository (`require leanffi_c from "../c"`),
    so the fixtures' proofs are checked against the statement in the same
    commit.
- **Proofs:** no `sorry`, no `axiom`, and no project `@[extern]` or
  `@[implemented_by]`. Every theorem a consumer relies on prints only
  `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`,
  and CI checks it.
- **CI.** From the first milestone: `lake build` of `c` and of
  `bridge/`, the tests, the axiom check, and the forbidden-construct
  audit (`scripts/check-c.sh`, `scripts/check-bridge.sh`,
  `scripts/audit.sh`). Main is always green.
- **Working practice:** as in `lean-verified-c-compiler`'s PLAN.md:
  topic branches, the `decisions-ledger` skill for every question to the
  human, Codex review on green CI, squash-merge.
  - **Changes that wait for the human:** this `PLAN.md`, `TRUST.md`,
    and the trusted definitions it lists (*The trust story*). Label such
    PRs `needs-human-review`.
  - **Upstream Lean.** Agents never open PRs or issues on
    `leanprover/lean4`. Proposals are drafted here and offered to the
    human, as Kraken changes are in the companion plans.

## Provenance statement

The trusted definitions here describe Lean's own runtime: its object
layouts in `lean.h`, the compiler's constructor layouts, and the runtime
functions' behaviour. They are written from those sources and from the
companion repositories' public interfaces. The C-level statements are
over `lean-verified-c-compiler`'s C semantics, used through its public
definitions.

## The trust story

What a user of `LeanCImplements` trusts from this repository and from
`core`, listed with each item's evidence in `TRUST.md` and in
lean-object-model's `docs/TRUST.md`. The rows hold at both
guarantee levels, except that the `m_rc` premise's row, at the `lvcc`
level, covers the frozen units' own accesses only if milestone 5 does
not give the proof and `lean-cc` the relaxed program; it covers
separately compiled code sharing the heap either way (*Concurrency*);
*Guarantee levels*, below, says what each level adds.

| Trusted | Evidence |
|---|---|
| `Encodes`: the runtime builds objects as the heap model says | layouts proved from `lean.h`'s AST (in `c`); fixtures against the runtime's objects (load-bearing at the `clang` level) |
| the frontend's layout of `lean.h` agrees with the runtime as built by the toolchain, and at the `clang` level with the extern as clang compiles it | the frontend's layout cross-checks against GCC; fixtures against the runtime's objects, which at the `clang` level are the only evidence that clang lays out `lean.h`'s structs as the proofs assume |
| `LeanRepr` instances for core types | fixtures: values built by Lean code, by the runtime and by compaction |
| derived `LeanRepr` reads the compiler's `ctorLayoutExt` | the same data the compiler emits from; fixtures |
| the runtime-function contracts (about ten, *Runtime contracts*) | fixtures per allocator path; the RC model in Lean's tests |
| `LeanEnv.topLevel`: Lean code calls in with valid objects and sound counts, and with `AllocView` at entry: every heap-backed object reachable from the arguments is a live block of the runtime's allocator, with the base and extent its allocation recorded (the tag and field counts do not fix a constructor's scalar payload size), its represented fields fitting that extent and exact size agreement where a sized free needs it, persistent ones included; compacted and image-resident objects have count 0 and no entry; only non-persistent objects may be freed | Lean's compiler and runtime, as every extern trusts; the allocator contracts' responses keep `AllocView` up to date during the call |
| no other thread acts during a call (the compiler's sequential target). An MT-tagged argument is allowed, concurrent interference is not. This stays the premise of every certificate without a concurrent one covering both its private state and the heap, after milestone 5 too (a scalar extern mutating a private `static` can race with itself); and state an entry reads that another thread initialised reaches it through a happens-before edge (safe publication), and conflicting accesses of calls on different threads (two write-only calls to one private `static` included) are ordered by happens-before, in a multithreaded host with only sequential certificates too, at both levels | the compiler's sequential theorem; from milestone 5 the next rows replace it only for concurrent certificates |
| from milestone 4, at entry: a live (not sticky) MT object's logical count is the global number of its outstanding references, in the heap and held by every thread, corrected, at sequential entry as during interference, by the one signed ledger, which milestone 4 defines with its entry cases (a sequential call can begin with another thread paused mid-transfer) and milestone 5 proves preserved by interference, with all its cases (deletion in progress included) (a thread paused inside `lean_del_core` before the call can leave a decremented child still in its parent): minus each physical edge already written but awaiting its increment (`lean_copy_expand_array` writes a child pointer into its fresh result before incrementing the child), plus each obligation whose physical edge has gone but whose decrement is still pending; each call owns a portion; a fully frozen MT count (`LEAN_RC_STICKY`, not a snapshot inside the drop band, which a drop that passed its check can move back out of) is not freed by the drops pending in that state, given lean.h's own bound on the sum of the adjustments that have passed the sticky check but not yet done their RMW (one `lean_inc_ref_n` can subtract up to `LEAN_RC_INC_MAX`): that sum stays below the headroom that keeps a frozen MT count multi-threaded, out of the single-threaded overflow range and away from wraparound, as `frozen_shared_count_stays_shared` states; lean-object-model states this, per state, as the trusted `Headroom` (#47), a premise on the workload, not only on the runtime: it bounds every pending increment, checked or not (an edge written before its increment counts whether its check has run), and, while a count is frozen or has lost a reference to a skipped increment, its pending drops. It is per state, not a lifetime guarantee: it bounds pending increments against the single-threaded overflow range, and, while the count is at or below `LEAN_RC_STICKY` or has a skipped increment, pending drops against `LEAN_RC_STICKY_DROP`; once a count is back above `LEAN_RC_STICKY` with no increment skipped, the pending-drop bound lifts and later drops may free it; whether such a final drop is sound (no reference whose increment is still pending, say) is the ownership conditions', not `Headroom`'s; `frozen_shared_count_stays_shared` gives the lower bound against underflow. A program can break it while the runtime stays safe (`lean_mk_array` of enough copies of a count near `LEAN_RC_STICKY`), and outside it the guarantee says nothing | Lean's runtime, kept after the `m_rc` premise and `lean-verified-c-compiler` milestone 10 too, which do not show that the separately built runtime starts with the right ledger or bounds pending adjustments; stated in lean-object-model's `docs/TRUST.md` until a runtime proof discharges the runtime's part; `Headroom`, a restriction on the workload that a runtime-safe program can break, stays a premise stated to users with the current ledger |
| from milestone 5: during a call, on the objects reachable from the call's references, other threads change only RC fields of MT objects, by the modelled primitives, preserving the whole-heap global count (`GlobalCount`: every object outside the deletion set with a raw count, single-threaded and sticky ones and objects unrelated to the call included, so an unaccounted `lean_mark_mt` reset anywhere in the heap is outside the guarantee), and free none of them; elsewhere they may free, allocate and write objects they hold exclusively (milestone 5) | Lean's runtime, kept after the `m_rc` premise and `lean-verified-c-compiler` milestone 10 too, which supply atomic operations and a refinement theorem but no proof that the separately built runtime's threads keep this discipline; stated in lean-object-model's `docs/TRUST.md` until a runtime proof discharges it |
| from milestone 5, for closure-argument bindings: the closure's application stays within the modelled operations: it does not re-enter a verified symbol, reaches no promise or `external` object, forces no unforced thunk and waits on no task; it meets the runtime effect contract a call would (RC balance, frame, allocation lifetime, permitted ends); its entry heap consists of supported reachable objects in valid runtime storage (decoding in the compiler model, `DecodesC` with its provenance, stays a coverage obligation, not part of this premise); and a supplied closure's code computes the Lean function it represents (as Lean's compiler produces it; an ordinary `@[extern]` it calls is trusted as every extern is), since `lean_apply_*` only dispatches to the stored function pointer | a premise of the conditional binding, stated to users |
| allocation provenance is separate from the right to free: a heap-backed object marked persistent (`lean_mark_persistent` sets its count to 0 and keeps the mimalloc block) keeps its `AllocView` entry but may not be freed; compacted and image-resident persistent objects have no entry | the runtime's behaviour; the `lean_mark_persistent` contract records it |
| from milestone 5, the `m_rc` premise (lean-object-model's decision 32 b): `lean.h`'s plain (non-atomic) reads and writes of `m_rc` behave as `memory_order_relaxed` atomic loads and stores (every store one access of the whole aligned 32-bit word, every load one access of the word or of a part whose other bytes are unused, and whatever the compiler does with them a behaviour the relaxed-atomic program allows); header initialisation and `LEAN_ASSUME` act on fresh objects and are outside it, as is the separately built runtime | lean-object-model's `scripts/rc-codegen-check.sh`, a fact about the compilers it checks, not about C11; stated in lean-object-model's `docs/TRUST.md`, with the exact accesses it covers |
| from milestone 5, for totality of concurrent calls: the invocation's thread is scheduled fairly and the runtime makes progress (without it, the concurrent guarantee is safety and correctness on return) | a premise stated to users |
| `LEAN_ABORT_ON_NONLINEAR` is unset in the environment, since the runtime reads it with `getenv` and then panics on copying a linear-marked array | a condition of the guarantee, stated to users |

**Guarantee levels.** What else is trusted depends on how the unit is
compiled, as `verified_extern`'s `docs/TRUST.md` states with a column
per level:

| | `clang` | `lvcc` |
|---|---|---|
| the frontend's elaboration (that the frozen AST is the C that is compiled) | trusted | not trusted: the proof is about the frozen AST, and `lean-cc` compiles that AST |
| the formal C semantics gives the AST its intended meaning | trusted | trusted |
| compilation of the frozen unit | trusted: clang | not trusted: discharged by `toImage` and the image check |
| `lean.h`'s inline functions as compiled | trusted: clang compiles them | not trusted: compiled C with proved specifications (from milestone 5, for concurrent certificates, their `m_rc` accesses as relaxed atomics stay trusted unless the intake gives the proof and `lean-cc` the relaxed program; *Concurrency*) |
| the layout constants agree with the compiled extern | trusted: evidence is the fixtures against real runtime objects | proved against the frozen AST; agreement with the runtime is the trusted row above |
| the image-level premises below | not applicable: there is no image theorem | as listed below |

At both levels every proof, `c_exec` and `rc_balance` are checked, and the
`lean.h` inline functions have proved specifications against the frozen
AST. At the `clang` level the guarantee is that the C source meets the
spec under the C semantics, so it holds of the binary to the extent that
clang, the frontend and the C semantics agree. The layout fixtures
(*Testing*) are then the evidence that the structs clang compiles match
those the proofs read.

At the `lvcc` level: not trusted: every proof, `c_exec`, `rc_balance`,
the `lean.h` inline functions (compiled C with proved specifications),
the layout constants (proved against the frozen AST), the frontend's
elaboration (the proof is about the frozen AST itself), and the
compilation of the frozen AST (discharged by `toImage`). `toImage`
carries a proof about the frozen AST
to the linked bytes. Two things stay trusted, from
`lean-verified-c-compiler`'s trusted base and the table above: that the
formal C semantics gives the AST its intended meaning, and that the
AST's layouts match the separately built runtime's; for concurrent
certificates (milestone 5) also the `m_rc` premise: for the frozen
units' own accesses unless the checked intake gives the proof and
`lean-cc` the relaxed program, and in any case for the plain `m_rc`
accesses of separately compiled code sharing the heap (Lean callers,
callback closures; *Concurrency*). `toImage` also has
premises at the image level:
- the image check establishes the link (`LinkedFrom`);
- `StartupOK` is proved (startup is safe), and, separately,
  `StartupEstablishes`: every matching startup's waiting state satisfies
  the common invariant `Inv` (*The statement*). Safe initialisers do not
  establish a nontrivial `Inv`, so neither obligation implies the other;
- footprint coverage, that the loaded footprint, the runtime stack and
  relocated addresses lie in `E.imageArea`, is proved by the binder:
  `LeanEnv` takes the image area as a parameter, and `verified_extern`
  builds it from the loaded layout;
- the source link's well-formedness (`C.Linked.WF`) is checked by the
  compiler on the linked units;
- these stay assumptions:
  - the loader relation (`Open.LinkLoaded`);
  - a matching startup;
  - the boundary relation (AbiMatch) for live calls, which relates both
    the ABI events and the shared snapshots, the source-definedness
    mask included. Establishing it for a live call rests on two
    separate obligations (`verified_extern` lists the same two):
    - calling-convention conformance: Lean's callers are compiled by the
      toolchain's C compiler, not `lean-cc`, so that registers and
      addresses at a live machine entry match a source call rests on
      that compiler following the SysV ABI for the checked prototype;
    - live heap correspondence: the bytes behind the argument pointers,
      and the rest of the shared memory, match the source's
      shared-memory snapshot after the call-in's memory operations, so
      a checked prototype and a coverage proof are not a proof about
      the live caller's memory;
  - for bindings that use floating point, at both levels (`clang` too:
    a foreign callee can change rounding before returning), the compiler's
    floating-point environment premise (`docs/design/FLOATS.md` there):
    the default MXCSR control bits (rounding, flush-to-zero,
    denormals-are-zero, exception masks) and the default x87 control
    word at every transfer into compiled code, the entry and every
    return from a foreign call (a callee can break it before
    returning), which Kraken does not model, so neither AbiMatch nor
    the environment contracts catch it; and that no foreign component's
    observable behaviour depends on the floating-point status flags
    compiled code leaves behind (a callee branching on `fetestexcept`),
    the floats design's second premise (`verified_extern` lists the same
    premises);
  - an environment (Lean's runtime and the host) that makes progress
    and keeps its contracts.

A witnessed stack-exhaustion fault is not a premise but an outcome that
the guarantee permits; a stack-bound certificate rules it out only with
an entry headroom premise (a foreign caller may enter just above the
guard), which also accounts for foreign stack use before callbacks, as
compiler milestone 14 states. Footprint coverage says where the stack
is, not how much of it remains.

`verified_extern`'s trust story lists the same split.

## The packages

`core`'s section is in
[lean-object-model's PLAN.md](https://github.com/kim-em/lean-object-model/blob/6c9b322117483ebd5d322508f376278f63e8812d/PLAN.md#the-package) (at the pinned revision)
(*The package*).

### `c`

- **Layouts proved.** `lean.h`, frozen by `include_c` against the pinned
  toolchain's headers, and a lemma per layout constant of `core`, proved
  by `decide` on the frontend's layout of `lean.h`'s structs.
  - **Header profile.** In C, `lean.h` includes `<stdatomic.h>`, and
    `<math.h>` when Clang's elementwise min/max builtins are unavailable
    (`<stdlib.h>` only in C++). The toolchain ships only Clang's
    freestanding headers, so the pinned environment includes the host's
    glibc headers and its record hashes them. They are not vendored. On a
    host whose headers differ, re-elaboration fails with an error naming
    the file. CI provisions the same transitive glibc header tree that
    `lean-verified-c-compiler` milestone 14 pins (from a package pinned
    by hash), so the recorded bytes stay available after a runner
    update. Until that tree is published, the frontend-only checks (the
    header lock, the `include_c` fixtures, the `lean.h` elaboration test)
    may use an interim tree: the glibc headers of a container image pinned
    by digest. Milestone 2 and everything that feeds the compiler use the
    shared tree. The profile is pinned in CI: GNU C17 (`gnu17`), `-DNDEBUG`,
    the target, and the include roots. The pinned `lean.h` is not
    strictly conforming C17 (`LEAN_CASSERT(...);` at `lean.h`:155
    leaves a stray `;` at file scope), and the frontend's strict `c17`
    rejects it. `verified_extern`'s
    C backend (its branch `c-backend`) compiles with `-std=gnu17` too.
  - **Header lock.** Every `include_c` here has a checked-in manifest
    and expected record (`lean-c-frontend` milestone 16), wired into
    Lake by the frontend's documented pattern, so an incremental build
    revalidates them. The mechanism and the scalar fixtures' records are
    milestone 1's. The `lean.h` manifest and record need only the
    frontend and may land with them; the smoke test that builds on them
    (the layout lemmas, the compiler's intake) is milestone 2's.
  - **Header providers.** The manifest pins which headers provide what.
    `<stdatomic.h>` is the bundled Clang's, which uses the `__c11_atomic_*`
    builtins. `isnan` and `signbit` come from the frontend's virtual
    `math.h` wrapper, in the pinned fallback profile of milestone 2, not
    from glibc's `__builtin_isnan` and `__builtin_signbit`. With GNU or Clang macros,
    `lean.h` also uses `__builtin_add_overflow` and
    `__builtin_mul_overflow`. Freezing and compiling the whole `lean.h`
    therefore needs exactly these builtins, and the wrapper's helper
    bodies, in the frontend and in the
    compiler's intake (its builtins and floats slices). Each missing one
    is a `[from lean-c-ffi-proofs]` request, and the list is checked by the
    full-header intake test. The rc1 `lean.h` defines `LEAN_ASSUME` as
    `__builtin_assume` under `__clang__` and through
    `__builtin_unreachable` under `__GNUC__`; the profile pins the branch
    the frontend and the intake support (support for the other builtin
    is a request), and the full-header test retains
    `lean_sarray_ensure_exclusive`, which uses it, before owned-array
    proofs rely on it.
- **`DecodesC m H`**: `Encodes H` read through the shared view of a
  `C.Mem` (integer bytes, and the address bytes of stored pointers, which
  are revealed because they are shared), together with what C access
  needs beyond bytes: each object lies in one live block of sufficient
  extent, suitably aligned, and each pointer to an object has that
  block's provenance. Tagged immediates (`lean_box(n)`, an odd word, as
  `some 0`'s payload or an `Array UInt8`'s elements hold) are a separate
  decoding case: a pointer-typed field holding one needs no block and
  no provenance. Identical bytes split across two adjacent blocks do not
  satisfy it. The canonical entry relation and its coverage proof use
  `DecodesC`.
- **Runtime contracts** (`LeanEnv.contracts`), the `core` contracts as a
  contract library for `lean.h`'s `LEAN_EXPORT` declarations
  (`lean-verified-c-compiler` milestone 14, *Contract libraries*), checked
  against `lean.h`'s declarations:

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_alloc_small_object_core` | `pre`: a positive, 8-aligned size of at most `MI_SMALL_SIZE_MAX`. A fresh 8-aligned block of that size, with `m_cs_sz` initialised as the pinned mimalloc path does; on failure, the process ends through the out-of-memory panic | 3 |
  | `lean_alloc_object` | `pre`: a size of at least the object header. A fresh 8-aligned block of that size, with `m_cs_sz` set to zero; on failure, the process ends through the out-of-memory panic | 3 |
  | `mi_malloc` | a fresh 8-aligned block of the requested size, or null; a zero-size request that succeeds gets a positive modelled extent (the allocator's minimum block), which the free contract carries, since the compiler's `Mem.EnvOps.alloc` needs a positive extent | 3 |
  | `lean_inc_heartbeat` | no object-heap writes; returns | 3 |

  The runtime's heartbeat counter (a thread-local that
  `lean_inc_heartbeat` and `lean_alloc_small_object_core` increment, and
  that Lean code can read through `IO.getNumHeartbeats`) is outside the
  modelled heap and outside the guarantee.

  Only the toolchain's mimalloc build (`LEAN_MIMALLOC`) is modelled, and
  the fixtures use it. Allocation proofs permit the failure outcomes: a
  process end through the panic is a permitted process end of the spec
  (`CallInTotal`), and a null from `mi_malloc` is a result the code must
  handle. `LeanFnSpec` therefore has a field `ends`, the process ends it
  permits. `LeanFnSpec.of f` permits exactly the out-of-memory ends, and
  the condition depends on the trace, not on the kind of end (`ends` is
  a predicate on the call's trace and terminal event). There are
  two shapes:
  - a terminal response of a trusted allocating runtime call: the
    pinned `lean_alloc_object`, the copy helpers that allocate inside,
    and from milestone 5 the allocating big-number operations
    (`lean_nat_big_add` allocates its result `ByteArray`)
    panic within the pending call and never return, so the process end
    is that call's own response, and those contracts list it;
  - a visible failure followed by an explicit panic: `mi_malloc`
    returns null, and the code then calls the out-of-memory panic.

  A process end (`exit` or `abort` in the trace) does not say why it
  happened, so both shapes need the trace to show the allocator call.
  The allocator contracts give their failure responses as distinct
  responses, which compiler milestone 14's memory-aware contracts
  support. A trusted helper that allocates inside the separately built
  runtime (`lean_alloc_object` calls `mi_malloc` there) has no inner
  event to show; its contract's distinct terminal response is the
  evidence, and that response, as an event in the trace, is what the
  process-end outcome of `CallInTotal` and `toImage` carries (the
  trace request to compiler milestone 14). The binder checks that
  a bound spec permits no other process end, so an unrelated panic, or
  calling the panic without a failed allocation, is not permitted.

  | Function | Contract | Phase |
  |---|---|---|
  | `lean_internal_panic*`, `lean_internal_panic_out_of_memory` | no return: `abort` or `exit` only | 3 |
  | `mi_free`, `mi_free_size` | `pre` (on `AllocView`): the pointer is the base of a live block that the toolchain's mimalloc allocated, not an object inside a compacted region; for `mi_free_size`, the size it was allocated with (the runtime's own `lean_dealloc` uses it; `free_sized` is a weak wrapper around plain `free`, a different allocator, and has no contract in this profile); and the caller holds the right to end the block's lifetime: for an initialised object, the last reference, held exclusively; for a raw block that never became an object (a temporary from `mi_malloc`), exclusive ownership of the block, which the allocation's response grants. Response: the free of exactly that block | 4 |
  | `lean_free_object` | restricted to the tags proved: scalar arrays, strings and arrays, whose block size the runtime derives from the header and capacity, and for which `pre` requires that size to agree with the live allocation at the object's base in `AllocView`; and constructors, which the pinned mimalloc path frees through `lean_free_small_object` with `mi_free` and no size (the tag and field counts do not give the scalar payload size), for which `pre` requires only a live allocation at the object's base. In both cases the caller holds the right to end its lifetime. Response: the free of exactly that block. Closures follow with milestone 5; big numbers are scalar arrays on the pinned runtime | 4 |
  | `lean_dec_ref_cold` | `pre`: `RCSound`, extended to multi-threaded objects by the shared-count invariant (part of the trusted concurrency assumption); the caller holds a reference; the root is single-threaded with `rc == 1`, an overflowed single-threaded count (`LEAN_RC_STUCK_ST`, for which the runtime returns without writing), or multi-threaded (a single-threaded root with `rc > 1` below the overflow is `lean_dec_ref`'s inline path, not this helper's); and every object the call can touch, surviving children included, has a supported tag and count; and every block the deletion closure can free is live allocator-backed storage in `AllocView`, with the right to free it (a header built in a stack block, or an object created inside the unit and not allocated, is excluded), as for `lean_free_object`. Response, as a function of shared memory, following Lean's RC model: for a single-threaded `rc == 1` object, or a multi-threaded final drop from `-1`, the frees and child-count writes of the deletion closure, where a surviving multi-threaded child gets an atomic decrement; for a multi-threaded object above the final drop, one atomic decrement; no write at a sticky count. `external` objects (which run a registered finalizer) and promises (which are deactivated) are not supported tags until contracts for those effects exist | 4 |
  | `lean_copy_{sarray,string,expand_array}_nonlinear` | `pre`, per helper as the pinned runtime requires: the requested capacity is at least the original size (for `lean_copy_expand_array`, the expanded capacity it computes), and the byte size of that capacity stays within the runtime's checked size arithmetic, which otherwise panics in a way that is not an out-of-memory end. Consumes the argument; returns a fresh exclusive copy | 4 |
  | `lean_inc_ref_huge_n`, `lean_mark_mt`, `lean_mark_persistent` | RC writes only, for the marking helpers restricted to graphs their inline worklist holds (beyond it, `buffer<object*>` grows with C++ `new[]`, an allocation the contract does not model); `lean_mark_persistent` keeps the block's `AllocView` entry and removes the right to free it. `lean_mark_mt` negates a live single-threaded count rather than recomputing it, so `pre` requires exact accounting (count equal to the modelled references, no slack that `RCSound` would allow) for every object it newly shares. The pinned runtime sets `LEAN_RC_STICKY` instead when the negated count would reach `LEAN_RC_STICKY_DROP` or below, and for an overflowed single-threaded count; those cases are outside the contract's domain (`pre` requires every newly shared count to negate above the sticky band) until the contract and `RCBalanced` model them. `lean_mark_mt` and `lean_mark_persistent` traverse every descendant and call `lean_task_get` on a task, so `pre` requires every task in the traversed graph to be completed, and, for `lean_mark_persistent`, which sets counts to 0, that, from entry until marking finishes, no other thread holds or can acquire a reference into the graph (through a shared container outside it, say) and no RC adjustment on the graph is in flight or can begin (a decrement whose edge is already removed can pass its sticky check and commit after the 0 is written, so the milestone 5 ledger must show none pending); other graphs are deferred | 5 |
  | the supported big-number operations, for the pinned runtime: after the milestone 1 toolchain move to v4.38.0-rc1 (kim-em/lean-verified-c-compiler#253), a big `Nat` is a `ByteArray` object holding its `BigNat` (`Init.Data.Nat.Big`) and a big `Int` the `BigNat` of its magnitude followed by a sign byte `1` when negative, and the primitives are Lean code (`Init.Data.Nat.BigRuntime`, glue proved correct for every lawful `NumRepr`, over the runtime's `NumRepr`, trusted lawful) that allocate through Lean's allocator and end the process through Lean's out-of-memory panic; enumerated with their domains in `docs/`: `lean_nat_big_{add,sub,mul,div,mod,eq,lt,le}`, the `lean_int_big_*` counterparts and `lean_big_usize_to_nat` | per operation: on its domain, the result represents the mathematical value, and the allocating ones have the out-of-memory terminal response. An operation with a non-OOM failure is restricted to the domain where it has none (`lean_nat_big_shiftl` panics for a nonzero input shifted by more than `UINT_MAX`, so its contract covers shifts up to `UINT_MAX`), and a binding's coverage proof uses those domains: an extern that can reach such a call outside it is not bindable. Bodies opaque, with an explicit representation relation for entry arguments: a big `Nat` or `Int` built by the runtime represents the integer its `ByteArray` payload encodes (the `BigNat` digits, and the sign byte for `Int`), a stated trusted premise with fixtures, since tag and size alone do not identify the value at entry. The runtime pinned when this milestone starts is rechecked against this representation | 5 |
  | `lean_apply_*`, `lean_thunk_get_core`, `lean_task_get` | under a heap interpretation of closures and thunks. Thunks and tasks only when already completed: forcing a shared thunk can wait for another thread to publish its value, which changes an owning heap edge, not an RC field, and needs an interference model and a progress premise for the worker that these milestones do not give | 5 |

  Externs are compiled with `-DNDEBUG`, so `lean_notify_assert` needs no
  contract.
- **`LeanEnv`**, a `C.EnvSpec`: the contracts above, and a memory-aware
  top-level contract (decision Q-B a, `lean-verified-c-compiler`
  milestone 14). It is parameterised by the image area (constructed by
  the binder, *above*) and by the admitted specs, a list of
  symbols with their `LeanFnSpec`s: Lean calls in only to an admitted
  symbol, with arguments that satisfy its `Pre` and `RCSound`, and with
  the post-operation facts that imply `DecodesC`: the call-in's memory
  operations announce every block the spec's reads reach, with its
  extent and its storage kind (allocator-backed, with its allocator;
  compacted region; image-resident), `AllocView` being reconstructed
  from the allocator-backed announcements only; and a pointer read from
  a parent's raw bytes (an `Array UInt64`'s element box) is admitted
  only with decode evidence for its provenance (compiler #24), proofs
  that need it staying conditional until then, so a call meeting the abstract predicates
  cannot omit an announcement. The compiler's top-level view gives raw
  addresses and the shared projection, not provenance or allocator
  identity, so the evidence comes from two sources: the call-in
  decoding gives each pointer argument the provenance of the announced
  block it points into (the request to compiler milestone 14 below),
  and the announcement operation carries the block's allocator, which
  the view keeps for the block's lifetime (a `[from lean-c-ffi-proofs]`
  request to compiler milestone 14's memory-aware contracts). A block
  announced by an earlier call is reusable only while it is the same
  allocation: Lean can free it after that call returns and reuse its
  address, so the top-level environment operations between calls
  (the top-level `envStep`s of compiler FOLLOWUP-7, a dependency) retire
  a freed block's entry, and a later announcement at that address is a
  new block. Otherwise a block still live in the view is not announced
  again, and the gate takes its provenance and allocator from that
  earlier announcement. Binding coverage proves that real calls
  meet that gate. The
  top-level contract sees raw addresses (compiler milestone 14), so an
  entry lemma derives `DecodesC` from the call-in's current operations
  together with the retained evidence the gate keeps (live blocks
  announced on earlier calls, with their provenance and allocator, and
  the decode evidence for nested pointers, gated on compiler #24); that
  enriched entry interface is a milestone 2 dependency on compiler
  milestone 14. The memory
  operations a `callIn` carries announce the objects' blocks, and the
  call-in decoding gives each pointer argument the provenance of the
  announced block it points into, with that block's extent. Each
  pointer a proof dereferences, children read from the shared bytes
  included, is covered by such an announced block. That the call-in
  decoding gives these pointers provenance is a requirement on compiler
  milestone 14 (a `[from lean-c-ffi-proofs]` request if its interface
  does not state it).
  `LeanCImplements` admits its own `sym` and `s`, so the call-in it
  proves is never excluded by the top-level contract.
- **The `lean.h` specification library**: a function specification for
  each inline function used, proved once against `lean.h`'s frozen AST and
  applied to a user's unit when its definition matches. A hash only finds
  the candidate specification. The kernel then checks, by decidable AST
  equality, the body and everything in the AST that the proof depends
  on: the bindings it refers to and the layouts. The contracts of its
  callees are Lean predicates, not AST, so reuse also needs either the
  same instantiated contracts, or a kernel-checked proof of refinement in
  the right direction. The user's contract must accept every call the
  proof makes (its `pre` holds wherever the proof's did), and allow only
  responses the proof handles (its `allowed` implies the proof's). Read
  accessors first: `lean_is_scalar`,
  `lean_unbox`, `lean_sarray_size`, `lean_sarray_cptr`,
  `lean_string_size`, `lean_array_get_core`, `lean_ctor_get`.
- **Proof tools**, on `lean-verified-c-compiler`'s `c_exec`:
  - assertions in the logic only: `p ↦ₒ ⟨hdr, body⟩`, `ref p` (one
    counted reference), `p ⇝ v : α` (duplicable `Repr`), `uniq p`
    (from `lean_is_exclusive(p) == 1`), with soundness against
    `RCBalanced` and `FrameOK`. The value-level assertion `p ⇝ v : α`
    and its read lemmas live in `core` (`LeanObjectModel/PointsTo.lean`,
    `p ⇝[view] v`, over a byte reader). They depend on nothing in
    `c_exec`, so `asm_extern` uses them too, and `c` states its value
    facts with them over its memory's reader;
  - `exclusive_frame`: writing an object preserves every representation
    fact whose footprint is disjoint from it, given `uniq p` together
    with the right to mutate (`p` is owned or reused, not borrowed). The
    count check alone (`lean_is_exclusive`) does not say who holds the
    reference, so it is not enough;
  - `rc_balance`, which closes RC goals over a symbolic heap;
  - the `lean_repr` simp set.
- **The statement.**

  ```lean
  structure LeanFnSpec where
    own    : List Own × Own          -- arguments and result
    Pre    : List AbiVal → LeanHeap → Prop
    Spec   : List AbiVal → LeanHeap → Option AbiVal → LeanHeap → Prop
    ends   : List Event → ProcessEnd → Prop
                                       -- permitted ends, given the call's trace

  def LeanCImplements (units : List CUnit) (cfg : SourceConfig)
      (area : ImageArea) (Inv : PrivState → Prop)
      (sym : String) (s : LeanFnSpec)
      (reuses : List Nat := []) (others : List (String × LeanFnSpec) := []) :
      Prop :=
    C.CImplementsFrom units cfg Inv
      (LeanEnv area ((sym, s) :: others)) sym (s.toCSpec reuses)

  -- the form a binder accepts: proved before linking, for every area
  -- the frozen inputs, with the checked intake result
  structure FrozenUnits where
    frozen  : List IncludeC   -- the include_c constants themselves (AST,
                              -- systemFiles, the role-tagged occurrence
                              -- list, observed record, sidecar locator)
    units   : List CUnit
    intake  : frozen.map (fun e => intake e.ast e.systemFiles e.occurrences) = units.map (·, [])
                              -- each unit with an empty rejection list:
                              -- a successful intake, not a pruned unit
                              -- returned alongside rejections
    typed   : ∀ e ∈ frozen, WellTyped e.ast
                              -- or checked provenance from well-typed
                              -- elaboration; the clang facet and replay
                              -- validate it before accepting a unit

  def LeanCImplementsAll (fu : FrozenUnits) cfg Inv sym s reuses others : Prop :=
    ∀ area, AreaAdmissible fu.units area →
      LeanCImplements fu.units cfg area Inv sym s reuses others
  ```

  Intake can map different frozen ASTs or `systemFiles` sets to the
  same units, so the theorem names its frozen inputs through
  `FrozenUnits`: it holds references to the `include_c` constants
  themselves, not just their (AST, `systemFiles`) pairs, since two
  embeddings can give the same pair while selecting different sidecars;
  the binder reads each constant, its `systemFiles` set and its sidecar
  locator from it, and the kernel-checked `intake` field ties
  them to the proved units.

  The `units` are the compiler's post-intake units,
  `intake ast systemFiles occurrences` (`lean-verified-c-compiler`
  milestone 14),
  which is what `LinkedFrom` names: the raw frozen AST can contain
  system-header definitions that intake prunes. The binder checks that
  identity, with the `systemFiles` set, the role-tagged occurrence list
  and the post-intake digest, against replay. Layout lemmas may still use the raw AST.

  A per-module proof is checked before the image area exists, so bound
  theorems quantify over every admissible area (`AreaAdmissible`: the
  conditions on the area that the proof uses, such as containing the
  units' footprint); `link` and `transport` keep the quantifier. At the
  `lvcc` level the binder instantiates it with the area it constructs
  after linking and proves `AreaAdmissible` there; at the `clang` level
  no area is constructed, the quantifier stays, and footprint
  admissibility is a stated premise (`verified_extern`). Producing bindable
  `LeanCImplementsAll` theorems (in milestone 1's form, below) is this
  repository's milestone 1 exit;
  accepting and instantiating them is `verified_extern`'s milestone 1,
  downstream of it.

  `ends` is a predicate over the current invocation's trace and its
  terminal event, so an `abort` after a failed allocation is told from
  an unrelated one (*Runtime contracts*). `CallInTotal` and `toImage`
  must keep that evidence: the image-level process-end outcome carries
  the invocation's trace, so the permission is checked on it.
  Milestone 1's certificates use the first exit's fixed configuration
  (default visibility, no attribute overrides); others are refused
  until compiler milestone 14's link interop.
  `cfg` is the unit list's effective source-model settings, as compiler
  milestone 14 names them (effective default visibility and the other
  inputs of `srcOf` and source startup); the binder compares it with the
  replay record. `area` is the image area the binder constructs. `Inv`
  is the common invariant on the units' private state (*One admitted
  environment per image*): `C.CImplementsFrom` states the call from
  every waiting state satisfying `Inv`, and that the call preserves
  `Inv`. A separate obligation, `StartupEstablishes units cfg Inv`,
  says that every matching startup's waiting state satisfies `Inv`;
  `StartupOK` proves only that startup is safe. The invariant-relative
  form, the startup obligation and the trace in the process-end outcome
  are requirements on compiler milestone 14 (`[from lean-c-ffi-proofs]`
  requests where its interface does not give them). Replaying both
  source proofs does not give `toImage`'s call-safety premise for
  entries sharing private state, so the `lvcc` level also needs the
  invariant-relative `toImage` that #236 now specifies, or a checked
  bridge to `CImplements.toImage`, a separate dependency.

  **Milestone 1's form (decision 18).** The statement milestone 1
  publishes has three explicit arguments and no implicit ones, the shape
  `verified_extern` agreed its decoder will read (its decoder still reads
  an earlier stand-in, and does not yet read `LeanCImplementsFrom`):

  ```lean
  def LeanCImplements (units : List Embed.Included) (sym : String) (s : LeanFnSpec) : Prop :=
    (∀ u ∈ units, (intake u).2 = #[]) ∧ Defined (linkOf units) sym ∧
      (∀ u ∈ units, Check.WellTyped .x86_64_linux u.elaborated.program) ∧
      ∀ area, AreaAdmissible units area →
        C.CImplements (linkOf units) (LeanEnv (linkOf units) area [(sym, s)]) ⟨none, sym⟩ s.toCSpec
  ```

  A binding states `LeanCImplements units "sym" (LeanFnSpec.of sig f)`:
  `units` is argument 0, `sym` (a string literal) argument 1 and `s`
  argument 2, and `f` is argument 1 of `LeanFnSpec.of`. The `units` are
  the `include_c` constants themselves, so the form folds in
  `FrozenUnits`: its `intake` and `typed` fields are the first and third
  conjuncts, and `linkOf` links the post-intake units. It folds in
  `LeanCImplementsAll` too, as the area quantifier. `Defined` asks that
  `sym` have exactly one definition in that link: `C.CImplements` holds
  vacuously of a symbol the units do not define. `LeanCImplementsFrom
  Inv` is the same with `C.CImplementsFrom` under `EnvClosed ∧ Inv`.
  At milestone 1 these two are the bindable theorems: wherever milestone
  1 asks for `LeanCImplementsAll`, it means them, with no separate
  wrapper. The general form above, with `FrozenUnits` and
  `LeanCImplementsAll`, stays the longer-term target. Where milestone 1's form
  differs from it, the difference is interim, and the upstream issue
  that removes it is named:
  1. **Fixed parameters** (compiler #913, for `others` and `link`).
     `cfg` is the first exit's
     configuration (`Profile.base`, `x86_64-linux`, no PIC), its only
     value at milestone 1. `Inv` is `EnvClosed` alone in
     `LeanCImplements` (plain `C.CImplements`) and `EnvClosed ∧ Inv` in
     `LeanCImplementsFrom Inv`. `reuses` is empty: no scalar call reuses
     an argument. `others` is empty, and the admitted list is instead the
     statement `LeanImplementsAdmittedFrom Inv units admitted`, reached
     by `transport` from one theorem per admitted symbol. `LeanEnv`
     reads the admitted list (its gate, item 3), and the gates of two
     lists are not ordered in general (a longer list admits calls to
     other symbols; a second entry for the same symbol adds a `Pre`), so
     the compiler's `CImplementsFrom.topLevel_mono` (compiler #913, at
     the pin), which needs the new caller to permit no more everywhere,
     does not apply. `transport` uses an entry-specific transfer
     instead, `CImplementsFrom.topLevel_entry` (requested as compiler
     #1181, proved here, `c/LeanFFI/Logic/TopLevelEntry.lean`): the
     top-level contract is read only at the binding's own entry, where
     `SymAddr` and the binding's `pre` give the singleton list's gate
     whatever the longer list is (`c/LeanFFI/Logic/Gate.lean`). A generic
     `LeanCImplements.link` needs link monotonicity (compiler #913,
     deferred to milestone 2). Until then, `link`
     is proved for the fixtures' unit lists only: FNV-1a's unit at any
     position of a list, SipHash-1-3's unit first (its body proofs fix
     the unit index of its internal callee). `cfg` and `reuses` have no
     upstream issue: they are fixed at their only milestone-1 values,
     and return as parameters when a milestone needs another value.
  2. ~~**System headers by filename**~~ met (compiler #731 and #853,
     lean-c-frontend #463): the intake is the compiler's
     `SystemFiles.intake u.manifest u.record u.elaborated.program`
     (`VerifiedCCSpec/Frontend/SystemFiles.lean`), with the manifest
     `include_c` freezes in the unit (`Embed.Included.manifest`, its
     digest checked against `record.manifest` at elaboration). Its
     classification is the compiler's own for frozen units: a header's
     role is that of the manifest search root the record shows it found
     through, keyed by the file names locations give. The binder's replay
     still checks the post-intake identity (above).
  3. **Simplifications, sound at milestone 1** (compiler #237 for the
     first).
     - ~~`LeanEnv`'s top-level contract is `True`.~~ Met: it is the
       gate `topGate` (`Statement.lean`). Compiler #237's memory-aware
       contracts give `topLevel` the shared view, and since compiler
       #1122 (for #1072, in the bridge's pin 5a92895f) `ShKind.function`
       carries a function block's defining unit and name, so the gate
       reads the callee from the view and the link. A call in is
       allowed only if the address has exactly one call-in target
       (`CallTargetIn`: `CallInTarget`'s conditions as a contract sees
       them, a live shared function block there, of a non-variadic
       function its unit defines, `L.funDefIn`: the candidates
       `Step.callIn` chooses among, entering one whose definition is in
       the ABI relation's domain, `DefCovered`; the compiler's invariant
       does not exclude a
       zero-sized function block sharing an address), that target the
       external symbol of an admitted name, and the call's arguments meet
       the `Pre` of every admitted entry for that name. Eligibility reads
       the link's definitions for every block at the address, admitted
       or not, so `LeanEnv` takes the link (`linkOf units`) as well as
       the area and the admitted list; the bindable statements derive
       it from `units`, and their signatures do not change. The target
       must be the definition `funDefIn` selects and the external
       symbol's one definition. At a binding's own entry, `SymAddr` and
       the binding's `pre` give the singleton list's gate (`[(sym,
       spec)]`) in the shared view of each successful outcome of the
       entry's operations, where its `ContractOK` reads it, which is what
       `transport` uses (item 1). The fixtures' proofs are generic in
       the environment, so they hold under the gate unchanged; the
       non-vacuity run enters through it (`XorNonVacuity.gate0`), and
       it refuses an unadmitted target and an address with none
       (`gate_unadmitted`, `gate_no_target`). The scalar placement
       admission of milestone 1's gate is a different condition: the
       shared view does not show the private blocks and placement
       constraints it depends on, and until a top-level check can state
       it, the statement relies on `C.CImplements`' own premise, which
       assumes `CallAdmits` and `s.pre` of every call it covers.
     - `AreaAdmissible` is `True`. Milestone 1's C-level proofs use no
       property of the area, and a stronger `AreaAdmissible` only weakens
       the statement, so these proofs stay valid.
     - `toCSpec` reads `Pre` and `Spec` at `LeanHeap.empty`. The scalar
       representations read no heap, and `DecodesC` is milestone 2's.
  4. **`CImplementsFrom` for functions with a local or an internal call**
     (compiler #799). At the compiler's pin, plain `C.CImplements`
     cannot be proved for a function whose admitted calls reach a local's
     allocation or a call to a function of its own unit: the compiler's
     memory invariant admits starting memories where the local cannot be
     placed (`NoRoom.badMem_summary`, a concrete such memory) or the
     callee's function block does not exist (`NoFnBlock.noFnMem_summary`,
     and `first_call_wrong`: from it, SipHash-1-3's first internal call
     steps only to `.wrong`; that the run from entry reaches that call is
     argued in the module's comment, not proved). Until compiler #799 is fixed, such functions
     (FNV-1a and SipHash-1-3 among them) are stated as
     `LeanCImplementsFrom (ConsBelowFn (linkOf units)) units sym s`,
     with `ConsBelowFn L := ConsBelow ∧ FnBlocks L`. `ConsBelow` says
     that the memory's placement constraints are about allocated blocks
     only. `FnBlocks L` says that each function the units define has its
     live function block where the link puts it. Every startup memory
     has both properties, and the compiler's invariant alone gives
     neither; not every memory with them is a startup memory. Startup
     establishes them (`startupEstablishes_consBelowFn`:
     `StartupEstablishes` of `EnvClosed ∧ ConsBelowFn L` for units whose
     function blocks pass `fnBlocksCheck`), and a startup memory of each
     fixture unit is built as non-vacuity (`fnv_start`, `sip_start`). That the environment's operations between
     calls preserve `ConsBelowFn` is not argued yet: it is left to the
     image level, as for any `Inv` (*One admitted environment per
     image*). A function with no local and no internal call (`lffi_xor`)
     uses plain `LeanCImplements`. When compiler #799 is fixed, only the
     definition's body changes, not the bindings' statements.
  5. ~~**Where it lives** (compiler #728).~~ Met: the definitions are in
     the C package, `c` (`c/LeanFFI/Statement.lean`, with
     `LeanFFI.Transport`, `LeanFFI.Coverage`, `LeanFFI.Logic.Gate`
     and `LeanFFI.Logic.TopLevelEntry`), which requires compiler
     5a92895f and its frontend pin d4fe3bf7 (compiler #1168), one
     frontend for both (*Language and dependencies*). The fixtures'
     proofs stay in `bridge/`, which requires `c` by its path in this
     repository; they move to `c`'s own frozen units with decision 19. The
     `WellTyped` conjunct is the frontend's `Check.WellTyped`, which
     differed between the two earlier pins (lean-c-frontend #371's
     scoping and #377's `alloca` builtins were in the compiler's 9d5795b,
     not `c`'s 85c8b06); with one pin it is rechecked against `c`'s units
     when they move. Each `<stdint.h>` fixture unit proves it
     with one `decide +kernel` of the frontend's checker, in at most 4 s
     of kernel time (0.4 s for `lffi_xor`, 0.9 s for FNV-1a, 3.7 s for
     SipHash-1-3). The bridge's `lean.h` units (FNV-1a and SipHash-1-3
     as written) prove it the same way, in about 20 s each, nearly all
     of it lean.h's `static inline` bodies (lean-c-frontend #409, #410
     are to make it cheap); `c`'s tests prove it in parts (about 30 s
     of wall time).

  In the same form, `ends` is a predicate over the invocation's trace,
  whose last event is the process end (`C.CallSpec.ends`'s shape), rather
  than a separate `ProcessEnd` argument.

  **`LeanFnSpec.of f`**, for a Lean function `f`, is the spec that
  binding needs. Its `own` is computed from `f`'s signature as written.
  Its ABI classification is an explicit input, a `LeanSig` (the C
  argument list after erasure, each with its ownership and boxed or
  unboxed form, and the result), since EmitC can omit erased parameters
  and this package does not read IR; `verified_extern` checks the
  `LeanSig` against the final IR signature. Its representations are the
  canonical `LeanRepr` instances at that signature (built in, or
  derived from `ctorLayoutExt`): `of`
  takes no instance argument, so a custom instance that reads the same
  bytes differently cannot enter it, and a spec over another instance
  binds only with a proof that it agrees with the canonical one, which
  the theorem's statement exposes to the binder.
  Its `Pre` holds whenever each argument represents some value of its
  Lean type (in the instance's domain). Its `Spec` says that the result
  represents `f` applied to the represented arguments, and that every
  borrowed argument still represents the same value afterwards. More
  generally, every object reachable from a reference the caller still
  holds after the call keeps its representation, whether that
  reference was passed as a borrowed argument or is another alias of an
  owned one. Only objects the call holds exclusively (`uniq`) may be
  changed. An extern that mutates a shared `ByteArray` and then drops its
  owned reference does not meet the spec. RC changes are still allowed, for
  example returning an owned reference to a borrowed child. `verified_extern`
  binds only a spec that is `LeanFnSpec.of sig f.prototype`, whose
  `sig : LeanSig` it compares with the final IR signature, or one proved to
  imply it, with a `Pre` that every representing argument list
  satisfies. Binding also needs a coverage proof for the actual Lean
  signature: every supported ABI argument tuple, with its reachable
  runtime heap, satisfies the bound theorem's entry predicates. That
  covers encodings too: a `Float` instance must accept every NaN bit
  pattern Lean callers can pass, not just the canonical one. It is every
  valid runtime argument, not every logical value:
  a `ByteArray` larger than the 64-bit `m_size` field exists logically
  but can never be passed. Real inputs that the model omits still block
  binding, so a small-only `Nat` or `Int` argument cannot be bound before
  milestone 5. Results need less: the result's instance
  must represent every output that `f` produces on the covered
  arguments, which a bound proof shows. For example, a `String → Option
  Nat` whose result is at most the string's size gets a small `Nat`. A
  spec with a stronger `Pre`, an argument of partial domain, or a `Spec`
  unrelated to `f` is still provable here, but cannot be bound.

  **One admitted environment per image.** A theorem with `others := []`
  admits only its own symbol, but Lean may call another verified symbol
  first, and two modules may prove separate frozen units.
  - `LeanCImplements.link` lifts theorems over unit lists that define
    disjoint symbols to their concatenation, the image's full C unit
    list. At first it applies only to unit lists that neither call nor
    otherwise reach each other's symbols. Every external reference of
    each unit, to functions and to data, must resolve after linking as
    it did in its proof: to the environment, under the same contract.
    A unit that read an environment-supplied `extern` global must not
    find it defined by another linked unit. This is a checked condition. Linking units that call each other needs both a
    checked discharge of the contracts each assumed of the other and a
    termination argument for the linked calls, since two units can each
    be total against the other's contract yet diverge by calling each
    other once linked.
  - `LeanCImplements.transport` then moves a theorem to any admitted
    list that contains it. To avoid circularity, each theorem is stated
    over every waiting state that satisfies a common invariant `Inv` on
    the units' private state (for example their static variables), not
    just the state after startup. `StartupEstablishes` (not `StartupOK`,
    which proves only safety) establishes `Inv`, and every admitted entry
    preserves it. Between calls the environment runs too, and a
    `callIn`'s memory operations can write shared blocks, so `Inv` may
    depend only on private storage that is never shared (no escaped
    address); a unit whose invariant needs shared storage must instead
    prove that the intervening environment operations preserve it.
    Transport then needs only that every
    other admitted symbol has a theorem over the same units and the same
    `Inv`.
  - The audit covers the full image, but image-certificate composition
    (for `toImage`) uses the `lvcc` units only and their admitted
    entries, while the `clang` source audit still composes its own
    proofs over one admitted environment and common invariant (two
    clang entries sharing a private `static` need it even when an
    unrelated `lvcc` unit is linked in): in a mixed image
    with `verified_extern`'s `clang` units, a clang object cannot
    establish `LinkedFrom`, so its units are foreign code to the common
    `toImage` certificate, and the binder and the image check lift and
    transport each `lvcc` theorem to that partition. Those partition
    checks cannot see a direct reference between a `clang` unit and an
    `lvcc` unit, so the full-image audit rejects one, as
    `verified_extern` does, until a checked contract and termination
    bridge exists; classing the clang code as foreign does not supply it.
  - In a mixed image, assembly externs and C externs are checked
    independently, and neither calls the other. A call from C into an
    assembly extern would need a bridge proving that
    `AsmExtern.Implements` gives the C program's environment contract,
    at the ABI and in shared memory. That bridge is not in these
    milestones.
  - **Callbacks.** `EnvSpec.topLevel` admits only calls made with no
    external call pending. A nested call into a verified symbol, from a
    runtime function such as `lean_apply_*`, is checked against the
    pending call's `allowed` instead. So a runtime contract permits a
    callback only if its `allowed` requires the callback's `Pre` and
    `RCSound`, and contracts without such a requirement forbid callbacks.
    `lean_apply_*` calling the supplied Lean closure runs that closure
    in foreign code, which is an environment step, not a `callIn` to the
    units; a callback into the C units is a `callIn`. The first closure
    contracts (milestone 5) permit the former and reject every callback
    into the C units, verified or not (the compiler forbids callbacks
    into unproved symbols, and re-entering a verified one waits, below). Every foreign call
    a unit can reach needs a registered contract. The compiler gives an
    unregistered function `Contract.any`, which allows callbacks, so
    `LeanEnv` uses a fallback that forbids them instead. A pending
    inline-assembly block that may touch memory (the compiler's
    `asmMemory` predicate: a `memory` clobber, or nonempty basic `asm`)
    admits callbacks
    through its `AsmContract` (compiler milestone 14), which that
    fallback does not touch, so this certificate profile rejects such
    blocks in bound units unless their contract admits no callback.
    That a block keeps its `AsmContract`'s memory and control-flow
    effects (no write to a borrowed payload the proof assumes unchanged)
    is a trusted premise at both levels, as in `verified_extern`. At first,
    milestone 5's closure contracts also forbid a callback from
    re-entering a verified symbol. Re-entry needs a well-founded argument
    that the callbacks terminate, since the environment can call back
    promptly each time while the whole call still diverges. A valid Lean
    closure can nonetheless call a verified extern when applied, and can
    capture a promise or an `external` object, which the heap model
    excludes. So a closure-argument binding is conditional: on trusted
    premises that the closure's application stays within the modelled
    operations (it does not re-enter a verified symbol, reaches no
    promise or `external` object, forces no unforced thunk, as
    `fun _ => t.get` would, and waits on no task); that it meets the
    runtime effect contract a call would (RC balance, frame, allocation
    lifetime and permitted ends: a closure that returns the right value
    but leaks a counted reference to a capture breaks it); that its
    entry heap consists of supported reachable objects in valid runtime
    storage, a separate caller-side premise (decoding in the compiler
    model, `DecodesC` with its pointer provenance, stays a proof
    obligation of coverage and of the compiler #24 bridge), since a
    capture of a promise or `external` object breaks `DecodesC` at entry
    even if the
    application never touches it; and that it computes
    the Lean function it represents (a closure calling an ordinary
    `@[extern]` that returns the wrong value meets every other premise),
    stated in the trust table, recorded and reported by the binding,
    with coverage relative to them. Unconditional closure bindings wait
    until re-entry and those objects are covered.

  `toCSpec` packages `DecodesC`, `RCSound`, `RCBalanced` and `FrameOK`
  for `s.own`, and an allocation-lifetime postcondition on `AllocView`:
  every block the invocation and its callees allocate is freed (in
  milestone 5's concurrent form the allocation, free and reuse evidence
  is attributed to the invocation by its trace, so another invocation's
  block still under initialisation is not counted) by its end, or is an
  object reachable from the result or from a surviving root, or is
  backing storage owned by such an object (`AllocView` records the
  owner, as for a separately allocated backing buffer), so a
  temporary block that never became an object cannot leak unseen. A
  call that allocates and frees a temporary has the same final
  `AllocView` as one that never allocated, so `reuses`' no-allocation
  guarantee is stated on the call's trace of allocator events, which
  the successful-return outcome must carry as the process-end outcome
  does (the same `[from lean-c-ffi-proofs]` request to compiler
  milestone 14). The trace must be allocation-complete: a trusted
  runtime call can allocate and free inside (`lean_nat_big_sub` can
  build and destroy a temporary big number and return a tagged
  immediate), so the reachable runtime contracts report their transient
  allocations in the trace, or `reuses` is restricted to calls whose
  contracts cannot allocate. The same holds for allocators defined in
  the proved units, whose calls are not trace events: `reuses` relies
  on allocators outside the linked units, or on separate checked
  evidence for an internal one. That image-side form is a separate deliverable: until
  it lands, an image-checked `reuses` binding does not claim the
  no-allocation property. With `reuses := [i]`, an exclusive argument `i` is returned
  in place with no allocation.
- **The `lean.h` smoke test.** `#include <lean/lean.h>` with `-DNDEBUG`,
  through `include_c` at the pinned toolchain, elaborates with no errors,
  and the layout lemmas still hold. CI runs it at every toolchain bump.

## Concurrency, and the `m_rc` premise (decisions Q-E a and 32 b)

Through milestone 4 the guarantee is sequential: no other thread acts
during a call. A multi-threaded-tagged argument is covered, through the
global-count assumption at entry, but interference is not. From
milestone 5, multi-threaded objects rest on a stated assumption: during
the call, other threads change only the RC fields of the objects the
call's references protect, and free none of them, while elsewhere they
may free, allocate and write what they hold exclusively (milestone 5);
the extern touches RC fields only through `lean.h`'s RC primitives.

`lean.h`'s default RC path reads `m_rc` non-atomically
(`lean_internal_get_rc`) before choosing an atomic decrement for
multi-threaded objects. Under C11 that is a data race, which a
data-race-free concurrency theorem does not cover.

**The `m_rc` premise (lean-object-model's decision 32 b).** The
relaxed-atomic RC change to `lean.h` is drafted, not to be proposed
(its measured cost: the exclusivity check returns to every iteration of
`ByteArray` update loops; lean-object-model #46, #52). Instead a trusted
premise, stated in lean-object-model's `docs/TRUST.md`, says that
`lean.h`'s plain reads and writes of `m_rc` behave as relaxed atomic
loads and stores, so that in that model `lean.h`'s inline RC code has no
data race. Its evidence is lean-object-model's
`scripts/rc-codegen-check.sh`: for the toolchain's clang on x86-64 and
AArch64 at `-O2` and `-O3`, the whole code of each fixture RC function
against the relaxed-atomic patch's, up to reviewed differences; for the
host's GCC and clang on an x86-64 host, the accesses' shape only. Other compilers,
targets and inlining contexts (an extern's own, say) are covered by
the premise, not by the evidence. Milestone 5 applies
`lean-verified-c-compiler` milestone 10's data-race-free theorem to the
model in which these accesses are relaxed atomics. At the `clang`
level the premise covers the compiled program. At the `lvcc` level
`lean-cc` compiles the frozen AST itself and `toImage` carries that
AST's proof, so the proof and the compiler must see one program: either
the checked intake reads `lean.h`'s `m_rc` accesses as relaxed atomics
(so the post-intake `CUnit`s, which `LinkedFrom` names and the replay
check rebuilds from the frozen `include_c` AST, have them, and the
proof and `lean-cc` both take those units), or
the image guarantee rests on a trusted correspondence between the
plain accesses `lean-cc` compiles and the relaxed model, a trusted row
the `lvcc` column then carries for concurrent certificates. Which one is
open, for milestone 5's image part (a `[from lean-c-ffi-proofs]`
request to `lean-verified-c-compiler` when it starts). Either way the
inline RC code of separately compiled Lean callers and callback
closures sharing the heap is outside the checked intake, and stays
under the premise. The separately built
runtime is not covered: that it meets its contracts under concurrency
stays with Lean's runtime rows.

**The interface milestone 5 builds on** (lean-object-model main
e98bdea, 2026-12-21):
- the concurrent global invariant (`GlobalCount`, `GlobalInv`: the
  signed ledger of transfers in flight and deletion in progress; #40;
  `GlobalCount` is a whole-heap premise, stronger than the trust row's
  live MT counts: at every step, every object outside the deletion set
  with a raw count (a single-threaded `rc > 0`, and a multi-threaded
  count above `LEAN_RC_STUCK_ST`, its sticky-drop and frozen bands
  included) has the ledger-adjusted count, so an entry state with an
  unaccounted `lean_mark_mt` reset to `LEAN_RC_STICKY` anywhere in the
  heap, not only in the call's arguments, is outside the guarantee, as
  lean-object-model's `docs/TRUST.md` states; milestone 5's trust row
  and the concurrent binding's coverage proof state it so),
  `lean_mark_mt` and `lean_mark_persistent` contracts and the trusted
  headroom bound (#47);
- `RelyRC`: other threads' RC primitives as `Rely` steps (`EnvRC`; a
  trusted coverage claim that holds only for MT objects that reached
  other threads after `lean_mark_mt` and a synchronized handoff, so that
  their RC checks see the multi-threaded count (a persistent count-0
  object needs the handoff, not the marking), and each marking walk,
  `lean_mark_mt`'s as `lean_mark_persistent`'s, is one step only if no
  other thread steps on what it reads or writes while it runs, and a
  happens-before edge orders the walk's end before any other thread
  resumes RC operations on the objects it touched (`Mark.lean`'s
  quiescence premise; `lean_mark_mt` can inspect an already-shared child
  of a private parent, whose holder needs that edge, not a new
  handoff): milestone 5 needs that
  ordering as its own condition, besides the handoff to the call), and
  `Interleaved.valueAt_rc`, by which a call reads, after a run in
  which other threads took `EnvRC` steps, the value `p` held at entry,
  for a `LeanRepr.Local` type and only when the call's own steps are
  `Rely` steps on `p`'s footprint (a call that updates a held object's
  payload in place needs its own frame argument), and
  `Interleaved.reads_valueAt`, its case for a call whose steps leave
  the heap unchanged (#49). Using them needs `EnvRC` at every other
  thread's step, which asks, besides the global count and `Headroom`,
  that every object of the footprint is outside the deletion set (a
  count-0 object whose final MT drop has written 0 but not yet freed it
  included) and that each non-persistent one is `Protects`ed: its committed
  references (held ones, edges from a support, skipped drops and ghost
  entries) cover the call's references, at least one, plus the
  acquisitions pending or skipped (`incPending`, `skippedInc`) and the
  `stale` edges to it. A count backed only
  by a pending drop fails it, and it does not say which committed
  references are the call's, so this needs its own
  ownership argument in milestone 5. Likewise for in-place updates:
  `lean_is_exclusive` alone can pass while another thread holds a
  reference whose increment is pending, so the concurrent form of the
  `uniq`/`exclusive_frame` rule needs `StaleOnly` (or an ownership proof
  that gives it), and an ownership discipline that admits no new
  acquisition until the update finishes (`GlobalExclusive` describes
  one state);
- domains over `GlobalInv` for the drop (`DropPreGlobal`, #55), for
  `lean_free_object` and the object arms of `mi_free` and
  `mi_free_size` (the raw-block arm is not restated), for the scalar-array and string copies, and for the
  scalar-array and string `ensure_exclusive` (not
  `lean_ensure_exclusive_array`), with `GlobalExclusive` and
  `StaleOnly` (#56).
`SafelyPublished H p rd` is a premise of the read theorems, with two
parts: that the heap cut down to `p`'s physical footprint encodes at
all (closed, disjoint, each object laid out: a structural fact about
`H`, which a dangling slot behind an opaque edge breaks even with
every write synchronised), and that the call's reader agrees with that
encoding on the footprint spans (`Obj.footprint`) of the objects
reached through stable edges (visibility). Reads through closure
captures or opaque slots are not covered, nor is `m_rc` (outside the
footprint spans, the root's included), so publication discharges no RC
read and no `DropCounts` premise. It is this repository's to derive
(lean-object-model's decision 35 a): the structural part from the
entry heap invariant, the visibility part from compiler milestone 10's
happens-before edges from each object's initialisation and each
ownership handoff to the call (the safe publication need of
milestone 5 below). Both are needed of the final heap of the run, not
only at entry: the structural part does not follow from entry
encodability and `Rely` (a call's own step `RelyCount` allows can move
an MT count below `INT32_MIN`, which `Obj.WF` rejects), so milestone 5
proves the run keeps the protected footprint encodable, valid headers
included.

## Open for the implementing PRs

Implementation decisions, not design; each is settled in the PR of the
milestone named.
- Milestone 2 (intake test, round 19): an allocation witness retaining
  the checked-size helpers, so `__builtin_add_overflow` and
  `__builtin_mul_overflow` are checked before milestone 3 needs them.
- Milestone 2 (intake test): pin the role of the tested header roots, so
  that the manifest classifies `lean.h`'s occurrence as a system header
  and the subset test prunes unreferenced bodies.

## Testing

- **Fixtures** of runtime objects against `Encodes` and `LeanRepr`:
  objects from each allocator path, from Lean code, from the runtime's
  constructors, from compacted regions, and marked multi-threaded or
  persistent. A small C harness, compiled by the toolchain, dumps the
  bytes; a Lean test decodes them. At the `clang` guarantee level these
  are load-bearing trust evidence (*The trust story*), so the harness is
  also compiled by clang with the extern profile (GNU C17, `-DNDEBUG`), and
  checks `sizeof` and `offsetof` of `lean.h`'s structs against `core`'s
  layout constants.
- **Contract fixtures**: for each runtime contract, a C driver that calls
  the function on fixtures, with a counting build of the runtime where
  needed, and checks the response against the contract.
- **The RC model**: `RCSound` and the `lean_dec_ref_cold` contract agree
  with Lean's own RC model (`tests/verif/Verif/runtime/RC.lean`) on its
  states, including the sticky thresholds.
- **Non-vacuity** theorems for `LeanEnv` and each `LeanCImplements`
  example.
- **Examples**, each with `LeanCImplements` proved, under `examples/`.
  Binding, image checks and the difftest are `verified_extern`'s.

## Coordination

- **Producers.** `lean-c-frontend` (milestone 16: `include_c`, the pinned
  environment, typedef names, provenance) and `lean-verified-c-compiler`
  (milestone 14: its first exit, `CImplements`, `CallInTotal` and
  `c_exec`, for milestone 1; then memory-aware contracts, contract
  libraries and, for the image-level guarantee, `toImage`; milestone 4's casts, flexible
  arrays and bit-fields; milestone 9's atomics). Frontend milestone 16
  and compiler milestone 14 are proposed in kim-em/lean-c-frontend#188
  (merged) with its follow-up kim-em/lean-c-frontend#200, which adds
  the frozen `systemFiles` set and `elaboratePinned`, and in
  kim-em/lean-verified-c-compiler#236. The frontend
  (kim-em/lean-c-frontend#432), the compiler
  (kim-em/lean-verified-c-compiler#955; its rc1 move, #253, aligned the
  shared Lake packages) and `asm_extern` (kim-em/asm_extern#135) are on
  Lean v4.38.0-rc2, as are `c` and `bridge`; `core` (lean_object_model
  at our pin) names rc1 and builds unchanged on rc2. `asm_extern`'s
  move is an explicit milestone 1 dependency, and the gate needs a compiler revision that
  pins the published frontend interface (#200's) with the same
  resolved `hardwarefloat` revision as the frontend. `STATUS.md` lists every
  producer deliverable that milestone 1 needs under `Waiting on` until
  it is published.
- **Order of work.** `core` depends on nothing upstream, so its parts of
  milestones 1–4 start at once. The `c` parts that use only the frontend
  (the header lock, the fixtures embedded with `include_c`, the `lean.h`
  elaboration test) wait only on the published part of `lean-c-frontend`
  milestone 16 (`include_c`, the header lock, and #213's support for the
  toolchain's Clang headers). #200's occurrence-keyed `systemFiles`
  gates the scalar proofs (the `FrozenUnits` slice witness, at both
  levels), except milestone 1's form, which takes the compiler's
  frozen-unit `SystemFiles.intake` as it is, not yet occurrence-aware
  (*The statement*, item 2), so occurrence-aware intake does not block
  moving milestone 1's proofs into `c`; its `elaboratePinned` serves the compiler's pinned-source
  replay, which only the `lvcc` level needs. The
  rest also wait on the C-level part of compiler milestone 14
  (`CImplements`, `CallInTotal` and `c_exec`, which
  kim-em/lean-verified-c-compiler#261 asks to be published before
  `toImage`). `toImage` is needed
  only for the `lvcc` level, which is `verified_extern`'s concern.
- **Consumers.** `asm_extern` (`core`) and `verified_extern` (both).
- Requests follow the companion plans' *Coordination* rules: an issue in
  the producing repository titled `[from lean-c-ffi-proofs] ...`
  (requests filed before the split say `[from lean-ffi-proofs]`), labelled
  `cross-repo`, with the exact interface and the milestone it blocks.
  Keep `STATUS.md` with the same headings.
- **Expected dependencies.** The companion plans' dependency table has
  this row for the work this repository consumes:

  | Consumer milestone | Needs |
  |---|---|
  | `lean-verified-c-compiler` 14, first exit | nothing from another repository |
  | `lean-verified-c-compiler` 14, the rest | `lean-c-frontend` 16 |
  | `lean-ffi-proofs` 1 (this repository's milestone 1, named before the split) | `lean-verified-c-compiler` 14's first exit; `lean-c-frontend` 16 (`include_c`, occurrence-keyed `systemFiles`, the frozen role-tagged occurrence list) |

## Milestones

Phases are those of the four-repository plan, shared with
`verified_extern`. Phase 0 needs nothing from this repository; it is
`verified_extern`'s milestone 0.

1. **Skeleton and scalars** (phase 1).
   - The `c` package, CI, `TRUST.md`, `STATUS.md`.
   - `c`: `LeanEnv` with no runtime contracts and a top-level contract
     that restricts which symbols are called and checks `Pre` (the gate
     `topGate`, in `c/LeanFFI/Statement.lean`; the top level is no longer `True`,
     *The statement*, milestone 1's form, item 3). The scalar placement
     admission (a `callIn` only when its operations leave a legal
     placement for each parameter, compiler milestone 14's condition,
     without which `callInUB` fires before the body) is not a gate
     check: it remains `CImplements`' own `CallAdmits` premise;
     `LeanCImplements`, in milestone 1's 3-argument form, for
     full-domain scalar signatures (`Pre` is `True` for types every ABI
     value of which represents a Lean value, such as `UInt64`; a
     two-constructor enum lowers to `uint8_t`, whose `2` represents
     nothing, so other scalars check their representation in the gate: the
     gate checks the symbol and `Pre`, trivially for full-domain types); `LeanFnSpec.of` for scalar
     signatures, with its coverage proofs; `LeanCImplements.link` (for
     the fixtures' unit lists until compiler #913, milestone 1's form,
     item 1) and
     `.transport`; the header-lock mechanism and the records of the
     scalar fixtures. The `lean.h` elaboration test and its record need
     only the frontend, so they may land with the skeleton; the smoke
     test proper (the layout lemmas against the header's AST, and the
     compiler's intake of it) stays in milestone 2.
   - Needs: `lean-verified-c-compiler` milestone 14's first exit, its
     C-level part (`CImplements`, `CallInTotal` and minimal `c_exec`),
     published before `toImage` and the image check, which this
     milestone does not need (they are `verified_extern`'s `lvcc`
     level), in their extended form, which that exit includes (#236): the
     invariant-relative `C.CImplementsFrom`, `StartupEstablishes`, and a
     trace-aware `CallInTotal` and process-end outcome (requested above,
     *The statement*); `STATUS.md` tracks each as a blocker until it is
     published; and its intake and proof support
     for 64-bit unsigned arithmetic (milestone 4's integer types); a
     successful slice intake of each frozen AST (`Slice.intake` with an
     empty rejection list, not just equality with a pruned unit, since
     today it returns one even with rejections), which is the C-level
     witness a published `FrozenUnits` names. That intake must be
     occurrence-aware, taking the frozen occurrence-keyed `systemFiles`
     (a header with both user and system occurrences cannot be
     classified by a filename predicate), which compiler milestone 14's
     first exit includes (#236). That intake is now in the compiler's
     specification (compiler #853, for #731: `SystemFiles.intake`), and
     milestone 1's form takes it, with the manifest `Embed.Included`
     freezes (lean-c-frontend #463; its item 2): the statement is aligned
     with the compiler's intake. That intake is not yet occurrence-aware:
     its classification is still a set of presumed file names, and
     `Slice.prune` tests a declaration's representative `loc.file`, so a
     header reached through both a user and a system path is treated as
     user (conservatively) rather than per occurrence. Occurrence-aware
     intake stays open, on the compiler's side (its
     `docs/design/IMAGE-CHECK.md`, section 5). `WellTyped` (an accepted frozen AST
     need not describe valid C) is required at both levels: the clang
     facet prints the AST without re-elaborating it, so `FrozenUnits`
     carries `WellTyped` evidence, or checked provenance from well-typed
     elaboration, before printing. Milestone 1's form has it as a
     conjunct of `LeanCImplements`, so every bound theorem carries it.
     The rest of the complete checked intake (the
     driver's checks on the frontend's recorded facts, some before
     pruning) is the `lvcc` level's, which the image check runs before
     replay; a unit can pass the slice and fail it, and is then not
     bindable at `lvcc`. The source trace is part of the first exit;
     the image-side trace outcome, which transfers it to the image,
     gates only `lvcc` allocation bindings, not any milestone here;
     `lean-c-frontend` milestone 16's `include_c`.
   - Exit: SipHash-1-3 and FNV-1a on a `UInt64` word, in C, with
     `LeanCImplementsAll` (in milestone 1's form, `LeanCImplements` or
     `LeanCImplementsFrom` itself) proved for `LeanFnSpec.of` of their
     prototypes, with `link` and `transport` keeping the area
     quantifier, published so that `verified_extern` can bind them, and
     standard axioms only; with them, `StartupOK` and `StartupEstablishes`
     proofs for the fixture units (no static state, so a lemma for units
     without statics discharges both), which `verified_extern`'s binder
     lifts to the linked unit list in its integration exit. Until
     compiler #799 is fixed, both fixtures (each declares a local, and
     SipHash-1-3 calls a function of its own unit) are proved as
     `LeanCImplementsFrom (ConsBelowFn (linkOf units))`, with
     `StartupEstablishes` of `EnvClosed ∧ ConsBelowFn`
     (`startupEstablishes_consBelowFn`; milestone 1's form, item 4). They are published from
     `c` once `c` pins the compiler's frontend (its item 5; compiler
     #728 is closed).
2. **The heap model and borrowed reads** (phase 2).
   - `c`: layouts proved from `lean.h`; `DecodesC`; the memory-aware
     top-level contract, with the borrowed-entry part of `RCSound` it
     requires (every object reachable from a borrowed argument has a
     sound count), which this milestone delivers ahead of milestone 3's
     full `RCSound`; the read accessors of the `lean.h` library; the
     smoke test.
   - Needs: memory-aware contracts (Q-B), and the intake's casts, flexible
     arrays and bit-field reads, in `lean-verified-c-compiler`, and the
     semantics that makes those accesses defined on an announced runtime
     block: decision 51:a's typed blocks, including environment blocks
     with no declared type, under the profile without strict aliasing
     (a prerequisite of compiler milestone 14). A unit proved under that
     profile binds only if its native compiler matches it: at
     `verified_extern`'s `clang` level the pinned flags include
     `-fno-strict-aliasing`, a binding requirement there. The full
     `lean.h` includes `<stdatomic.h>`, so the smoke test's intake and
     any proof that feeds the whole header's AST to the compiler also need
     atomics: the frontend's (milestone 9) and the compiler's
     (milestone 9). `lean.h` also declares `_Atomic` struct members
     (`lean_thunk_object`, `lean_once_cell_t`) used by inline functions,
     which the compiler's intake refuses today (`memberOk`, `linkFree` in
     `VerifiedCCSpec/Frontend/Slice.lean`); milestone 9 does not
     specifically lift that, so atomic members are a separate
     `[from lean-c-ffi-proofs]` request and a dependency of this
     milestone's full-header intake. The profile pins the elementwise builtins off, so
     `lean.h`'s float min/max use `isnan` and `signbit` through
     `<math.h>`. The pinned fallback profile puts the frontend's virtual
     `math.h` wrapper first, which replaces glibc's builtin macros with C
     helper calls. Those helpers contain both `FENV_ROUND FE_DYNAMIC` and
     `FENV_ACCESS ON`, and the compiler rejects pragmas in function
     bodies; the wrapper's other helpers (`fpclassify`, `isinf`, the
     comparisons) carry the same pragmas. So the profile is a minimal
     wrapper variant: it defines only `isnan` and `signbit`, as helpers
     that have neither pragma and test the bits directly, and no other
     helper bodies, with glibc's `<math.h>` declarations for the rest,
     which `lean-c-frontend` provides (#299, the manifest member
     `"minimalMath":true`, which `c/csrc/lean.json` sets). Its
     dependencies are those two helper bodies and the compiler's floats
     slice for the operations they use. The complete frozen header is
     taken in by the compiler's intake under that profile. Intake prunes
     unused system-header definitions, so a bare include checks little:
     milestone 2's intake test feeds a unit that references the inline
     functions its proofs use (a listed subset), one helper that
     accesses an atomic member (`lean_thunk_get`'s read of `m_value`),
     so the atomic-member gate is exercised, and calls `lean.h`'s
     float min and max explicitly. Clang's `<stdatomic.h>` expands to the
     `__c11_atomic_*` builtins, which the frontend already elaborates
     into its generic atomic nodes (`lean-c-frontend`'s `docs/AST.md`);
     the pinned-header fixture checks that, and the compiler's atomic
     intake and member gates stay dependencies. `lean_is_scalar` and
     `lean_unbox` cast `lean_object *` to `size_t`; `lean_sarray_size`
     and `lean_string_size` cast `lean_object *` to other struct-pointer
     types, which compiler PR #221 (a pending slice) adds, a dependency
     of the borrowed-read intake test (a `const char *` result such as
     `lean_string_cstr`'s is admitted by the merged compiler PR #222,
     which the compiler pin must include); and milestone 3's
     `lean_box` casts a tagged integer back to a pointer, which
     `Slice.checkConv` refuses today; their verified intake and lowering
     is a compiler dependency of milestones 2 and 3 (a
     `[from lean-c-ffi-proofs]` request), not covered by the generic casts
     prerequisite. Its prerequisites are the atomics and
     atomic members above, the compiler's `noreturn` intake (milestone
     14), the minimal wrapper (provided, above) and the floats slice. A test retaining
     every inline body `lean.h` defines needed more intake support at
     compiler 00d3b2ff (`lean_float_array_cptr` returns `double *`, and
     string-literal bodies such as `lean_version_get_special_desc`). At
     compiler 5a92895f (the bridge's pin) the intake has the floats
     slice with `double *` results (compiler #927) and accepts supported
     string literals (`checkStrings`); whether `lean.h`'s actual bodies
     pass, and the full-header test, are not rechecked yet. The builtins branch is pinned instead only once
     `lean-c-frontend`'s optional builtins and the compiler's support for
     them land.
   - Exit: asm_extern's FNV1a and Utf8Hash examples in C, proved; the
     footprint lemmas proved; fixtures pass for every type and value
     domain delivered so far.
   - Binding: a borrowed `ByteArray` or `String` can live where the
     environment cannot yet announce it as a live C block, so it fails
     `DecodesC`. Two cases, tracked separately:
     - a compacted region mapped read-only (an `.olean`, as asm_extern's
       FNV1a example exercises): the compiler cannot announce read-only
       storage (`docs/C-SEMANTICS.md` restriction 8(a));
     - an image-resident object: Lean's `EmitC.emitGroundDecl` puts
       string and byte-array literals in `static const` objects of the
       caller's image, and restriction 8(d) forbids announcing an
       undeclared foreign object inside the image footprint, so read-only
       allocations alone do not cover them.
     The proofs above stand, but their coverage proofs, and so binding,
     wait on both in the compiler (two `[from lean-c-ffi-proofs]`
     requests). The image-resident case needs checked coverage of local
     backing objects too: `EmitC` emits a literal's backing object as a
     local `static const`, which the compiler's foreign image inventory
     (global and weak definitions) does not list, so the bridge covers
     local definitions, or the address ranges that hold them, and is
     tested with an emitted Lean literal. A zero-capacity `ByteArray`
     also needs the compiler's empty flexible-array-member decay
     follow-up (forming the member's pointer needs one whole element
     today) before `lean_sarray_cptr` is called unguarded; until then the
     examples check the size before forming the pointer, and an
     empty-array fixture exercises that guard. This milestone's exit is the proofs; its completion does
     not unblock binding, and `verified_extern` lists both compiler
     changes among its own dependencies.
3. **Allocation and object results** (phase 3).
   - Allocator and panic contracts; `RCSound` and `RCBalanced` with
     `produced` only; `deriving LeanRepr`; small `Nat` and `Option`
     results; `lean_inc` of borrowed children.
   - `BaseIO`, `EIO ε` and `IO` results (decision 9, 2026-12-21): a
     result mode of `LeanFnSpec` for externs returning in these monads,
     at the signatures #39 covers (a standard named `@[extern]` with a
     closed, non-dependent type and no declared parameter of IR type
     `void`, such as an explicit `ST.Internal.Void IO.RealWorld`, which
     `EmitC` also drops; a dependent result, `BaseIO (if b then UInt64
     else UInt8)`, is outside it, and boxed even when `b` holds),
     as lean-object-model #39 represents them on the pinned toolchain
     (no world argument): a `BaseIO α` result is `α`'s own C
     representation (the compiler erases `ST.Out`'s wrapper, so a
     `BaseIO UInt64` extern returns a `uint64_t`); an `EIO ε α` or
     `IO α` result is an `EST.Out` constructor object with one boxed
     field (tag 0 `ok` with the value, tag 1 `error` with the error),
     owned by the caller with its field transferred; `Spec` relates the
     decoded value or error to the Lean function's outcome. On
     lean-object-model #39 (the export boundary of these monads) and
     #61 (`LeanRepr IO.Error` for its 19 constructors, `userError` tag
     18 with its `String`; the read lemmas `ValueAt.estOut_*`,
     `EIOResult.ok_reads` and `EIOResult.error_reads`, to the field at
     `p + 8`). The caller owns the result: `LeanFnSpec.own` and
     `RCBalanced.produced` count that one reference to the `EST.Out`
     object (stated here); its field's reference to the value or error
     is a heap edge, which `edgesFrom` already counts, not a produced
     reference. Not at milestone 1: its scalar results stay
     pure.
   - lean-object-model states the `m_rc` premise, with its codegen
     check (its decision 32 b; the relaxed-atomic RC proposal is
     drafted, not to be opened).
   - Needs: the compiler's checked declaration-based contract libraries
     (milestone 14, separate from the memory-aware slice milestone 2
     needs), through which the allocator and panic contracts are
     instantiated; the compiler's atomics in the intake (milestone 9), for
     `lean_inc`'s multi-threaded branch; verified bit-field stores in the
     intake and lowering (compiler milestone 4's bit-field slice), since
     `lean_set_st_header` writes the `m_tag` and `m_other` bit-fields
     of every allocated object; the pointer-integer casts of
     `lean_box` (milestone 2, above); and a checked coverage proof for
     pointers stored inside objects. C stores keep pointer fragments,
     and integer bytes recover provenance through `Mem.Decode.ptrInts`
     when the pointee's block is already announced and exposed, so
     structures built by verified C usually need nothing more. Where
     those rules cannot supply provenance (a pointer read from inside a
     foreign-announced block whose pointee was never exposed, on entry
     or in a runtime response such as
     `lean_copy_expand_array_nonlinear`'s, milestone 4, or a closure's
     captured values, milestone 5), the compiler bridge for
     pointer-containing foreign storage (compiler #24) is the
     dependency.
   - Exit: a `@& ByteArray → ByteArray` map, a `@& String → Option Nat`
     and a structure-returning function with borrowed object arguments,
     in C, proved (borrowed, since unannotated object parameters are
     owned and consumed references are milestone 4's); non-vacuity of `LeanEnv`;
     contract fixtures pass.
4. **Owned arguments and destructive update** (phase 4).
   - `lean_dec_ref_cold`, free and copy contracts; `ref`, `uniq`,
     `exclusive_frame`; `consumed` in `RCBalanced`; `reuses`.
   - Exit: `xorInto (a : ByteArray) (k : @& ByteArray) : ByteArray`,
     proved with `reuses := [0]` for every representing `a`, including a
     multi-threaded-tagged one, which takes the copy path and the
     multi-threaded drop. These are sequential proofs: no other thread
     acts during the call, as the compiler's sequential target assumes.
     Calls with concurrent interference are milestone 5's. The copy
     path's `lean_copy_sarray_nonlinear` panics on a linear-marked array
     when `LEAN_ABORT_ON_NONLINEAR` is set in the environment, which the
     runtime reads with `getenv`. That it is unset is an explicit
     condition of the guarantee (*The trust story*), and under it the
     all-input exit holds. `rc_balance` closes every RC goal of the
     milestone's examples without manual arithmetic.
   - Needs: the allocation-complete trace on successful return (*The
     statement*) in the compiler's source theorem, since the `reuses`
     proof needs it (an allocate-and-free pair leaves the same final heap
     and `AllocView` as an allocation-free call). Only the image-side
     transport of that evidence is deferred, as above.
5. **Shared, persistent and big objects; closures** (phase 5).
   - Multi-threaded and persistent objects under the `m_rc` premise
     (*Concurrency*), with `lean-verified-c-compiler` milestone 10 replacing the
     no-interference premise for concurrent certificates (not the
     premise that the separately built runtime keeps the count ledger
     and the heap invariant, which stays trusted).
   - Needs: the compiler's milestone 10 concurrency fragment, whose design already
     includes relaxed and acquire-release operations and ordered foreign
     loads, stores and RMWs (`docs/design/CONCURRENCY.md` there), landed,
     with the concurrent per-call theorem below preserving that
     evidence; safe publication of the objects a call reads (lean-object-model's
     `SafelyPublished` premise, derived here): sound counts
     and valid bytes do not give the compiler's data-race-free premise
     (a `ByteArray` initialised by one thread and handed off through a
     relaxed store races with the extern's payload reads), so the
     interference premise requires a happens-before edge from each
     object's initialisation and from each ownership handoff to the
     call, and the concurrent boundary carries that synchronization
     evidence; and an
     interference argument, stated here, that the runtime and other
     threads preserve the heap invariant. A refinement theorem alone
     does not give that. The source exit needs these, and contracts that
     combine compiler milestone 10's thread-aware environment operations
     with the memory-aware entry and response checks, so that
     `lean_dec_ref_cold`'s acquire-release RMW and its effects on the
     shared heap are modelled at the source (`verified_extern`'s `clang`
     exit needs them); only their transport through the machine
     boundary, and the following needs, are its image exit's. The
     source exit also needs a concurrent per-invocation source statement,
     the concurrent counterpart of `CallInTotal` that tells the
     invocation's own outcome from another thread ending the process,
     supplied by `lean-verified-c-compiler` with its milestone 10 (a
     `[from lean-ffi-proofs]` request on #236), not by `toImage`. Also a concurrent per-call image guarantee:
     milestone 14's `CallInTotal` and `toImage` are sequential, so the
     binder needs their concurrent form from `lean-verified-c-compiler`
     (a `[from lean-c-ffi-proofs]` request). That form must carry the
     foreign runtime's RC operations, their memory orders and their
     interleavings through the boundary relation: `lean_dec_ref_cold`
     runs in the separately built runtime and decides the final drop with
     an acquire-release RMW, also on shared children, while the
     compiler's external memory operations describe only byte reads and
     writes. The source exit, and then this form, must also treat a
     process end initiated by another thread (a failed allocation there)
     as a separate outcome (only carrying that distinction to the image
     waits for the image exit), an
     environment action with no claim on the interrupted invocation,
     since that invocation's own trace holds no failed allocation and its
     `ends` cannot justify it. Totality needs more than heap-preserving
     interference: other threads could run forever while the invocation
     never does. So the concurrent guarantee is safety and correctness on
     return, and totality holds only under a fair-scheduling premise for
     the invocation's thread together with the runtime's progress,
     stated in the trust table. `RCBalanced` and `FrameOK`
     cannot carry over unchanged: another thread's drop can fall between
     a call's entry and return, and other threads can change objects
     outside the call's reach. So milestone 5 replaces them with per-call
     ownership accounting (each call's own consumed and produced
     references) and a frame condition that allows the other threads'
     steps, both permitted by the interference argument. The
     interference is stated relative to the call's protected objects:
     those reachable from a reference the call holds (its arguments and
     what it has produced). On those, other threads change only RC
     fields, by the modelled primitives, and never free them. Elsewhere
     they may also free objects (dropping the last reference to an
     unrelated object and its children), allocate and initialise their
     own objects, and write objects they hold exclusively, such as
     another invocation's fresh result. The trust row and *Concurrency*
     state this premise. The global count need not equal the physical
     owning edges at every step: a runtime operation can publish an edge
     before counting it (`lean_copy_expand_array` writes a child into
     its fresh result, then increments the child), and another call
     holding that child can enter in between. So the interference
     invariant carries a signed ledger of transfers in flight (an edge
     written before its increment counts negatively, an edge removed
     before its decrement positively, and an edge still physically in a
     parent under deletion whose child was already decremented, as
     `lean_del_core` does before freeing the parent, counts negatively).
     Objects being deleted have their own state, deletion in progress:
     an MT final drop writes `m_rc` from `-1` to `0` before the free, and
     the deletion worklist overwrites queued children's count and size
     bits, so these still-allocated objects are neither live nor
     persistent; the state keeps the right to free them and does not
     read their header as a count, and the equality is of the
     logical count with the edges, the held references and that ledger,
     at every step. Together these carry a proof about a call
     made from several threads to the image.
   - Exits: a source-level first exit (the closure and thunk contracts,
     the interference argument, the concurrent theorem form and its
     proofs, the concurrent `link` and `transport`), published before the
     concurrent per-call image guarantee, since `verified_extern`'s
     milestone 7 at the `clang` level needs only it (a `[from
     verified_extern]` request); then the image-level part, which
     `verified_extern`'s `lvcc` level (its milestone 8) needs, and which
     depends on the concurrent image-side trace (attributing allocator
     events to the invocation, and telling its own allocation failure
     from another thread's process end).
   - A concurrent theorem form, its own head next to `LeanCImplementsAll`
     (which wraps the sequential theorem), stating the interference-aware
     ownership and frame conditions over the same `FrozenUnits`, symbol
     and spec, so that `verified_extern` can register and accept it. A
     certificate for one extern does not make the linked C program race
     free (two calls of a sequential-only extern can race on its
     `static` while the certified one runs), so the milestone's image
     theorem has an explicit linked-image premise, as `verified_extern`
     states: every entry into the units that can overlap another call
     has a concurrent certificate, and sequential-only entries do not
     overlap any call. Non-overlap alone does not give the compiler's
     data-race-free premise: two calls of a sequential-only extern
     writing a private `static`, one after the other through a relaxed
     handoff, still race. So every conflict involving a sequential-only
     entry, with another sequential-only entry or with a
     concurrent-certified one, is ordered by a happens-before edge (or
     both run on one thread), unless the entries are proved not to share
     conflicting state, in
     addition to the per-invocation sequential premise. Ordering does
     not make a sequential certificate a statement about the concurrent
     C semantics either (mixed-width atomic access can go `wrong` even on
     one thread, compiler `docs/design/CONCURRENCY.md` 6.1), so the
     concurrent image theorem covers a sequential-only entry only through
     a checked lift of its sequential proof to the concurrent semantics
     (for a fragment the lift admits) or concurrent safety evidence for
     it; without either the image theorem does not cover that image, and
     the binder's image check rejects such a mixed-certificate image
     (a binder dependency of this milestone). The publication
     and ownership-handoff premise above applies to sequential-only
     entries in a concurrent image too: a Lean worker can initialise a
     `ByteArray`, hand it over through a relaxed store and stop before
     the extern starts, with no overlap, and the payload reads still
     race without the happens-before edge (`verified_extern` carries it
     into its trust story). Independently certified modules are combined by
     a concurrent `link` and `transport` that lift the interference and
     private-state guarantees to the combined units and the common
     environment, keeping the area quantifier (a `[from
     verified_extern]` request), a deliverable of this milestone.
   - Big `Nat`/`Int` through runtime contracts; closures, thunks and
     tasks through a heap interpretation. The checked prototype of
     `lean_initialize_runtime_module`, which EmitC declares without a
     prototype, is `lean-verified-c-compiler`'s (its own runtime entry
     table, milestone 14), not this repository's; this plan's `lean.h`
     contract library serves handwritten externs. `external` objects and promises
     stay out of scope.
   - Thunks and tasks are contracted only when already completed. A Lean
     caller can pass an unforced thunk (`Thunk.mk`), so by the binding
     rule (every valid runtime argument is covered) an extern with a
     `Thunk` or `Task` argument cannot be bound on these contracts. Such
     bindings wait for forcing and progress contracts, which these
     milestones do not give; proofs about completed thunks are still
     possible, but not bindable.
   - Exit: an extern on multi-threaded objects proved under the
     concurrency theorem; a `Nat` extern correct on big values; an extern
     that applies a closure argument.

Phase 6 (the function-level compiler theorem, AArch64) is outside this
plan until `lean-verified-c-compiler` states the theorem.

## Definition of done

- Milestones 1–5 are complete, with their exit criteria.
- `TRUST.md` lists every trusted definition with its evidence.
- `README.md` explains how to state and prove `LeanCImplements`, and how
  to run the fixtures.
