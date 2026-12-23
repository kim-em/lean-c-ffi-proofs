# lffi-bridge: milestone 1's statement layer and its proofs, against lvcc

This project states milestone 1's `LeanCImplements` and proves it for
scalar C functions from `VerifiedCCLogic` `Exec` proofs of their bodies,
through lvcc's call-in bridge (`TrackerTheorems/Logic/CallIn.lean`,
kim-em/lean-verified-c-compiler#729, drafted here and moved upstream in
#884). It builds against lvcc at `5a92895f` on Lean `v4.38.0-rc2`.
Everything is proved from the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). `Axioms.lean` prints them.

```
scripts/check-bridge.sh    # at the repository's root
```

runs the checks. It needs the C library headers the records hash
(glibc-devel 2.34-231.amzn2023.0.8 on Amazon Linux 2023, CI's image;
elsewhere the build reports the first header that differs). It binds the
root `usr` (those headers, which the lean.h units include; *The lean.h
unit*, below) to `$LEANFFI_C_USR_INCLUDE` (default `/usr/include`) in
`c/lean.local.json` unless `usr` is bound already, there or by a roots
file `cfrontend-roots.local.json` in `c/` or the bridge's root. It never
rewrites an existing binding: to point `usr` elsewhere, edit the file
that binds it (or remove that binding and rerun with
`LEANFFI_C_USR_INCLUDE`); binding it in two files with different paths
is an ambiguity the frontend rejects. It then builds the bridge, and fails unless every result
`Axioms.lean` prints depends on the standard axioms only. CI's `bridge`
job runs it, in the pinned header environment. Once `usr` is bound, the
direct commands are

```
lake build                 # about 3 s when the bridge itself is built already
lake lean Axioms.lean      # #print axioms for the results
```

## The theorems (lvcc's `TrackerTheorems/Logic/CallIn.lean`, and `LffiBridge/BridgeInv.lean`)

lvcc's bridge, in namespace `VerifiedCC.Logic.CallIn`:

```lean
theorem cImplements_of_exec {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (_hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true)
    (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n) (hB : BodyOK L E spec u d body n) :
    CImplements L E sym spec

theorem cImplements_of_exec_ret … (hB : BodyRetOK L E spec u d body n) : CImplements L E sym spec

theorem cImplementsFrom_of_exec {Pre Post : Mem → Prop} …
    (hB : BodyOKWith Pre Post L E spec u d body n) (hI : ∀ m, Post m → Pre m.recordRet) :
    CImplementsFrom L E (fun m => m.EnvClosed ∧ Pre m) sym spec
```

- `RetFacts L a n` means the result is not returned in memory
  (`a.resDest = none`), the function is not `_Noreturn`, and it returns
  an integer type of `n` bytes. For a concrete link it is
  `⟨rfl, notNoreturn, _, rfl, rfl⟩`.
- `BodyOK` takes any admitted entry (`lo`, `top`: the stack range the
  `callIn` event carries), with its memories, the contract check
  (`ContractOK`), the target, `spec.pre` of the entry (`entryOf`), the
  decoding `OfAbiList` and `BindParams`, and asks for an `Exec` of the
  body from the bound frame to `RetOK`: a return of `.int x` whose freed
  memory is `MInv`, has a sharing closure, and meets `PostOf spec` at
  `abiInt n x` in every memory the closure can leave.
- `BodyRetOK` is `BodyOK` for bodies that return in the memory just after
  binding, with `k.scopes = bs`. This is the form a `c_exec` run ending
  in `exec_ret` gives for a body with no locals and no stores.
- `BodyOKWith Pre Post` is `BodyOK` from entries whose outcomes meet
  `Pre`, to returns that meet `Post`.

`BridgeInv.lean` is the adapter the fixtures use:
`LffiBridge.cImplementsFrom_of_exec` takes `BodyOKIn Inv`, whose return
condition `RetIn Inv` is a return whose freed memory is closed (so its
only sharing closure is itself, `retOK_of_envClosed`) and satisfies
`Inv`, and gives lvcc's `cImplementsFrom_of_exec` with `Pre = Post =
Inv`. It also asks `∀ m, Inv m → Inv m.recordRet` (the return's mask
recorded keeps `Inv`): `fun _ h => h` for the fixtures' invariants,
which read no return mask.

## Examples

- `Examples/HSeven.lean` reproves `h_seven` (SemTestsCallSpec) as
  `h_seven'` in four lines.
- `Examples/Xor.lean` covers `uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`.
  - `xor_spec_at` proves it is correct in any x86-64 link where unit 0
    holds the only declaration, with this body at any source positions.
  - `lffi_xor_spec` applies it to a hand-built link. Two `#guard`s check
    that the hand-built AST matches the in-Lean frontend parse.
- `Examples/XorIncluded.lean` takes the same function from
  `c/src/lffi_xor.c`, which includes `<stdint.h>`. The path is
  `include_c` (manifest `c/lffi.json`, record from
  `lean-cfront-embed update`), then `Slice.intake` (a `#guard` checks it
  rejects nothing), then `VerifiedCC.Main.srcOf Target.x86_64_linux`.
  `lffi_xor_included_spec` is `xor_spec_at … dXc rfl rfl rfl rfl rfl`.

## The statement layer (`c/LeanFFI/Statement.lean`)

Milestone 1's `LeanCImplements` (PLAN.md, *The statement*; decision 18),
in namespace `LeanFFI`, is in the `c` package's library `LeanFFI` (`LeanFFI.Statement`,
with `LeanFFI.Transport`, `LeanFFI.Coverage`, and the lemmas
`LeanFFI.Logic.Gate` and `LeanFFI.Logic.TopLevelEntry`), which
requires lvcc 5a92895f and its frontend (d4fe3bf7); this project requires
`c` by its path in the repository (`../c`) and proves `c`'s statement
for units frozen in `bridge/` (the `<stdint.h>` copies, and the lean.h
fixtures as written), not for `c`'s own frozen units, which are pending
(decision 19). It needs core's scalar `LeanRepr` and `AbiVal` (`lean_object_model`,
namespace `LeanObjectModel`); the statement defines
`LeanObjectModel.AbiVal.toC`.

```lean
inductive LeanTy | uint8 | uint16 | uint32 | uint64 | usize | bool | float
structure LeanSig where
  args : List LeanTy
  res : LeanTy
@[reducible] def LeanSig.Fn (sig : LeanSig) : Type       -- curried: ⟨[.uint64], .uint64⟩.Fn = UInt64 → UInt64

structure LeanFnSpec where
  own : List Own × Own
  Pre : List AbiVal → LeanHeap → Prop
  Spec : List AbiVal → LeanHeap → Option AbiVal → LeanHeap → Prop
  ends : List VerifiedCC.C.Event → Prop

def LeanFnSpec.of (sig : LeanSig) (f : sig.Fn) : LeanFnSpec
def LeanFnSpec.toCSpec (s : LeanFnSpec) : VerifiedCC.C.CallSpec
def LeanEnv (L : VerifiedCC.C.Linked) (area : Nat → Prop) (admitted : List (String × LeanFnSpec)) :
    VerifiedCC.C.EnvSpec
def LeanCImplements (units : List LeanCFrontend.Embed.Included) (sym : String) (spec : LeanFnSpec) : Prop :=
  (∀ u ∈ units, (intake u).2 = #[]) ∧ Defined (linkOf units) sym ∧
    (∀ u ∈ units, Check.WellTyped Target.x86_64_linux u.elaborated.program) ∧
    ∀ area, AreaAdmissible units area →
      VerifiedCC.C.CImplements (linkOf units) (LeanEnv (linkOf units) area [(sym, spec)]) ⟨none, sym⟩ spec.toCSpec
```

### Argument indices, for `verified_extern`'s decoder

A binding is `LeanCImplements [u] "sym" (LeanFnSpec.of sig f)`.

| Constant | Arity | Index (`getAppArgs`, from 0) |
|---|---|---|
| `LeanFFI.LeanCImplements` | 3, all explicit, no implicits | 0 `units`, 1 `sym` (a string literal), 2 `spec` |
| `LeanFFI.LeanFnSpec.of` | 2, both explicit | 0 `sig`, 1 `f` |

So `f` is `(e.getAppArgs[2]!).getAppArgs[1]!`, the second explicit
argument of `of`, as in PLAN.md's `LeanFnSpec.of sig f`.
`Examples/XorStatement.lean` checks this shape with `run_meta` against the
proved theorem.

### What the pieces say

- `LeanTy.canon t : LeanRepr t.type` is core's built-in scalar instance.
  It is a definition, not an instance, and `of` takes no instance
  argument, so a custom `LeanRepr` cannot enter a spec built by `of`.
- `of sig f`: `own` is all `.scalar`. `Pre vs H` says the `vs` represent
  some Lean values `xs` (`LeanTy.ReprArgs`), each in its instance's domain.
  `Spec vs H r H'` says that, for every such `xs`, `r = some v` with `v`
  representing `LeanTy.Fn.apply f xs`. `ends` is `False`.
- `toCSpec s`: `pre e` holds when `e.args = vs.map AbiVal.toC` with
  `s.Pre vs .empty`. `post e r` holds when, for every such `vs`,
  `r = r'.map AbiVal.toC` with `s.Spec vs .empty r' .empty`. `ends` is
  `s.ends`, and `trap` is `False`. `AbiVal.toC` sends core's `u8`…`u64`
  to `.mk 8`…`.mk 64`, `f32`/`f64` to `.sse 32`/`.sse 64`, and `obj w` to
  `.mk 64`.
- `LeanEnv L area admitted`: every external function gets the
  `noCallback` fallback, which forbids `callIn` responses. `imageArea`
  is `area`, and `topLevel` is the gate `topGate L admitted`: a call in
  is allowed only at an address with exactly one call-in target
  (`CallTargetIn`, lvcc's `CallInTarget` as a contract sees it), that
  target the external symbol of an admitted name, with arguments that
  meet the `Pre` of every admitted entry for that name.
- The typing conjunct is the frontend's `Check.WellTyped` of each frozen
  program, before intake, on `x86_64-linux` (PLAN.md's `FrozenUnits.typed`).
- `intake u` is lvcc's `SystemFiles.intake u.manifest u.record
  u.elaborated.program`: `Slice.intake` with lvcc's classification of
  the unit's system headers from its frozen manifest and record. `linkOf units` is
  `Main.srcOf Target.x86_64_linux` of the post-intake programs under
  `Profile.base`.
- `of_pre` and `of_post` unfold `(of sig f).toCSpec`. `of_post` is the
  form a body proof meets: for each decoding of the arguments, give the
  representation of `f xs` that the result is.
- `of_covers` is coverage. For a signature of full domain, every entry
  whose arguments represent Lean values meets `pre`. `LeanSig.fullDom`
  proves that every milestone-1 signature has full domain.
  `abiShape_repr` is the bit-level form: every `uintN_t` and every
  `double` bit pattern, every NaN included, represents a value. That
  excludes `Bool` (a `uint8_t` 2 represents nothing) and `USize`, because
  Lean's logic leaves `System.Platform.numBits` open.

### Deviations from PLAN.md

These are interim, each tied to an lvcc issue. The module docstring has
the details.

1. **The 3-argument shape.** `cfg`, `Inv`, `reuses` and `others` are
   fixed at milestone 1's only values. `area` is quantified inside the
   definition, which folds in `LeanCImplementsAll`. The intake is a
   conjunct, which folds in `FrozenUnits.intake`, and so is `WellTyped`
   of each frozen program, which folds in `FrozenUnits.typed`. Each
   fixture unit proves it once, next to its constant (`unit_wellTyped`,
   one `decide +kernel` of the frontend's checker).
2. ~~**Intake.**~~ Met: the intake is lvcc's `SystemFiles.intake`
   (lvcc #853, for #731) with the unit's frozen manifest
   (`Embed.Included.manifest`, lean-c-frontend #463), not a filename set
   read from the record.
3. ~~**`topLevel` is `True`.**~~ Met: `topLevel` is the gate
   `topGate`. lvcc #237 (at the pin) gives `topLevel` the shared view,
   and since lvcc #1122 (for #1072, at the pin) its function blocks
   carry their defining unit and name, so the gate reads the callee
   from the view and the link. It requires exactly one call-in target
   at the address (a zero-sized function block may share an address),
   that target admitted, and the `Pre` of every admitted entry for it.
   `transport` uses `CImplementsFrom.topLevel_entry` (requested as lvcc
   #1181, proved in `c`, `c/LeanFFI/Logic/TopLevelEntry.lean`).
4. **`AreaAdmissible` is `True`.** No milestone-1 C-level proof uses
   the area.
5. **`toCSpec` reads `Pre`/`Spec` at `LeanHeap.empty`**, since
   `DecodesC` is milestone 2's.
6. **`ends` takes the invocation's trace** (`List C.Event → Prop`, as
   `C.CallSpec.ends` does), not a trace and a `ProcessEnd`.

One addition goes beyond decision 18: the conjunct `Defined (linkOf
units) sym`. Without it, a symbol the units do not define would satisfy
the statement vacuously, because lvcc's `SymAddr` premise would fail.

### The examples

- `Examples/XorStatement.lean`, `lffi_xor_leanCImplements`:
  `LeanCImplements [XorIncluded.unit] "lffi_xor" (LeanFnSpec.of ⟨[.uint64], .uint64⟩ (fun x : UInt64 => x ^^^ 0x5555555555555555))`.
  Intake and `Defined` hold by `rfl`. The rest is
  `Xor.xor_impl_at` (`xor_spec_at` generalised over the spec) with
  `of_xor_post`.
- `Examples/XorNonVacuity.lean`, `not_leanCImplements_id`: the same unit
  does not implement `fun x : UInt64 => x`. A concrete call in at 64,
  with the argument 0, in `fnMem "lffi_xor"`, meets every premise of
  `CImplements`. Its run, the call-in step then `exec_star` of
  `Xor.xor_body` then the return step, returns `0x5555…`, which `post`
  rules out.

## Recipe for another trivial scalar function

1. **Make the unit.** Add `c/src/foo.c` and run
   `lean-cfront-embed update --sysroot $(lean --print-prefix) c/lffi.json foo.c`.
   Then write `def unit := include_c "foo.c" using "../../c/lffi.json"`
   and build `srcOf Target.x86_64_linux [(opts, (intake _ unit…program).1)]`.
2. **State the spec.** Write a `CallSpec` whose `post e r _ _` relates
   `e.args` (ABI values, `.mk (8*size) bits`) to `r = some (.mk …)`, and
   set `ends`/`trap` to `False`.
3. **Apply the bridge.**
   `refine cImplements_of_exec_ret (u := 0) (body := …) (n := size) hdefs rfl rfl ⟨rfl, hnr, _, rfl, rfl⟩ ?_`
   (`hdefs`, then `DefCovered` and `hasVolParam`, both by `rfl` for a
   concrete declaration).
   `hdefs` and `funDecls` hold by `rfl`, even for the included unit.
   The lemma that something is not `_Noreturn` follows from `funDecls` (see `xor_spec_at`).
4. **Intro and decode the arguments.**
   `intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs _ _ _ _ _ _ _ _ _ hpre _ hd hb`, then
   `change OfAbiList _ _ _ m₁ [types] args m₂ vs at hd`. Case on `hd`
   once per parameter, keep the integer case, and `cases` the size
   equation.
5. **Bind the parameters.** Run
   `change BindParams _ _ m₁ [params] _ a' m₃ bs at hb; cases hb`.
   Close `consFlt` by type. For `cons`, `cases` the size and access
   equations, then use `cellAt_alloc` with `initialise_cell_inv` and
   `subst` to get `m₃ = storeMem (alloc …) b n v`.
6. **Compute the values.** `cellVal_storeMem'` gives the cell value.
   `readVal_eq` gives the read of the parameter, and
   `simp only [pureVal, …]; rw [h]; rfl` gives the returned expression.
7. **Run the body.** Rewrite the body to its statement and run `c_exec`.
   Close the goal with `.done ⟨_, _, rfl, rfl, fun _ _ => ⟨…, rfl, ?_⟩⟩` (`PostOf` takes a snapshot and its `SnapOK`; see `Xor.xor_impl_at`)
   and `valOf_eq`. Prove the bit-level identity as a separate lemma over
   `BitVec 64`, because the decoded width is
   `8 * (T.intLayout k).size`, which only reduces by defeq.

`xor_spec_at` is the template. A consumer such as `verified_extern`
generating one of these per binding can reuse steps 3 to 7 unchanged for
each parameter list. Only the value lemma (step 6) and the bit identity
depend on the body.

## Compound assignment and `do` (`LffiBridge/Logic/`)

`Compound.lean` proves `exec_compound`: a compound assignment
`x op= e` to an integer variable, with `e` pure, evaluates to the
converted result and stores it (`Red.compound` is a primitive
read-modify-write, so it is proved directly, not desugared). `Rules.lean`
gives the statement rules, each with an `_auto` form that `lffi_exec`
applies:

- `exec_compoundStmt`, `exec_nullForCompound`: `x op= e;` as a statement
  and as a `for` step;
- `exec_do` (enter the body), `exec_nullDo` (the test at the end of a
  pass, split on its value), `exec_nullDo_zero` (`do { … } while (0)`
  runs once), and `exec_loopDo inv μ` (a `do` loop cut at its `do`, as
  `exec_loopStmt` cuts a `while`).

`Tactic.lean` defines `lffi_exec`: `c_exec` with these rules, and
`lffi_exec using loop "do" (inv := I) (variant := μ)`.
`Examples/DoWhileTest.lean` tests it on `do ; while (0);`.

## Bodies with locals: the room obstruction (`BridgeInv.lean`, `Logic/Locals.lean`)

At lvcc `5a92895f`, `CImplements` is not provable for any body that
declares a local: it quantifies over every `MInv`, `EnvClosed` memory
(`CImplements` is `CImplementsFrom … Mem.EnvClosed`,
VerifiedCCSpec/C/CallSpec.lean:496, 537). `MInv` (MInv.lean:31) does not
bound the placement constraints, and `Consistent` (Mem.lean:455) checks
them for every recorded pair. A constraint naming a block not yet
allocated (block `next + 1` at the address of a live block) leaves room
for the parameter's block (a failed `BindParams` would be excused) but
none for the local's: `AllocLocals` (Step.lean:600) then fails, which is
`Step.blockUB` (Step.lean:1500), undefined, and `CallInTotal.safe`
(CallSpec.lean:377ff) does not excuse it. `Examples/NoRoom.lean` builds
such a memory and proves all of this (`badMem_summary`).

The fix used here is an invariant: `ConsBelow m`, every constraint is
about blocks below `m.next` (lvcc's `sample-theorems-fib` branch uses the
same `ConsBelow`/`PtrBelow`). With it, `room_alloc` gives room for any
block that fits, and `ConsBelow` is kept by allocation, stores and frees.
`cImplementsFrom_of_exec` is the bridge for
`CImplementsFrom L E (fun m => m.EnvClosed ∧ Inv m)`, from `BodyOKIn`
(`BodyOK` with `Inv` at entry, reaching `RetIn`, which allows the
activation the locals were bound into). `c/LeanFFI/Statement.lean` has the
matching `LeanCImplementsFrom Inv units sym spec`.

## FNV-1a (`Examples/Fnv1a*.lean`)

```lean
theorem lffi_fnv1a_word_leanCImplementsFrom :
    LeanCImplementsFrom LffiBridge.Logic.ConsBelow [Fnv1a.unit] "lffi_fnv1a_word"
      (LeanFnSpec.of ⟨[.uint64], .uint64⟩ fnv1aWord)
```

- `Fnv1a.lean` copies `LeanFFIC.Fixtures.Fnv1a` (`fnv1aWord`) and takes the
  unit from `c/src/fnv1a_stdint.c` with `include_c`. That file is the
  fixture `c/csrc/src/fnv1a.c` (copied unchanged as `c/src/fnv1a.c`),
  with `<stdint.h>` for `<lean/lean.h>`; the function is the same text.
  `#guard`s check the hand-written AST against the frontend's.
- `Fnv1aBody.lean`, `fnv_body`: from any entry, the body returns
  `fnv1aWord w`. The `for` loop is cut with the invariant
  `∃ j ≤ 8, m = storeMem (storeMem M₀ h 8 (hashAt w j)) i 4 j` and the
  variant `8 - i`.
- `Fnv1aStatement.lean`: the statement. Intake is checked by
  `decide +kernel`.

**The lean.h unit** (`Examples/Fnv1aLeanH.lean`). `c/lean.json` (with a
machine-local `c/lean.local.json` giving the `usr` root, for example
`{"format":"cfrontend/roots","version":1,"roots":{"usr":"/usr/include"}}`,
which `scripts/check-bridge.sh` writes unless `usr` is bound; `*.local.json`
is ignored) and `c/lean.records/fnv1a.c.json` freeze the fixture
unchanged, with `<lean/lean.h>`. It has 1504 functions (628 of them the
headers' `static inline` bodies), 876 after intake, 59 system files
(1531, 650 and 882 under the earlier header profile, without
`minimalMath`, where the 124 s measurement below was taken; the later
timings are of the current unit).
Lvcc's `Slice.intake` looped over the unit with `Array.filter` and
`Array.foldl`, which the kernel reduces in quadratic time (it reads
element `i` of an array by walking `i` list cells): its intake check,
`(intake unit).2 = #[]` by `decide +kernel`, took 124 s at 21.5 GB.
The bridge then reduced a copy with list loops (`intakeL`, about 2 s).
Lvcc #942 wrote `Slice.intake`'s loops over `Array.toList`, so the
bridge reduces lvcc's own intake: at lvcc 4f01568c, with the interim
filename classification, the check took 1.8 s at 1.7 GB (1.75 s
through the copy), the 876-function count 0.7 s (0.65 s), and the
lookup of the post-intake function 1.0 s (0.84 s). With lvcc's
`SystemFiles.intake`, whose classification the kernel now reduces too,
they take 4.0 s at 2.0 GB, 2.9 s and 2.9 s. The unit's definition is
`noncomputable` (otherwise compiling it takes 42 s instead of 16 s).

**The statement for this unit** (`Examples/Fnv1aLeanHStatement.lean`):
`lffi_fnv1a_word_leanH_leanCImplementsFrom`, `LeanCImplementsFrom
ConsBelow` for the lean.h unit, and its `ConsBelowFn` form (`…_fn`), as
for the stdint copy, by the same body proof. `Examples/Fnv1a.lean`'s AST takes its source positions
from a function (`psStdint` for the stdint copy; `psLeanH`, the same
positions three lines up, for this unit: offsets are per file,
lean-c-frontend #448), and
`fnv_body` holds for any. The facts about the post-intake unit (its
function's body, type and symbol, `funDecls`, `funDefs`) are checked by
the kernel (`kernel_rfl`, `KernelRfl.lean`: the
elaborator does not unfold lvcc's well-founded `Slice.reachable`; the
kernel does, about 3 s each with `SystemFiles.intake`, 1 s with the earlier
filename classification). The statement module took 4.4 s to build with
the earlier classification; its
`WellTyped` conjunct, in `Examples/Fnv1aLeanHTyped.lean`, about 20 s, nearly
all of it the headers' 628 `static inline` bodies, which
lean-c-frontend #409 (lean.h's parts proved once, a unit as lean.h
extended) and #410 (the per-body cost) are to make cheap.

**SipHash-1-3 against lean.h** (`Examples/SipHashLeanH.lean`,
`SipHashLeanHTyped.lean`, `SipHashLeanHStatement.lean`): the same for
`c/src/siphash13.c`, with `lffi_siphash13_leanH_leanCImplementsFrom`
(`ConsBelowFn`, as for the stdint copy, since the body calls the
internal `lffi_rotl`). `Examples/SipHash.lean`'s AST takes its positions
from a function too; `psLeanH` is the same positions three lines up,
with the same offsets: since lean-c-frontend #448 (in the pin d4fe3bf7)
offsets count each presumed file's text separately, so lean.h's bytes
no longer shift them. (Before, they counted the preprocessed unit's
bytes, and `psLeanH` added 204691 for `lffi_rotl` and 204684 for
`lffi_siphash13`, 7 bytes apart across the `LFFI_SIPROUND` definition.)
The kernel checks the bodies of both functions, `funDecls`, `funDefs`,
`lffi_rotl`'s `funDefIn` and `resolve`, and the declarations' types,
symbols, linkage and `_Noreturn`. The statement module took 12 s to build with the earlier classification; its
`WellTyped` conjunct about 20 s.

Both lean.h statements are about one unit each. For each unit,
`Examples/LeanHStartup.lean` proves `LeanStartup` of `ConsBelowFn`
(startup supplies the statement's invariant: `StartupOK`, and
`EnvClosed ∧ ConsBelowFn` in every startup memory), by kernel evaluation
of `noStaticsCheck` and `fnBlocksCheck` on the post-intake link, in about
160 s for the two, and exhibits a startup memory meeting it
(`fnv_leanH_start`, `sip_leanH_start`). The link's symbols are only the
definitions and the declarations they use, the same as the `<stdint.h>`
units', so the memories are `StartupFixtures`' (`mF_init_of`,
`mS_init_of`, for any link with those symbols). That the link meets
`openInit`'s `Linked.WF`, and that a call from such a memory meets the
admission premises, is not shown. The combined link (`Link`) and the
shared image (`FixturesImage`) are proved for the `<stdint.h>` units
only.
`scripts/check-bridge.sh` checks that `c/src/fnv1a.c` and `siphash13.c`
are `c/csrc/src`'s files byte for byte, and that `c/lean.json` is
`c/csrc/lean.json` byte for byte (`minimalMath` included), so their records
hash the same headers as `c`'s; they are still frozen separately.

## Internal calls: the function-block obstruction (`Logic/FnBlocks.lean`, `Examples/NoFnBlock.lean`)

A body that calls a function of the units needs more than `ConsBelow`.
A call `f(…)` evaluates the designator to the block `f`'s name resolves
to (`refBlock`, `Linked.resolve`), and `CallStep.internal` needs a live
function block of `f` there. No premise of `CImplementsFrom` (`MInv`,
`EnvClosed`, the invariant, `SymAddr`, `CallAdmits`) says where the
units' other functions are. `Examples/NoFnBlock.lean` builds an entry
memory for `lffi_siphash13` that meets all of them, with `ConsBelow`,
but has no block where `lffi_rotl` resolves (`noFnMem_summary`), and
proves that the first call `v1 = lffi_rotl(v1, 13)`, in every memory
that agrees with it, steps only to `.wrong` (`first_call_wrong`, from
`assignCall_wrong`). Its module doc gives the run from the entry to that
call. So plain `CImplements`, and `CImplementsFrom` under `ConsBelow`, is
false for any function that makes an internal call (a second instance
of lvcc #799).

The interim invariant (decision 18) is `ConsBelowFn L m := ConsBelow m ∧
FnBlocks L m`, where `FnBlocks L m` says that every symbol with a
definition in unit `u` has a live `.function (some u) name` block at the
block it resolves to. `FnBlocks.agree` keeps it across a body that only
adds, stores to and frees blocks of its own (`Agree`).
`lffi_fnv1a_word_leanCImplementsFrom_fn` restates FNV-1a under
`ConsBelowFn`. A general implication from the `ConsBelow` statement does
not hold: `KeepsInv` asks the stronger invariant to be re-established,
which needs the body's `Agree`.

## Internal-call rules (`Logic/Calls/`)

The rules for an expression with calls are lvcc's
(`TrackerTheorems/Logic/{Call,Call1,FnDecay,Nodes,Measure,Shape,Cond}.lean`,
namespace `VerifiedCC.Logic`; backported here from lvcc's
`sample-theorems-fib` branch until they reached lvcc main):
`exec_calls` (the cut rule for an expression with calls, which asks
`[E.PreTrue]`: no contract precondition, as `LeanEnv`'s, instance
`leanEnv_preTrue` in `Examples/SipHashStatement.lean`), `step_calls`,
`callStep_internal`, `exec_retInternal`, the function-designator forms
(`FnF`), `Call1`.
Added here:

- `Call2.lean`: `f(e₁, e₂)` with pure arguments, up to the call ready to
  be made (`Call2`, `ready2`).
- `AssignCall.lean`: `x = f(e₁, e₂)` for an integer variable `x`
  (`AsgCellL`, `AC`). `exec_assignCall` runs it, the call taken as a premise,
  then the store, direct or deferred.
- `AssignInternal.lean`: `assignCall_internal`, that premise for a
  function of the units, from a specification of its body;
  `assignCall_wrong`, the undefined call when the designator's block
  holds no function.

## SipHash-1-3 (`Examples/SipHash*.lean`)

```lean
theorem lffi_siphash13_leanCImplementsFrom :
    LeanCImplementsFrom (LffiBridge.Logic.ConsBelowFn (linkOf [SipHash.unit])) [SipHash.unit] "lffi_siphash13"
      (LeanFnSpec.of ⟨[.uint64, .uint64, .uint64], .uint64⟩ siphash13)
```

- `SipHash.lean` copies `LeanFFIC.Fixtures.SipHash` (`siphash13`) and
  takes the unit from `c/src/siphash13_stdint.c` (the fixture with
  `<stdint.h>` for `<lean/lean.h>`). `#guard`s check the hand-written
  ASTs of `lffi_rotl` and `lffi_siphash13`, the five rounds' positions
  included.
- `SipHashRotl.lean`, `rotl_spec`: `lffi_rotl`'s body, from parameters
  bound to `x` and `13 ≤ b ≤ 32`, returns `rotl x b` and leaves the
  caller's memory as it was (`RotlPost`). It is proved once and used at
  all 30 call sites.
- `SipHashStmts.lean`: each statement form once, over an abstract memory
  `SM` (the eight objects as cells holding words `V 0`…`V 7`):
  `st_cmpV`, `st_cmpFF`, `st_initXor`, `st_initB`, and `st_callS` (through
  `exec_assignCall`, `assignCall_internal` and `rotl_spec`).
- `SipHashRound.lean`, `st_round`: one `LFFI_SIPROUND` at any positions,
  used for all five.
- `SipHashBody.lean`, `sip_body`: parameters, locals, the sixteen
  statements, the return.
- `SipHashStatement.lean`: `sip_impl_at` (any x86-64 link where the two
  functions are as in the unit), then the statement, by `rfl` and
  `decide +kernel` for the intake.

## Coverage, startup, link and transport

- `c/LeanFFI/Coverage.lean`: the gate's check `LeanTy.argsCheck`, with
  `of_pre_iff` (`(of sig f).toCSpec.pre e ↔ argsCheck sig.args e.args`,
  so `pre` is decidable); `of_pre_of_shapes` (every C-typed argument
  tuple of a full-domain signature meets `pre`; `LeanTy.Full`: not
  `Bool`, and `USize` only when `System.Platform.numBits = 64`);
  `of_pre_bool_two` (a `Bool` argument 2 is refused); `of_post_exists`
  (on every admitted entry some result meets `post`).
- `Startup.lean`: `startupOK_of_noStatics` (`C.StartupOK` in every
  memory, for units with no object definitions) and
  `startupEstablishes_consBelowFn` (`C.StartupEstablishes L (EnvClosed ∧
  ConsBelowFn L)` for units that pass the evaluated `fnBlocksCheck`);
  `leanStartup_of_checks` packages both. `Examples/StartupFixtures.lean`
  applies it to FNV-1a, SipHash-1-3 and both linked, and exhibits a
  startup memory of each fixture unit (`fnv_start`, `sip_start`), so
  neither obligation is vacuous.
- `Link.lean`, `Examples/Link.lean`: lvcc's link-monotonicity theorem,
  `CImplementsFrom.link` (#951), starts from `BodyOK` in a link whose
  units make no call (`Linked.NoCalls`) and concludes under
  `EnvClosed ∧ NB`, so it does not lift the fixtures' `ConsBelow`-relative
  proofs, and the generic `link` is not stated.
  The fixtures' proofs are parametric in the link, so they hold in larger
  unit lists: `lffi_fnv1a_word_link` (FNV-1a at any position),
  `lffi_siphash13_link` (SipHash-1-3 first), and both linked
  (`sip_fnv_fnv`, `sip_fnv_sip`).
- `c/LeanFFI/Transport.lean`: `LeanImplementsAdmittedFrom Inv units admitted` and
  `transport`. It is not definitional, since `LeanEnv`'s gate reads
  `admitted` (deviation 3): it uses `CImplementsFrom.topLevel_entry`
  (`c/LeanFFI/Logic/TopLevelEntry.lean`, for lvcc #1181) with the singleton's gate
  at the binding's own entry (`c/LeanFFI/Logic/Gate.lean`, `topGate_of_symAddr`). `Examples/FixturesImage.lean` has
  `fixtures_image`: both fixtures admitted together under one invariant,
  together with their startup.

## What is not covered

- Results that are not integers: float, pointer, `void`, or aggregate
  results. `RetFacts` asks for `.int rk`, and the return step is proved
  only for `.int` values.
- `CImplements` itself for bodies with locals (see the room obstruction
  above): `LeanCImplementsFrom ConsBelow` is proved instead.
- `CImplements`, or `CImplementsFrom` under `ConsBelow`, for bodies
  that call a function of the units (see the function-block obstruction
  above): `ConsBelowFn` is proved instead. Internal calls are covered
  for `x = f(e₁, e₂)` with pure arguments and an integer variable `x`.
- Bodies that call external functions, or that run callbacks. The
  bridge assumes no events between `callIn` and `retOut`.
- Volatile parameters (`hasVolParam body = false`) and functions with
  several definitions of the symbol.
- The in-Lean parse (`Syntax.parseTextFull`) does not preprocess
  `#include`, so `Xor.lean` checks its hand-built AST against a source
  with the typedef inlined. The `include_c` route has no such limit.
