/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# The slice intake, for the kernel

`VerifiedCC.Frontend.Slice.intake` walks a unit's functions and objects
with `Array.filter` and `Array.foldl`. The kernel has no array
primitives: an `Array` is `Array.mk` of a `List`, and `Array.foldl`
reads element `i` with `List.get`, which walks `i` cells, so a fold over
`n` elements takes `n²/2` steps (and `Array.push` copies the list). A
unit that includes `<lean/lean.h>` has 1504 functions (628 of them the
headers' `static inline` helpers, the rest prototypes; 1531 under the
earlier header profile), and the earlier unit's intake check,
`(intake u).2 = #[]` by `decide +kernel`, took 124 s and 21.5 GB
at lvcc 00d3b2ff, nearly all of it in those folds (README, *The lean.h
unit*).

`intakeL` is the same function with the loops over a unit's top-level
lists (functions, objects, other names of a symbol, string literals,
pragmas and file-scope `asm` statements) written over `Array.toList`,
which is a projection: the kernel walks each list once.
`intake_eq_intakeL` proves the two equal, so a proof that reduces
`intakeL` in the kernel is a proof about lvcc's `intake`, and the checks
of each function and object (`checkFunction`, `compFunction`, ...) are
lvcc's own. Only the loops of `prune`, `checkAt`, `checkComps`,
`checkD72` and `fenvPragmas` are rewritten.

`LeanFFI.intake_eq_intakeL` (`Statement.lean`) states it for the
statement's `intake`. A
proof that reads the post-intake unit (its rejections, `Defined`,
`funDecls`, `funDefs`, a function by index) rewrites with it before
`decide +kernel`: for the lean.h unit, the post-intake function lookup
then takes about 1 s (`Examples/Fnv1aLeanH.lean`).
-/

namespace LffiBridge.KernelIntake

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend.Slice

/-- `Slice.prune`, with list loops. -/
def pruneL (sys : String → Bool) (p : Program) : Program :=
  let refsOf (f : FunctionDecl) : List String :=
    funRefs f ++ (p.sharedFunctions.toList.filter (·.symbol == f.symbol)).flatMap funRefs
  let grefsOf (g : GlobalVar) : List String :=
    globalRefs g ++ match g.labelOwner with
      | some o => ((p.functions.toList ++ p.sharedFunctions.toList).filter (·.name == o)).map (·.symbol)
      | none => []
  let roots := (p.functions.toList.filter (!funPrunable sys ·)).flatMap refsOf ++
    (p.globals.toList.filter (!globalPrunable sys ·)).flatMap grefsOf
  let cs := (p.functions.toList.filter (funPrunable sys)).map (fun f => (f.symbol, refsOf f)) ++
    (p.globals.toList.filter (globalPrunable sys)).map (fun g => (g.symbol, grefsOf g))
  let kept := reachable cs roots
  let fs := p.functions.toList.filter fun f => !funPrunable sys f || kept.contains f.symbol
  let gs := p.globals.toList.filter fun g => !globalPrunable sys g || kept.contains g.symbol
  let sfs := p.sharedFunctions.toList.filter fun f => fs.any (·.symbol == f.symbol)
  let sgs := p.sharedGlobals.toList.filter fun g => gs.any (·.symbol == g.symbol)
  let strs := if p.strings.isEmpty then [] else
    fs.flatMap funStrs ++ sfs.flatMap funStrs ++ gs.flatMap globalStrs
  { p with
    functions := ⟨fs⟩
    globals := ⟨gs⟩
    sharedFunctions := ⟨sfs⟩
    sharedGlobals := ⟨sgs⟩
    strings := ⟨p.strings.toList.filter fun d => strs.contains d.symbol⟩ }

/-- `Slice.fenvPragmas`, with a list loop. -/
def fenvPragmasL : Bool → Program → Result
  | false, _ => ok
  | true, p => p.pragmas.toList.foldl (fun acc d =>
      if isFenvAccess d.text then acc ++ reject "slice.fenv" d.loc
          "#pragma STDC FENV_ACCESS with floating types is outside the slice"
      else acc) ok

/-- `Slice.checkD72`, with list loops. -/
def checkD72L (p : Program) (used : String → Bool) : Result :=
  p.globals.toList.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then
      match g.init with
      | some i => (VerifiedCC.C.staticScalars i.typed).foldl (fun acc e => acc ++ d72Expr p.composites (confinedParam p) e) acc
      | none => acc
    else acc) ok ++
  p.functions.toList.foldl (fun acc f =>
    match f.body with
    | some b => acc ++ d72Stmt p.composites (confinedParam p) (Stmt.addrLocals b.body) b.body
    | none => acc) ok

/-- `Slice.checkComps`, with list loops. -/
def checkCompsL (p : Program) (used : String → Bool) (floats : Bool := false) : Result :=
  p.globals.toList.foldl (fun acc g =>
    if g.status != .declaration || used g.symbol then acc ++ compGlobal p.composites p.functions g else acc) ok ++
  p.functions.toList.foldl (fun acc f => acc ++ compFunction p.composites p.functions f floats) ok ++
  checkLinkReach p used

/-- `Slice.checkAt`, with list loops. -/
def checkAtL (floats : Bool) (p : Program) : Array Rejection :=
  let tgtMsg := s!"the program was elaborated for '{p.target}', not '{targetName}'"
  let tgt : Result := if p.target == targetName then fenvPragmasL floats p else
    { rejections := #[{ id := "slice.target", message := tgtMsg }] }
  let defs : Result :=
    p.globals.toList.foldl (fun acc g => if g.status == .declaration then acc else acc ++ checkGlobal g floats) ok ++
    p.functions.toList.foldl (fun acc f =>
      if f.body.isSome || f.definition != .none then acc ++ checkFunction f floats ++ checkCovered p f else acc) ok ++
    p.functions.toList.foldl (fun acc f => acc ++ checkStaticDecl (VerifiedCC.C.usedSyms p) f) ok
  let refs := defs.refs.toList
  let used (s : String) : Bool := refs.contains s
  let decls : Result :=
    p.globals.toList.foldl (fun acc g =>
      if g.status == .declaration && used g.symbol then acc ++ checkGlobal g floats else acc) ok ++
    p.functions.toList.foldl (fun acc f =>
      if f.body.isNone && f.definition == .none && used f.symbol then acc ++ checkFunction f floats else acc) ok
  let asms : Result := p.fileAsms.toList.foldl (fun acc a =>
    acc ++ reject "slice.asm" a.loc "a file-scope asm statement is outside the slice") ok ++
    (p.functions.toList ++ p.sharedFunctions.toList).foldl (fun acc f => acc ++ checkNoreturn p f) ok
  let strs : Array Rejection := checkStrings p
  tgt.rejections ++ asms.rejections ++ defs.rejections ++ decls.rejections ++
    (checkCompsL p used floats).rejections ++ (strs ++ (checkD72L p used).rejections) ++
    (checkIncomplete p).rejections

/-- `Slice.intake`, with list loops. -/
def intakeL (sys : String → Bool) (p : Program) : Program × Array Rejection :=
  let q := pruneL sys p
  (q, checkAtL true q)

theorem prune_eq_pruneL (sys : String → Bool) (p : Program) : prune sys p = pruneL sys p := by
  simp only [prune, pruneL]
  congr 1 <;> apply Array.ext' <;> simp only [Array.toList_filter, ← Array.any_toList]
  all_goals rfl

theorem fenvPragmas_eq (floats : Bool) (p : Program) : fenvPragmas floats p = fenvPragmasL floats p := by
  cases floats <;> simp [fenvPragmas, fenvPragmasL]

theorem checkAt_eq_checkAtL (floats : Bool) (p : Program) : checkAt floats p = checkAtL floats p := by
  simp only [checkAt, checkAtL, checkComps, checkCompsL, checkD72, checkD72L, fenvPragmas_eq,
    Array.foldl_toList, Array.contains_toList]
  rfl

/-- **The intake is `intakeL`.** -/
theorem intake_eq_intakeL (sys : String → Bool) (p : Program) : intake sys p = intakeL sys p := by
  simp only [intake, intakeL, check, prune_eq_pruneL, checkAt_eq_checkAtL]

end LffiBridge.KernelIntake

