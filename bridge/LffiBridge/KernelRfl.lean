/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# `kernel_rfl`

`kernel_rfl` closes a goal `a = b` with `Eq.refl a` without checking, in
the elaborator, that `a` and `b` are definitionally equal: the kernel
checks it when it checks the declaration, so a goal that is not closed by
reduction is an error there, not a false theorem. It is for equations
whose sides reduce through definitions the elaborator does not unfold
(those by well-founded recursion, such as lvcc's `Slice.reachable`, are
irreducible to it) but the kernel does.
-/

open Lean Elab Tactic Meta in
/-- Close `a = b` by `Eq.refl a`, left to the kernel to check. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let t ← whnfR (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equality: {t}"
  g.assign (← mkEqRefl a)
  return []
