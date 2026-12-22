/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LffiBridge.Startup
import LffiBridge.Examples.Fnv1aStatement
import LffiBridge.Examples.SipHashStatement

/-!
# Startup for the fixture units

`StartupOK` and `StartupEstablishes` for the units of FNV-1a and
SipHash-1-3, alone and linked together, for the interim invariant
`ConsBelowFn` their statements take (`LffiBridge/Startup.lean`,
`leanStartup_of_checks`; both checks by kernel evaluation).

Neither obligation is vacuous: `fnv_start` and `sip_start` exhibit a
startup memory of each unit (`C.InitMem`), whose static initialisers are
defined, so that it is a waiting state `openInit` starts from, and which
satisfies the invariant. SipHash's has two blocks: `lffi_rotl`, internal,
private and unplaced, and `lffi_siphash13`, external, shared at its load
address.
-/

namespace LffiBridge.Examples.StartupFixtures

open LeanFFI LeanObjectModel VerifiedCC.C LffiBridge.Logic LffiBridge.Startup

/-! ## The obligations -/

theorem fnv_leanStartup : LeanStartup (ConsBelowFn (linkOf [Fnv1a.unit])) [Fnv1a.unit] :=
  leanStartup_of_checks (by decide +kernel) (by decide +kernel)

theorem sip_leanStartup : LeanStartup (ConsBelowFn (linkOf [SipHash.unit])) [SipHash.unit] :=
  leanStartup_of_checks (by decide +kernel) (by decide +kernel)

/-- The two fixture units linked, in either order. -/
theorem both_leanStartup : LeanStartup (ConsBelowFn (linkOf [Fnv1a.unit, SipHash.unit])) [Fnv1a.unit, SipHash.unit] :=
  leanStartup_of_checks (by decide +kernel) (by decide +kernel)

theorem both'_leanStartup :
    LeanStartup (ConsBelowFn (linkOf [SipHash.unit, Fnv1a.unit])) [SipHash.unit, Fnv1a.unit] :=
  leanStartup_of_checks (by decide +kernel) (by decide +kernel)

/-! ## A startup memory of FNV-1a's unit -/

/-- `lffi_fnv1a_word`'s block, at a load address. -/
def bF : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x401000, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "lffi_fnv1a_word",
    owner := .unit, ty := .untyped }

/-- `mF` before its handoff view is recorded. -/
def mF₀ : Mem :=
  { blocks := fun b => if b = 0 then some bF else none, next := 1, clock := 1, vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

/-- The startup memory of FNV-1a: the view at the startup handoff is its own
shared view, which does not read the handoff views. -/
def mF : Mem := { mF₀ with handoffViews := [mF₀.sharedView] }

theorem mF_cases (b : BlockId) (blk : Block) (h : mF.blocks b = some blk) : b = 0 ∧ blk = bF := by
  by_cases hb : b = 0
  · subst hb; exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [mF, mF₀, hb] at h

theorem syms_F : (linkOf [Fnv1a.unit]).syms = [⟨none, "lffi_fnv1a_word"⟩] := by decide +kernel
theorem strs_F : (linkOf [Fnv1a.unit]).strs = [] := by decide +kernel

/-- `mF` is a startup memory of any link whose symbols are
`lffi_fnv1a_word` alone, defined in unit 0, with no string literals (so
of FNV-1a's lean.h unit too, `LeanHStartup.lean`). -/
theorem mF_init_of {L : Linked} {f : LeanCFrontend.Ast.FunctionDecl} {body : LeanCFrontend.Ast.FunctionBody}
    (hsy : L.syms = [⟨none, "lffi_fnv1a_word"⟩]) (hst : L.strs = [])
    (hd : L.funDefs ⟨none, "lffi_fnv1a_word"⟩ = [(0, f, body)]) : InitMem L mF := by
  refine ⟨by rw [hsy, hst]; decide, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨fun _ => 0x401000, ?_, ?_, by simp [mF, mF₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by obtain ⟨rfl, rfl⟩ := mF_cases b blk hb; rfl,
    fun b blk hb => by obtain ⟨rfl, rfl⟩ := mF_cases b blk hb; rfl⟩
  · rw [hsy] at h
    match b, h with
    | 0, h =>
      cases h
      exact ⟨bF, rfl, .fnUnit hd
        rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [hsy, hst] at h₁
    have : mF.next = 1 := rfl
    rw [this] at h₂; simp only [List.length_singleton, List.length_nil] at h₁; omega
  · have hb : b ≠ 0 := by intro hb; subst hb; exact absurd h (by decide)
    simp [mF, mF₀, hb]
  · obtain ⟨rfl, rfl⟩ := mF_cases b blk hb; cases ‹bF.isObject = true›
  · obtain ⟨rfl, rfl⟩ := mF_cases b blk hb
    exact ⟨fun _ => .sym (s := ⟨none, "lffi_fnv1a_word"⟩) (by rw [hsy]; rfl) rfl, fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := mF_cases b blk hb; rfl
  · obtain ⟨rfl, rfl⟩ := mF_cases b blk hb; rfl
  · intro b blk hb
    obtain ⟨rfl, rfl⟩ := mF_cases b blk hb
    exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    obtain ⟨rfl, rfl⟩ := mF_cases b blk hb
    obtain ⟨rfl, rfl⟩ := mF_cases b' blk' hb'
    exact absurd rfl hne

theorem mF_init : InitMem (linkOf [Fnv1a.unit]) mF :=
  mF_init_of (f := (intake Fnv1a.unit).1.functions[0]!) syms_F strs_F rfl

/-- **FNV-1a's unit has a defined startup, and it meets the invariant**:
a startup memory exists, its initialisers are defined (so `openInit`
starts from `.wait [] mF`), and it satisfies `EnvClosed ∧ ConsBelowFn`,
the invariant of `lffi_fnv1a_word_leanCImplementsFrom_fn`. -/
theorem fnv_start : ∃ m, InitMem (linkOf [Fnv1a.unit]) m ∧ StartupOK (linkOf [Fnv1a.unit]) m ∧
    m.EnvClosed ∧ ConsBelowFn (linkOf [Fnv1a.unit]) m :=
  ⟨mF, mF_init, fnv_leanStartup.1 mF, fnv_leanStartup.2 mF mF_init (fnv_leanStartup.1 mF)⟩

/-! ## A startup memory of SipHash-1-3's unit -/

/-- `lffi_rotl`'s block: internal, so private, unexposed and unplaced. -/
def bR : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, shared := false, kind := .function (some 0) "lffi_rotl",
    owner := .unit, ty := .untyped }

/-- `lffi_siphash13`'s block, at a load address. -/
def bS : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x401000, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "lffi_siphash13",
    owner := .unit, ty := .untyped }

/-- `mS` before its handoff view is recorded. -/
def mS₀ : Mem :=
  { blocks := fun b => if b = 0 then some bR else if b = 1 then some bS else none, next := 2, clock := 1,
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false, retMasks := [], handoffViews := [] }

/-- The startup memory of SipHash-1-3, its handoff view its own shared view. -/
def mS : Mem := { mS₀ with handoffViews := [mS₀.sharedView] }

theorem mS_cases (b : BlockId) (blk : Block) (h : mS.blocks b = some blk) :
    (b = 0 ∧ blk = bR) ∨ (b = 1 ∧ blk = bS) := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases h1 : b = 1
    · subst h1; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mS, mS₀, h0, h1] at h

theorem syms_S : (linkOf [SipHash.unit]).syms = [⟨some 0, "lffi_rotl"⟩, ⟨none, "lffi_siphash13"⟩] := by
  decide +kernel
theorem strs_S : (linkOf [SipHash.unit]).strs = [] := by decide +kernel

/-- The environment reaches only `lffi_siphash13`'s block: `lffi_rotl` is
internal, no block is the environment's, and no block is large enough to
hold a pointer. -/
theorem mS_reach {L : Linked} (hsy : L.syms = [⟨some 0, "lffi_rotl"⟩, ⟨none, "lffi_siphash13"⟩])
    {b : BlockId} (h : ExportReach L mS b) : b = 1 := by
  cases h with
  | sym hs hu =>
    rw [hsy] at hs
    match b, hs with
    | 0, hs => cases hs; cases hu
    | 1, _ => rfl
    | _ + 2, hs => cases hs
  | env hb ho => rcases mS_cases _ _ hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ho
  | word _ hb hi => rcases mS_cases _ _ hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [bR, bS] at hi

/-- `mS` is a startup memory of any link whose symbols are `lffi_rotl`
(internal to unit 0) and `lffi_siphash13`, both defined in unit 0, with
no string literals (so of SipHash's lean.h unit too). -/
theorem mS_init_of {L : Linked} {fR fS : LeanCFrontend.Ast.FunctionDecl} {bodyR bodyS : LeanCFrontend.Ast.FunctionBody}
    (hsy : L.syms = [⟨some 0, "lffi_rotl"⟩, ⟨none, "lffi_siphash13"⟩]) (hst : L.strs = [])
    (hdR : L.funDefs ⟨some 0, "lffi_rotl"⟩ = [(0, fR, bodyR)])
    (hdS : L.funDefs ⟨none, "lffi_siphash13"⟩ = [(0, fS, bodyS)]) : InitMem L mS := by
  refine ⟨by rw [hsy, hst]; decide, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨fun b => if b = 0 then 0x402000 else 0x401000, ?_, ?_, by simp [mS, mS₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl,
    fun b blk hb => by rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl⟩
  · rw [hsy] at h
    match b, h with
    | 0, h =>
      cases h
      exact ⟨bR, rfl, .fnUnit hdR
        rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | 1, h =>
      cases h
      exact ⟨bS, rfl, .fnUnit hdS
        rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 2, h => cases h
  · rw [hsy, hst] at h₁
    have : mS.next = 2 := rfl
    rw [this] at h₂; simp only [List.length_cons, List.length_nil] at h₁; omega
  · have h0 : b ≠ 0 := by intro hb; subst hb; exact absurd h (by decide)
    have h1 : b ≠ 1 := by intro hb; subst hb; exact absurd h (by decide)
    simp [mS, mS₀, h0, h1]
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases ‹Block.isObject _ = true›
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => (by cases h), fun h => absurd (mS_reach hsy h) (by decide)⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "lffi_siphash13"⟩) (by rw [hsy]; rfl) rfl, fun _ => rfl⟩
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mS_cases b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · right; decide
    · left; decide
    · exact absurd rfl hne

theorem mS_init : InitMem (linkOf [SipHash.unit]) mS :=
  mS_init_of (fR := (intake SipHash.unit).1.functions[0]!) (fS := (intake SipHash.unit).1.functions[1]!)
    (bodyR := SipHash.rBody SipHash.psStdint) (bodyS := SipHash.fBody SipHash.psStdint)
    syms_S strs_S (by kernel_rfl) (by kernel_rfl)

/-- **SipHash-1-3's unit has a defined startup, and it meets the
invariant** of `lffi_siphash13_leanCImplementsFrom`. -/
theorem sip_start : ∃ m, InitMem (linkOf [SipHash.unit]) m ∧ StartupOK (linkOf [SipHash.unit]) m ∧
    m.EnvClosed ∧ ConsBelowFn (linkOf [SipHash.unit]) m :=
  ⟨mS, mS_init, sip_leanStartup.1 mS, sip_leanStartup.2 mS mS_init (sip_leanStartup.1 mS)⟩

end LffiBridge.Examples.StartupFixtures
