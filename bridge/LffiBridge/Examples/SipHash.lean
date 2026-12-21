/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
/-
`lffi_siphash13`, SipHash-1-3 of one 64-bit word under a 128-bit key (the
fixture `c/csrc/src/siphash13.c`): the unit `include_c` freezes from the
bridge's lean.h-free copy `c/src/siphash13_stdint.c`, its AST, and the
Lean function it computes.
-/
import LeanCFrontendEmbed
import LeanCFrontend.Check.Soundness
import VerifiedCCSpec.Correctness
import VerifiedCCSpec.Frontend.Slice

namespace LffiBridge.Examples.SipHash

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### The Lean function

A copy of `LeanFFIC.Fixtures.SipHash` (`c/LeanFFIC/Fixtures/SipHash.lean`),
which the bridge cannot import. -/

/-- Rotate left by `n` bits, for `0 < n < 64`. -/
def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- The state: four 64-bit words. -/
structure State where
  v0 : UInt64
  v1 : UInt64
  v2 : UInt64
  v3 : UInt64
  deriving BEq, Repr

/-- One SipRound. -/
def sipRound (s : State) : State :=
  let v0 := s.v0 + s.v1
  let v1 := rotl s.v1 13 ^^^ v0
  let v0 := rotl v0 32
  let v2 := s.v2 + s.v3
  let v3 := rotl s.v3 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := rotl v3 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := rotl v1 17 ^^^ v2
  let v2 := rotl v2 32
  ⟨v0, v1, v2, v3⟩

/-- `n` SipRounds. -/
def sipRounds : Nat → State → State
  | 0, s => s
  | n + 1, s => sipRounds n (sipRound s)

/-- SipHash-`c`-`d` of the 8-byte message `m` (little-endian) under the
key `(k0, k1)`. -/
def sipHash (c d : Nat) (k0 k1 m : UInt64) : UInt64 :=
  let s : State := ⟨k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d,
    k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573⟩
  let compress (s : State) (b : UInt64) : State :=
    let s := sipRounds c { s with v3 := s.v3 ^^^ b }
    { s with v0 := s.v0 ^^^ b }
  let s := compress s m
  let s := compress s ((8 : UInt64) <<< 56)
  let s := sipRounds d { s with v2 := s.v2 ^^^ 0xff }
  s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- SipHash-1-3: what `lffi_siphash13` computes. -/
def siphash13 (k0 k1 m : UInt64) : UInt64 := sipHash 1 3 k0 k1 m

/-! ### The unit -/

/-- The unit, frozen from `c/src/siphash13_stdint.c` (which includes
`<stdint.h>`) under the manifest `c/lffi.json`; refreshed by
`lean-cfront-embed update`. -/
def unit : Embed.Included := include_c "siphash13_stdint.c" using "../../c/lffi.json"

/-- The program the statements take: the first slice of the frozen unit. -/
def prog : Ast.Program := (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).1

-- The slice rejects nothing.
#guard (VerifiedCC.Frontend.Slice.intake (fun _ => false) unit.elaborated.program).2.isEmpty

/-- **The frozen program is well typed** (`LeanCImplements`'s `WellTyped`
conjunct, PLAN.md's `FrozenUnits.typed`): one kernel reduction of the
frontend's checker on the frozen literal (`decide +kernel`, no
`native_decide`). -/
theorem unit_wellTyped : Check.WellTyped Target.x86_64_linux unit.elaborated.program :=
  Check.wellTyped_of_isOk (by decide +kernel)

/-! ### Its AST

Written with builders whose positions are given in the order the AST
prints them (post-order). -/

/-- The source positions of `src/siphash13_stdint.c`. -/
def psStdint (l c o : Nat) : SrcPos := { file := "src/siphash13_stdint.c", line := l, col := c, offset := o }

/- The AST below takes its source positions from `ps` (line, column,
offset), so that it describes any unit with this text at some place:
`psStdint` for `src/siphash13_stdint.c`, and `SipHashLeanH.psLeanH` for
`src/siphash13.c`, which includes `<lean/lean.h>`. -/
variable (ps : Nat → Nat → Nat → SrcPos)

def u64 : QualType := .mk (.int .ulong) {} (some "uint64_t")
def ulong : QualType := .mk (.int .ulong) {} none
def ullong : QualType := .mk (.int .ullong) {} none
def tInt : QualType := .mk (.int .int) {} none

def var (x : String) (t : QualType) (p : SrcPos) : Expr := .mk (.var (.local x)) t .lvalue p
/-- The read of the `uint64_t` variable `x`. -/
def rdP (x : String) (p₁ p₂ : SrcPos) : Expr := .mk (.conv .lvalue (var x u64 p₁) false false []) u64 .rvalue p₂
def rdI (x : String) (p₁ p₂ : SrcPos) : Expr := .mk (.conv .lvalue (var x tInt p₁) false false []) tInt .rvalue p₂

/-- `lffi_rotl`'s type, `uint64_t (uint64_t, int)`. -/
def rotlFT : FunType := .mk u64 [u64, tInt] false true
def fnQT : QualType := .mk (.function rotlFT) {} none
def fnPtrQT : QualType := .mk (.pointer fnQT) {} none

/-! #### `lffi_rotl` -/

/-- `(x << b) | (x >> (64 - b))`. -/
def rotlE : Expr :=
  .mk (.arith .bitOr (.unsigned 64)
    (.mk (.arith .shl (.unsigned 64) (rdP "x" (ps 16 56 55) (ps 16 56 55)) (rdI "b" (ps 16 61 60) (ps 16 61 60))
      false) u64 .rvalue (ps 16 58 57))
    (.mk (.arith .shr (.unsigned 64) (rdP "x" (ps 16 67 66) (ps 16 67 66))
      (.mk (.arith .sub (.signed 32) (.mk (.intConst 64) tInt .rvalue (ps 16 73 72))
        (rdI "b" (ps 16 78 77) (ps 16 78 77)) false) tInt .rvalue (ps 16 76 75))
      false) u64 .rvalue (ps 16 69 68))
    false) ulong .rvalue (ps 16 64 63)

def lvX : LocalVar := { name := "x", source := "x", type := u64, align := 8, loc := ps 16 36 35 }
def lvB : LocalVar := { name := "b", source := "b", type := tInt, align := 4, loc := ps 16 43 42 }

def rBody : FunctionBody :=
  { params := #[{ var := (lvX ps), incoming := u64, fenvAccess := false }, { var := (lvB ps), incoming := tInt, fenvAccess := false }],
    locals := #[], knr := false, body := .block #[] #[.ret (some (rotlE ps))] }

def rSym : Sym := ⟨some 0, "lffi_rotl"⟩

/-! #### `lffi_siphash13` -/

/-- `x = k ^ C` (a declaration's initialiser). -/
def initXor (x k : String) (c : Int) (p₀ p₁ p₂ p₃ p₄ p₅ : SrcPos) : Stmt :=
  .init x #[.store #[] (.mk (.conv .assign
    (.mk (.arith .bitXor (.unsigned 64) (.mk (.conv .usualArith (rdP k p₀ p₁) false false []) ullong .rvalue p₂)
      (.mk (.intConst c) ullong .rvalue p₃) false) ullong .rvalue p₄) false false []) ulong .rvalue p₅)]

/-- `b = (uint64_t)8 << 56`. -/
def initB (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .init "b" #[.store #[] (.mk (.arith .shl (.unsigned 64)
    (.mk (.conv .cast (.mk (.intConst 8) tInt .rvalue p₀) true false []) u64 .rvalue p₁)
    (.mk (.intConst 56) tInt .rvalue p₂) false) u64 .rvalue p₃)]

/-- `x op= y`. -/
def cmpV (o : ArithOp) (x y : String) (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign o (.unsigned 64) (var x u64 p₀) (rdP y p₁ p₂) ulong .usualArith .assign false) ulong
    .rvalue p₃)

/-- `v2 ^= 0xff`. -/
def cmpFF (p₀ p₁ p₂ p₃ : SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .bitXor (.unsigned 64) (var "v2" u64 p₀)
    (.mk (.conv .usualArith (.mk (.intConst 255) tInt .rvalue p₁) false false []) ulong .rvalue p₂) ulong .usualArith
    .assign false) ulong .rvalue p₃)

/-- The designator `lffi_rotl`, decayed. -/
def rotlD (p₁ p₂ : SrcPos) : Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "lffi_rotl" none)) fnQT .lvalue p₁) false false []) fnPtrQT .rvalue p₂

/-- The call `lffi_rotl(x, n)`. -/
def rotlCall (x : String) (n : Int) (p₁ p₂ p₃ p₄ p₅ p₆ : SrcPos) : Expr :=
  .mk (.call (rotlD p₁ p₂) #[rdP x p₃ p₄, .mk (.intConst n) tInt .rvalue p₅] rotlFT false) ulong .rvalue p₆

/-- `x = lffi_rotl(x, n)`. -/
def callS (x : String) (n : Int) (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ : SrcPos) : Stmt :=
  .expr (.mk (.assign (var x u64 p₀) (rotlCall x n p₁ p₂ p₃ p₄ p₅ p₆)) ulong .rvalue p₇)

/-- The statements of one `LFFI_SIPROUND`, at the positions `P 0`, `P 1`, …. -/
def roundStmts (P : Nat → SrcPos) : List Stmt :=
  [cmpV .add "v0" "v1" (P 0) (P 1) (P 2) (P 3),
   callS "v1" 13 (P 4) (P 5) (P 6) (P 7) (P 8) (P 9) (P 10) (P 11),
   cmpV .bitXor "v1" "v0" (P 12) (P 13) (P 14) (P 15),
   callS "v0" 32 (P 16) (P 17) (P 18) (P 19) (P 20) (P 21) (P 22) (P 23),
   cmpV .add "v2" "v3" (P 24) (P 25) (P 26) (P 27),
   callS "v3" 16 (P 28) (P 29) (P 30) (P 31) (P 32) (P 33) (P 34) (P 35),
   cmpV .bitXor "v3" "v2" (P 36) (P 37) (P 38) (P 39),
   cmpV .add "v0" "v3" (P 40) (P 41) (P 42) (P 43),
   callS "v3" 21 (P 44) (P 45) (P 46) (P 47) (P 48) (P 49) (P 50) (P 51),
   cmpV .bitXor "v3" "v0" (P 52) (P 53) (P 54) (P 55),
   cmpV .add "v2" "v1" (P 56) (P 57) (P 58) (P 59),
   callS "v1" 17 (P 60) (P 61) (P 62) (P 63) (P 64) (P 65) (P 66) (P 67),
   cmpV .bitXor "v1" "v2" (P 68) (P 69) (P 70) (P 71),
   callS "v2" 32 (P 72) (P 73) (P 74) (P 75) (P 76) (P 77) (P 78) (P 79)]

/-- One `LFFI_SIPROUND`: `do { … } while (0)`. -/
def roundS (P : Nat → SrcPos) : Stmt :=
  .doWhile (.block #[] (roundStmts P).toArray) (.mk (.intConst 0) tInt .rvalue (P 80))

/-- A read of `x`, for the return. -/
def xorE (a b : Expr) (p : SrcPos) : Expr := .mk (.arith .bitXor (.unsigned 64) a b false) ulong .rvalue p

/-- `return v0 ^ v1 ^ v2 ^ v3;`. -/
def retE (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : SrcPos) : Expr :=
  xorE (xorE (xorE (rdP "v0" p₀ p₁) (rdP "v1" p₂ p₃) p₄) (rdP "v2" p₅ p₆) p₇) (rdP "v3" p₈ p₉) p₁₀

def retS (p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ : SrcPos) : Stmt := .ret (some (retE p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀))

/-- The positions of the five `LFFI_SIPROUND` expansions, in the order `roundS` takes them. -/
def rposs : List (List SrcPos) := [
  [ps 32 12 374, ps 32 12 380, ps 32 12 380, ps 32 12 377, ps 32 12 384, ps 32 12 389, ps 32 12 389, ps 32 12 399, ps 32 12 399, ps 32 12 403, ps 32 12 398, ps 32 12 387, ps 32 12 408, ps 32 12 414, ps 32 12 414, ps 32 12 411, ps 32 12 418, ps 32 12 423, ps 32 12 423, ps 32 12 433, ps 32 12 433, ps 32 12 437, ps 32 12 432, ps 32 12 421, ps 32 12 442, ps 32 12 448, ps 32 12 448, ps 32 12 445, ps 32 12 452, ps 32 12 457, ps 32 12 457, ps 32 12 467, ps 32 12 467, ps 32 12 471, ps 32 12 466, ps 32 12 455, ps 32 12 476, ps 32 12 482, ps 32 12 482, ps 32 12 479, ps 32 12 486, ps 32 12 492, ps 32 12 492, ps 32 12 489, ps 32 12 496, ps 32 12 501, ps 32 12 501, ps 32 12 511, ps 32 12 511, ps 32 12 515, ps 32 12 510, ps 32 12 499, ps 32 12 520, ps 32 12 526, ps 32 12 526, ps 32 12 523, ps 32 12 530, ps 32 12 536, ps 32 12 536, ps 32 12 533, ps 32 12 540, ps 32 12 545, ps 32 12 545, ps 32 12 555, ps 32 12 555, ps 32 12 559, ps 32 12 554, ps 32 12 543, ps 32 12 564, ps 32 12 570, ps 32 12 570, ps 32 12 567, ps 32 12 574, ps 32 12 579, ps 32 12 579, ps 32 12 589, ps 32 12 589, ps 32 12 593, ps 32 12 588, ps 32 12 577, ps 32 12 607],
  [ps 33 12 636, ps 33 12 642, ps 33 12 642, ps 33 12 639, ps 33 12 646, ps 33 12 651, ps 33 12 651, ps 33 12 661, ps 33 12 661, ps 33 12 665, ps 33 12 660, ps 33 12 649, ps 33 12 670, ps 33 12 676, ps 33 12 676, ps 33 12 673, ps 33 12 680, ps 33 12 685, ps 33 12 685, ps 33 12 695, ps 33 12 695, ps 33 12 699, ps 33 12 694, ps 33 12 683, ps 33 12 704, ps 33 12 710, ps 33 12 710, ps 33 12 707, ps 33 12 714, ps 33 12 719, ps 33 12 719, ps 33 12 729, ps 33 12 729, ps 33 12 733, ps 33 12 728, ps 33 12 717, ps 33 12 738, ps 33 12 744, ps 33 12 744, ps 33 12 741, ps 33 12 748, ps 33 12 754, ps 33 12 754, ps 33 12 751, ps 33 12 758, ps 33 12 763, ps 33 12 763, ps 33 12 773, ps 33 12 773, ps 33 12 777, ps 33 12 772, ps 33 12 761, ps 33 12 782, ps 33 12 788, ps 33 12 788, ps 33 12 785, ps 33 12 792, ps 33 12 798, ps 33 12 798, ps 33 12 795, ps 33 12 802, ps 33 12 807, ps 33 12 807, ps 33 12 817, ps 33 12 817, ps 33 12 821, ps 33 12 816, ps 33 12 805, ps 33 12 826, ps 33 12 832, ps 33 12 832, ps 33 12 829, ps 33 12 836, ps 33 12 841, ps 33 12 841, ps 33 12 851, ps 33 12 851, ps 33 12 855, ps 33 12 850, ps 33 12 839, ps 33 12 869],
  [ps 35 3 903, ps 35 3 909, ps 35 3 909, ps 35 3 906, ps 35 3 913, ps 35 3 918, ps 35 3 918, ps 35 3 928, ps 35 3 928, ps 35 3 932, ps 35 3 927, ps 35 3 916, ps 35 3 937, ps 35 3 943, ps 35 3 943, ps 35 3 940, ps 35 3 947, ps 35 3 952, ps 35 3 952, ps 35 3 962, ps 35 3 962, ps 35 3 966, ps 35 3 961, ps 35 3 950, ps 35 3 971, ps 35 3 977, ps 35 3 977, ps 35 3 974, ps 35 3 981, ps 35 3 986, ps 35 3 986, ps 35 3 996, ps 35 3 996, ps 35 3 1000, ps 35 3 995, ps 35 3 984, ps 35 3 1005, ps 35 3 1011, ps 35 3 1011, ps 35 3 1008, ps 35 3 1015, ps 35 3 1021, ps 35 3 1021, ps 35 3 1018, ps 35 3 1025, ps 35 3 1030, ps 35 3 1030, ps 35 3 1040, ps 35 3 1040, ps 35 3 1044, ps 35 3 1039, ps 35 3 1028, ps 35 3 1049, ps 35 3 1055, ps 35 3 1055, ps 35 3 1052, ps 35 3 1059, ps 35 3 1065, ps 35 3 1065, ps 35 3 1062, ps 35 3 1069, ps 35 3 1074, ps 35 3 1074, ps 35 3 1084, ps 35 3 1084, ps 35 3 1088, ps 35 3 1083, ps 35 3 1072, ps 35 3 1093, ps 35 3 1099, ps 35 3 1099, ps 35 3 1096, ps 35 3 1103, ps 35 3 1108, ps 35 3 1108, ps 35 3 1118, ps 35 3 1118, ps 35 3 1122, ps 35 3 1117, ps 35 3 1106, ps 35 3 1136],
  [ps 35 18 1145, ps 35 18 1151, ps 35 18 1151, ps 35 18 1148, ps 35 18 1155, ps 35 18 1160, ps 35 18 1160, ps 35 18 1170, ps 35 18 1170, ps 35 18 1174, ps 35 18 1169, ps 35 18 1158, ps 35 18 1179, ps 35 18 1185, ps 35 18 1185, ps 35 18 1182, ps 35 18 1189, ps 35 18 1194, ps 35 18 1194, ps 35 18 1204, ps 35 18 1204, ps 35 18 1208, ps 35 18 1203, ps 35 18 1192, ps 35 18 1213, ps 35 18 1219, ps 35 18 1219, ps 35 18 1216, ps 35 18 1223, ps 35 18 1228, ps 35 18 1228, ps 35 18 1238, ps 35 18 1238, ps 35 18 1242, ps 35 18 1237, ps 35 18 1226, ps 35 18 1247, ps 35 18 1253, ps 35 18 1253, ps 35 18 1250, ps 35 18 1257, ps 35 18 1263, ps 35 18 1263, ps 35 18 1260, ps 35 18 1267, ps 35 18 1272, ps 35 18 1272, ps 35 18 1282, ps 35 18 1282, ps 35 18 1286, ps 35 18 1281, ps 35 18 1270, ps 35 18 1291, ps 35 18 1297, ps 35 18 1297, ps 35 18 1294, ps 35 18 1301, ps 35 18 1307, ps 35 18 1307, ps 35 18 1304, ps 35 18 1311, ps 35 18 1316, ps 35 18 1316, ps 35 18 1326, ps 35 18 1326, ps 35 18 1330, ps 35 18 1325, ps 35 18 1314, ps 35 18 1335, ps 35 18 1341, ps 35 18 1341, ps 35 18 1338, ps 35 18 1345, ps 35 18 1350, ps 35 18 1350, ps 35 18 1360, ps 35 18 1360, ps 35 18 1364, ps 35 18 1359, ps 35 18 1348, ps 35 18 1378],
  [ps 35 33 1387, ps 35 33 1393, ps 35 33 1393, ps 35 33 1390, ps 35 33 1397, ps 35 33 1402, ps 35 33 1402, ps 35 33 1412, ps 35 33 1412, ps 35 33 1416, ps 35 33 1411, ps 35 33 1400, ps 35 33 1421, ps 35 33 1427, ps 35 33 1427, ps 35 33 1424, ps 35 33 1431, ps 35 33 1436, ps 35 33 1436, ps 35 33 1446, ps 35 33 1446, ps 35 33 1450, ps 35 33 1445, ps 35 33 1434, ps 35 33 1455, ps 35 33 1461, ps 35 33 1461, ps 35 33 1458, ps 35 33 1465, ps 35 33 1470, ps 35 33 1470, ps 35 33 1480, ps 35 33 1480, ps 35 33 1484, ps 35 33 1479, ps 35 33 1468, ps 35 33 1489, ps 35 33 1495, ps 35 33 1495, ps 35 33 1492, ps 35 33 1499, ps 35 33 1505, ps 35 33 1505, ps 35 33 1502, ps 35 33 1509, ps 35 33 1514, ps 35 33 1514, ps 35 33 1524, ps 35 33 1524, ps 35 33 1528, ps 35 33 1523, ps 35 33 1512, ps 35 33 1533, ps 35 33 1539, ps 35 33 1539, ps 35 33 1536, ps 35 33 1543, ps 35 33 1549, ps 35 33 1549, ps 35 33 1546, ps 35 33 1553, ps 35 33 1558, ps 35 33 1558, ps 35 33 1568, ps 35 33 1568, ps 35 33 1572, ps 35 33 1567, ps 35 33 1556, ps 35 33 1577, ps 35 33 1583, ps 35 33 1583, ps 35 33 1580, ps 35 33 1587, ps 35 33 1592, ps 35 33 1592, ps 35 33 1602, ps 35 33 1602, ps 35 33 1606, ps 35 33 1601, ps 35 33 1590, ps 35 33 1620]
]

/-- The positions of round `r`. -/
def rpos (r : Nat) (i : Nat) : SrcPos := (((rposs ps).getD r []).getD i default)

/-- The body's statements (`c/src/siphash13_stdint.c`, lines 27–36). -/
def stmts : List Stmt := [
  initXor "v0" "k0" 8317987319222330741 (ps 27 17 164) (ps 27 17 164) (ps 27 17 164) (ps 27 22 169) (ps 27 20 167) (ps 27 20 167),
  initXor "v1" "k1" 7237128888997146477 (ps 28 17 208) (ps 28 17 208) (ps 28 17 208) (ps 28 22 213) (ps 28 20 211) (ps 28 20 211),
  initXor "v2" "k0" 7816392313619706465 (ps 29 17 252) (ps 29 17 252) (ps 29 17 252) (ps 29 22 257) (ps 29 20 255) (ps 29 20 255),
  initXor "v3" "k1" 8387220255154660723 (ps 30 17 296) (ps 30 17 296) (ps 30 17 296) (ps 30 22 301) (ps 30 20 299) (ps 30 20 299),
  initB (ps 31 26 349) (ps 31 26 349) (ps 31 31 354) (ps 31 28 351),
  cmpV .bitXor "v3" "m" (ps 32 3 360) (ps 32 9 366) (ps 32 9 366) (ps 32 6 363),
  roundS ((rpos ps) 0),
  cmpV .bitXor "v0" "m" (ps 32 27 611) (ps 32 33 617) (ps 32 33 617) (ps 32 30 614),
  cmpV .bitXor "v3" "b" (ps 33 3 622) (ps 33 9 628) (ps 33 9 628) (ps 33 6 625),
  roundS ((rpos ps) 1),
  cmpV .bitXor "v0" "b" (ps 33 27 873) (ps 33 33 879) (ps 33 33 879) (ps 33 30 876),
  cmpFF (ps 34 3 884) (ps 34 9 890) (ps 34 9 890) (ps 34 6 887),
  roundS ((rpos ps) 2),
  roundS ((rpos ps) 3),
  roundS ((rpos ps) 4),
  retS (ps 36 10 1633) (ps 36 10 1633) (ps 36 15 1638) (ps 36 15 1638) (ps 36 13 1636) (ps 36 20 1643) (ps 36 20 1643) (ps 36 18 1641) (ps 36 25 1648) (ps 36 25 1648) (ps 36 23 1646)
]

def lvK0 : LocalVar := { name := "k0", source := "k0", type := u64, align := 8, loc := ps 26 34 117 }
def lvK1 : LocalVar := { name := "k1", source := "k1", type := u64, align := 8, loc := ps 26 47 130 }
def lvM : LocalVar := { name := "m", source := "m", type := u64, align := 8, loc := ps 26 60 143 }
def lvV0 : LocalVar := { name := "v0", source := "v0", type := u64, align := 8, loc := ps 27 12 159 }
def lvV1 : LocalVar := { name := "v1", source := "v1", type := u64, align := 8, loc := ps 28 12 203 }
def lvV2 : LocalVar := { name := "v2", source := "v2", type := u64, align := 8, loc := ps 29 12 247 }
def lvV3 : LocalVar := { name := "v3", source := "v3", type := u64, align := 8, loc := ps 30 12 291 }
def lvBB : LocalVar := { name := "b", source := "b", type := u64, align := 8, loc := ps 31 12 335 }

def bodyStmt : Stmt := .block #["v0", "v1", "v2", "v3", "b"] (stmts ps).toArray

def fBody : FunctionBody :=
  { params := #[{ var := (lvK0 ps), incoming := u64, fenvAccess := false }, { var := (lvK1 ps), incoming := u64, fenvAccess := false },
      { var := (lvM ps), incoming := u64, fenvAccess := false }],
    locals := #[(lvV0 ps), (lvV1 ps), (lvV2 ps), (lvV3 ps), (lvBB ps)], knr := false, body := (bodyStmt ps) }

def fType : FunType := .mk u64 [u64, u64, u64] false true

def fSym : Sym := ⟨none, "lffi_siphash13"⟩

/-- The unit's two functions. -/
def dR : FunctionDecl := prog.functions[0]!
def dF : FunctionDecl := prog.functions[1]!

-- They are `lffi_rotl` (static) and `lffi_siphash13`, with these bodies, types and linkages.
#guard prog.functions.size == 2
#guard prog.globals.size == 0
#guard (dR.body == some (rBody psStdint), dR.type == rotlFT, dR.linkage == .internal, dR.noreturn,
  dR.symbol == "lffi_rotl") == (true, true, true, false, true)
#guard (dF.body == some (fBody psStdint), dF.type == fType, dF.linkage == .external, dF.definition == .external, dF.noreturn,
  dF.symbol == "lffi_siphash13") == (true, true, true, true, false, true)

end LffiBridge.Examples.SipHash
