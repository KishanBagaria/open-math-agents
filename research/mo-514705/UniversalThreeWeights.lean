import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Pi

/-!
# Positive weights of spread three for Phan’s codimension-four problem

The final theorem is `OMA.PhanSupport.universal_three_weights`.
All assertions are checked by the Lean kernel, including the finite mask calculation.
-/

namespace OMA.PhanFour
/-- Families are coded by 16 bits. Bit s records membership of the subset with characteristic mask s. -/
def closed (n : ℕ) : Bool :=
  (!n.testBit 1 || !n.testBit 2 || n.testBit 0) && (!n.testBit 1 || !n.testBit 4 || n.testBit 0) && (!n.testBit 1 || !n.testBit 6 || n.testBit 0) && (!n.testBit 1 || !n.testBit 8 || n.testBit 0) && (!n.testBit 1 || !n.testBit 10 || n.testBit 0) && (!n.testBit 1 || !n.testBit 12 || n.testBit 0) && (!n.testBit 1 || !n.testBit 14 || n.testBit 0) && (!n.testBit 2 || !n.testBit 4 || n.testBit 0) && (!n.testBit 2 || !n.testBit 5 || n.testBit 0) && (!n.testBit 2 || !n.testBit 8 || n.testBit 0) && (!n.testBit 2 || !n.testBit 9 || n.testBit 0) && (!n.testBit 2 || !n.testBit 12 || n.testBit 0) && (!n.testBit 2 || !n.testBit 13 || n.testBit 0) && (!n.testBit 3 || !n.testBit 4 || n.testBit 0) && (!n.testBit 3 || !n.testBit 5 || n.testBit 1) && (!n.testBit 3 || !n.testBit 6 || n.testBit 2) && (!n.testBit 3 || !n.testBit 8 || n.testBit 0) && (!n.testBit 3 || !n.testBit 9 || n.testBit 1) && (!n.testBit 3 || !n.testBit 10 || n.testBit 2) && (!n.testBit 3 || !n.testBit 12 || n.testBit 0) && (!n.testBit 3 || !n.testBit 13 || n.testBit 1) && (!n.testBit 3 || !n.testBit 14 || n.testBit 2) && (!n.testBit 4 || !n.testBit 8 || n.testBit 0) && (!n.testBit 4 || !n.testBit 9 || n.testBit 0) && (!n.testBit 4 || !n.testBit 10 || n.testBit 0) && (!n.testBit 4 || !n.testBit 11 || n.testBit 0) && (!n.testBit 5 || !n.testBit 6 || n.testBit 4) && (!n.testBit 5 || !n.testBit 8 || n.testBit 0) && (!n.testBit 5 || !n.testBit 9 || n.testBit 1) && (!n.testBit 5 || !n.testBit 10 || n.testBit 0) && (!n.testBit 5 || !n.testBit 11 || n.testBit 1) && (!n.testBit 5 || !n.testBit 12 || n.testBit 4) && (!n.testBit 5 || !n.testBit 14 || n.testBit 4) && (!n.testBit 6 || !n.testBit 8 || n.testBit 0) && (!n.testBit 6 || !n.testBit 9 || n.testBit 0) && (!n.testBit 6 || !n.testBit 10 || n.testBit 2) && (!n.testBit 6 || !n.testBit 11 || n.testBit 2) && (!n.testBit 6 || !n.testBit 12 || n.testBit 4) && (!n.testBit 6 || !n.testBit 13 || n.testBit 4) && (!n.testBit 7 || !n.testBit 8 || n.testBit 0) && (!n.testBit 7 || !n.testBit 9 || n.testBit 1) && (!n.testBit 7 || !n.testBit 10 || n.testBit 2) && (!n.testBit 7 || !n.testBit 11 || n.testBit 3) && (!n.testBit 7 || !n.testBit 12 || n.testBit 4) && (!n.testBit 7 || !n.testBit 13 || n.testBit 5) && (!n.testBit 7 || !n.testBit 14 || n.testBit 6) && (!n.testBit 9 || !n.testBit 10 || n.testBit 8) && (!n.testBit 9 || !n.testBit 12 || n.testBit 8) && (!n.testBit 9 || !n.testBit 14 || n.testBit 8) && (!n.testBit 10 || !n.testBit 12 || n.testBit 8) && (!n.testBit 10 || !n.testBit 13 || n.testBit 8) && (!n.testBit 11 || !n.testBit 12 || n.testBit 8) && (!n.testBit 11 || !n.testBit 13 || n.testBit 9) && (!n.testBit 11 || !n.testBit 14 || n.testBit 10) && (!n.testBit 13 || !n.testBit 14 || n.testBit 12)
private def nibble : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 3
  | 12 => 2
  | 13 => 3
  | 14 => 3
  | 15 => 4
  | _ => 0

def card16 (n : ℕ) : ℕ := nibble (n%16) + nibble (n/16%16) + nibble (n/256%16) + nibble (n/4096%16)
def support (n i : ℕ) : ℕ := n &&& ([43690,52428,61680,65280][i]!)
/-- The three other support columns are given cyclically. A zero column receives the lower weight. -/
def weight (a b c d : ℕ) : ℕ :=
  if a=0 then 1 else
    if ((a &&& b)=a ∧ (a &&& c)=a ∧ (a &&& d)=a) ∨
      ((a≠b ∧ a≠c ∧ a≠d) ∧ ((a &&& b)=a ∨ (a &&& c)=a ∨ (a &&& d)=a)) then 3 else 1

def balanced (n : ℕ) : Bool :=
  let a := support n 0
  let b := support n 1
  let c := support n 2
  let d := support n 3
  let u := weight a b c d
  let v := weight b c d a
  let w := weight c d a b
  let z := weight d a b c
  decide (2*(u*card16 a + v*card16 b + w*card16 c + z*card16 d) ≤
    (u+v+w+z)*card16 n)

def valid (n : ℕ) : Bool := !n.testBit 0 || !closed n || balanced n
set_option maxRecDepth 30000
set_option maxHeartbeats 0
private theorem block0 : (List.range 256).all (fun j => valid (0*256+j)) = true := by decide +kernel
private theorem block1 : (List.range 256).all (fun j => valid (1*256+j)) = true := by decide +kernel
private theorem block2 : (List.range 256).all (fun j => valid (2*256+j)) = true := by decide +kernel
private theorem block3 : (List.range 256).all (fun j => valid (3*256+j)) = true := by decide +kernel
private theorem block4 : (List.range 256).all (fun j => valid (4*256+j)) = true := by decide +kernel
private theorem block5 : (List.range 256).all (fun j => valid (5*256+j)) = true := by decide +kernel
private theorem block6 : (List.range 256).all (fun j => valid (6*256+j)) = true := by decide +kernel
private theorem block7 : (List.range 256).all (fun j => valid (7*256+j)) = true := by decide +kernel
private theorem block8 : (List.range 256).all (fun j => valid (8*256+j)) = true := by decide +kernel
private theorem block9 : (List.range 256).all (fun j => valid (9*256+j)) = true := by decide +kernel
private theorem block10 : (List.range 256).all (fun j => valid (10*256+j)) = true := by decide +kernel
private theorem block11 : (List.range 256).all (fun j => valid (11*256+j)) = true := by decide +kernel
private theorem block12 : (List.range 256).all (fun j => valid (12*256+j)) = true := by decide +kernel
private theorem block13 : (List.range 256).all (fun j => valid (13*256+j)) = true := by decide +kernel
private theorem block14 : (List.range 256).all (fun j => valid (14*256+j)) = true := by decide +kernel
private theorem block15 : (List.range 256).all (fun j => valid (15*256+j)) = true := by decide +kernel
private theorem block16 : (List.range 256).all (fun j => valid (16*256+j)) = true := by decide +kernel
private theorem block17 : (List.range 256).all (fun j => valid (17*256+j)) = true := by decide +kernel
private theorem block18 : (List.range 256).all (fun j => valid (18*256+j)) = true := by decide +kernel
private theorem block19 : (List.range 256).all (fun j => valid (19*256+j)) = true := by decide +kernel
private theorem block20 : (List.range 256).all (fun j => valid (20*256+j)) = true := by decide +kernel
private theorem block21 : (List.range 256).all (fun j => valid (21*256+j)) = true := by decide +kernel
private theorem block22 : (List.range 256).all (fun j => valid (22*256+j)) = true := by decide +kernel
private theorem block23 : (List.range 256).all (fun j => valid (23*256+j)) = true := by decide +kernel
private theorem block24 : (List.range 256).all (fun j => valid (24*256+j)) = true := by decide +kernel
private theorem block25 : (List.range 256).all (fun j => valid (25*256+j)) = true := by decide +kernel
private theorem block26 : (List.range 256).all (fun j => valid (26*256+j)) = true := by decide +kernel
private theorem block27 : (List.range 256).all (fun j => valid (27*256+j)) = true := by decide +kernel
private theorem block28 : (List.range 256).all (fun j => valid (28*256+j)) = true := by decide +kernel
private theorem block29 : (List.range 256).all (fun j => valid (29*256+j)) = true := by decide +kernel
private theorem block30 : (List.range 256).all (fun j => valid (30*256+j)) = true := by decide +kernel
private theorem block31 : (List.range 256).all (fun j => valid (31*256+j)) = true := by decide +kernel
private theorem block32 : (List.range 256).all (fun j => valid (32*256+j)) = true := by decide +kernel
private theorem block33 : (List.range 256).all (fun j => valid (33*256+j)) = true := by decide +kernel
private theorem block34 : (List.range 256).all (fun j => valid (34*256+j)) = true := by decide +kernel
private theorem block35 : (List.range 256).all (fun j => valid (35*256+j)) = true := by decide +kernel
private theorem block36 : (List.range 256).all (fun j => valid (36*256+j)) = true := by decide +kernel
private theorem block37 : (List.range 256).all (fun j => valid (37*256+j)) = true := by decide +kernel
private theorem block38 : (List.range 256).all (fun j => valid (38*256+j)) = true := by decide +kernel
private theorem block39 : (List.range 256).all (fun j => valid (39*256+j)) = true := by decide +kernel
private theorem block40 : (List.range 256).all (fun j => valid (40*256+j)) = true := by decide +kernel
private theorem block41 : (List.range 256).all (fun j => valid (41*256+j)) = true := by decide +kernel
private theorem block42 : (List.range 256).all (fun j => valid (42*256+j)) = true := by decide +kernel
private theorem block43 : (List.range 256).all (fun j => valid (43*256+j)) = true := by decide +kernel
private theorem block44 : (List.range 256).all (fun j => valid (44*256+j)) = true := by decide +kernel
private theorem block45 : (List.range 256).all (fun j => valid (45*256+j)) = true := by decide +kernel
private theorem block46 : (List.range 256).all (fun j => valid (46*256+j)) = true := by decide +kernel
private theorem block47 : (List.range 256).all (fun j => valid (47*256+j)) = true := by decide +kernel
private theorem block48 : (List.range 256).all (fun j => valid (48*256+j)) = true := by decide +kernel
private theorem block49 : (List.range 256).all (fun j => valid (49*256+j)) = true := by decide +kernel
private theorem block50 : (List.range 256).all (fun j => valid (50*256+j)) = true := by decide +kernel
private theorem block51 : (List.range 256).all (fun j => valid (51*256+j)) = true := by decide +kernel
private theorem block52 : (List.range 256).all (fun j => valid (52*256+j)) = true := by decide +kernel
private theorem block53 : (List.range 256).all (fun j => valid (53*256+j)) = true := by decide +kernel
private theorem block54 : (List.range 256).all (fun j => valid (54*256+j)) = true := by decide +kernel
private theorem block55 : (List.range 256).all (fun j => valid (55*256+j)) = true := by decide +kernel
private theorem block56 : (List.range 256).all (fun j => valid (56*256+j)) = true := by decide +kernel
private theorem block57 : (List.range 256).all (fun j => valid (57*256+j)) = true := by decide +kernel
private theorem block58 : (List.range 256).all (fun j => valid (58*256+j)) = true := by decide +kernel
private theorem block59 : (List.range 256).all (fun j => valid (59*256+j)) = true := by decide +kernel
private theorem block60 : (List.range 256).all (fun j => valid (60*256+j)) = true := by decide +kernel
private theorem block61 : (List.range 256).all (fun j => valid (61*256+j)) = true := by decide +kernel
private theorem block62 : (List.range 256).all (fun j => valid (62*256+j)) = true := by decide +kernel
private theorem block63 : (List.range 256).all (fun j => valid (63*256+j)) = true := by decide +kernel
private theorem block64 : (List.range 256).all (fun j => valid (64*256+j)) = true := by decide +kernel
private theorem block65 : (List.range 256).all (fun j => valid (65*256+j)) = true := by decide +kernel
private theorem block66 : (List.range 256).all (fun j => valid (66*256+j)) = true := by decide +kernel
private theorem block67 : (List.range 256).all (fun j => valid (67*256+j)) = true := by decide +kernel
private theorem block68 : (List.range 256).all (fun j => valid (68*256+j)) = true := by decide +kernel
private theorem block69 : (List.range 256).all (fun j => valid (69*256+j)) = true := by decide +kernel
private theorem block70 : (List.range 256).all (fun j => valid (70*256+j)) = true := by decide +kernel
private theorem block71 : (List.range 256).all (fun j => valid (71*256+j)) = true := by decide +kernel
private theorem block72 : (List.range 256).all (fun j => valid (72*256+j)) = true := by decide +kernel
private theorem block73 : (List.range 256).all (fun j => valid (73*256+j)) = true := by decide +kernel
private theorem block74 : (List.range 256).all (fun j => valid (74*256+j)) = true := by decide +kernel
private theorem block75 : (List.range 256).all (fun j => valid (75*256+j)) = true := by decide +kernel
private theorem block76 : (List.range 256).all (fun j => valid (76*256+j)) = true := by decide +kernel
private theorem block77 : (List.range 256).all (fun j => valid (77*256+j)) = true := by decide +kernel
private theorem block78 : (List.range 256).all (fun j => valid (78*256+j)) = true := by decide +kernel
private theorem block79 : (List.range 256).all (fun j => valid (79*256+j)) = true := by decide +kernel
private theorem block80 : (List.range 256).all (fun j => valid (80*256+j)) = true := by decide +kernel
private theorem block81 : (List.range 256).all (fun j => valid (81*256+j)) = true := by decide +kernel
private theorem block82 : (List.range 256).all (fun j => valid (82*256+j)) = true := by decide +kernel
private theorem block83 : (List.range 256).all (fun j => valid (83*256+j)) = true := by decide +kernel
private theorem block84 : (List.range 256).all (fun j => valid (84*256+j)) = true := by decide +kernel
private theorem block85 : (List.range 256).all (fun j => valid (85*256+j)) = true := by decide +kernel
private theorem block86 : (List.range 256).all (fun j => valid (86*256+j)) = true := by decide +kernel
private theorem block87 : (List.range 256).all (fun j => valid (87*256+j)) = true := by decide +kernel
private theorem block88 : (List.range 256).all (fun j => valid (88*256+j)) = true := by decide +kernel
private theorem block89 : (List.range 256).all (fun j => valid (89*256+j)) = true := by decide +kernel
private theorem block90 : (List.range 256).all (fun j => valid (90*256+j)) = true := by decide +kernel
private theorem block91 : (List.range 256).all (fun j => valid (91*256+j)) = true := by decide +kernel
private theorem block92 : (List.range 256).all (fun j => valid (92*256+j)) = true := by decide +kernel
private theorem block93 : (List.range 256).all (fun j => valid (93*256+j)) = true := by decide +kernel
private theorem block94 : (List.range 256).all (fun j => valid (94*256+j)) = true := by decide +kernel
private theorem block95 : (List.range 256).all (fun j => valid (95*256+j)) = true := by decide +kernel
private theorem block96 : (List.range 256).all (fun j => valid (96*256+j)) = true := by decide +kernel
private theorem block97 : (List.range 256).all (fun j => valid (97*256+j)) = true := by decide +kernel
private theorem block98 : (List.range 256).all (fun j => valid (98*256+j)) = true := by decide +kernel
private theorem block99 : (List.range 256).all (fun j => valid (99*256+j)) = true := by decide +kernel
private theorem block100 : (List.range 256).all (fun j => valid (100*256+j)) = true := by decide +kernel
private theorem block101 : (List.range 256).all (fun j => valid (101*256+j)) = true := by decide +kernel
private theorem block102 : (List.range 256).all (fun j => valid (102*256+j)) = true := by decide +kernel
private theorem block103 : (List.range 256).all (fun j => valid (103*256+j)) = true := by decide +kernel
private theorem block104 : (List.range 256).all (fun j => valid (104*256+j)) = true := by decide +kernel
private theorem block105 : (List.range 256).all (fun j => valid (105*256+j)) = true := by decide +kernel
private theorem block106 : (List.range 256).all (fun j => valid (106*256+j)) = true := by decide +kernel
private theorem block107 : (List.range 256).all (fun j => valid (107*256+j)) = true := by decide +kernel
private theorem block108 : (List.range 256).all (fun j => valid (108*256+j)) = true := by decide +kernel
private theorem block109 : (List.range 256).all (fun j => valid (109*256+j)) = true := by decide +kernel
private theorem block110 : (List.range 256).all (fun j => valid (110*256+j)) = true := by decide +kernel
private theorem block111 : (List.range 256).all (fun j => valid (111*256+j)) = true := by decide +kernel
private theorem block112 : (List.range 256).all (fun j => valid (112*256+j)) = true := by decide +kernel
private theorem block113 : (List.range 256).all (fun j => valid (113*256+j)) = true := by decide +kernel
private theorem block114 : (List.range 256).all (fun j => valid (114*256+j)) = true := by decide +kernel
private theorem block115 : (List.range 256).all (fun j => valid (115*256+j)) = true := by decide +kernel
private theorem block116 : (List.range 256).all (fun j => valid (116*256+j)) = true := by decide +kernel
private theorem block117 : (List.range 256).all (fun j => valid (117*256+j)) = true := by decide +kernel
private theorem block118 : (List.range 256).all (fun j => valid (118*256+j)) = true := by decide +kernel
private theorem block119 : (List.range 256).all (fun j => valid (119*256+j)) = true := by decide +kernel
private theorem block120 : (List.range 256).all (fun j => valid (120*256+j)) = true := by decide +kernel
private theorem block121 : (List.range 256).all (fun j => valid (121*256+j)) = true := by decide +kernel
private theorem block122 : (List.range 256).all (fun j => valid (122*256+j)) = true := by decide +kernel
private theorem block123 : (List.range 256).all (fun j => valid (123*256+j)) = true := by decide +kernel
private theorem block124 : (List.range 256).all (fun j => valid (124*256+j)) = true := by decide +kernel
private theorem block125 : (List.range 256).all (fun j => valid (125*256+j)) = true := by decide +kernel
private theorem block126 : (List.range 256).all (fun j => valid (126*256+j)) = true := by decide +kernel
private theorem block127 : (List.range 256).all (fun j => valid (127*256+j)) = true := by decide +kernel
private theorem block128 : (List.range 256).all (fun j => valid (128*256+j)) = true := by decide +kernel
private theorem block129 : (List.range 256).all (fun j => valid (129*256+j)) = true := by decide +kernel
private theorem block130 : (List.range 256).all (fun j => valid (130*256+j)) = true := by decide +kernel
private theorem block131 : (List.range 256).all (fun j => valid (131*256+j)) = true := by decide +kernel
private theorem block132 : (List.range 256).all (fun j => valid (132*256+j)) = true := by decide +kernel
private theorem block133 : (List.range 256).all (fun j => valid (133*256+j)) = true := by decide +kernel
private theorem block134 : (List.range 256).all (fun j => valid (134*256+j)) = true := by decide +kernel
private theorem block135 : (List.range 256).all (fun j => valid (135*256+j)) = true := by decide +kernel
private theorem block136 : (List.range 256).all (fun j => valid (136*256+j)) = true := by decide +kernel
private theorem block137 : (List.range 256).all (fun j => valid (137*256+j)) = true := by decide +kernel
private theorem block138 : (List.range 256).all (fun j => valid (138*256+j)) = true := by decide +kernel
private theorem block139 : (List.range 256).all (fun j => valid (139*256+j)) = true := by decide +kernel
private theorem block140 : (List.range 256).all (fun j => valid (140*256+j)) = true := by decide +kernel
private theorem block141 : (List.range 256).all (fun j => valid (141*256+j)) = true := by decide +kernel
private theorem block142 : (List.range 256).all (fun j => valid (142*256+j)) = true := by decide +kernel
private theorem block143 : (List.range 256).all (fun j => valid (143*256+j)) = true := by decide +kernel
private theorem block144 : (List.range 256).all (fun j => valid (144*256+j)) = true := by decide +kernel
private theorem block145 : (List.range 256).all (fun j => valid (145*256+j)) = true := by decide +kernel
private theorem block146 : (List.range 256).all (fun j => valid (146*256+j)) = true := by decide +kernel
private theorem block147 : (List.range 256).all (fun j => valid (147*256+j)) = true := by decide +kernel
private theorem block148 : (List.range 256).all (fun j => valid (148*256+j)) = true := by decide +kernel
private theorem block149 : (List.range 256).all (fun j => valid (149*256+j)) = true := by decide +kernel
private theorem block150 : (List.range 256).all (fun j => valid (150*256+j)) = true := by decide +kernel
private theorem block151 : (List.range 256).all (fun j => valid (151*256+j)) = true := by decide +kernel
private theorem block152 : (List.range 256).all (fun j => valid (152*256+j)) = true := by decide +kernel
private theorem block153 : (List.range 256).all (fun j => valid (153*256+j)) = true := by decide +kernel
private theorem block154 : (List.range 256).all (fun j => valid (154*256+j)) = true := by decide +kernel
private theorem block155 : (List.range 256).all (fun j => valid (155*256+j)) = true := by decide +kernel
private theorem block156 : (List.range 256).all (fun j => valid (156*256+j)) = true := by decide +kernel
private theorem block157 : (List.range 256).all (fun j => valid (157*256+j)) = true := by decide +kernel
private theorem block158 : (List.range 256).all (fun j => valid (158*256+j)) = true := by decide +kernel
private theorem block159 : (List.range 256).all (fun j => valid (159*256+j)) = true := by decide +kernel
private theorem block160 : (List.range 256).all (fun j => valid (160*256+j)) = true := by decide +kernel
private theorem block161 : (List.range 256).all (fun j => valid (161*256+j)) = true := by decide +kernel
private theorem block162 : (List.range 256).all (fun j => valid (162*256+j)) = true := by decide +kernel
private theorem block163 : (List.range 256).all (fun j => valid (163*256+j)) = true := by decide +kernel
private theorem block164 : (List.range 256).all (fun j => valid (164*256+j)) = true := by decide +kernel
private theorem block165 : (List.range 256).all (fun j => valid (165*256+j)) = true := by decide +kernel
private theorem block166 : (List.range 256).all (fun j => valid (166*256+j)) = true := by decide +kernel
private theorem block167 : (List.range 256).all (fun j => valid (167*256+j)) = true := by decide +kernel
private theorem block168 : (List.range 256).all (fun j => valid (168*256+j)) = true := by decide +kernel
private theorem block169 : (List.range 256).all (fun j => valid (169*256+j)) = true := by decide +kernel
private theorem block170 : (List.range 256).all (fun j => valid (170*256+j)) = true := by decide +kernel
private theorem block171 : (List.range 256).all (fun j => valid (171*256+j)) = true := by decide +kernel
private theorem block172 : (List.range 256).all (fun j => valid (172*256+j)) = true := by decide +kernel
private theorem block173 : (List.range 256).all (fun j => valid (173*256+j)) = true := by decide +kernel
private theorem block174 : (List.range 256).all (fun j => valid (174*256+j)) = true := by decide +kernel
private theorem block175 : (List.range 256).all (fun j => valid (175*256+j)) = true := by decide +kernel
private theorem block176 : (List.range 256).all (fun j => valid (176*256+j)) = true := by decide +kernel
private theorem block177 : (List.range 256).all (fun j => valid (177*256+j)) = true := by decide +kernel
private theorem block178 : (List.range 256).all (fun j => valid (178*256+j)) = true := by decide +kernel
private theorem block179 : (List.range 256).all (fun j => valid (179*256+j)) = true := by decide +kernel
private theorem block180 : (List.range 256).all (fun j => valid (180*256+j)) = true := by decide +kernel
private theorem block181 : (List.range 256).all (fun j => valid (181*256+j)) = true := by decide +kernel
private theorem block182 : (List.range 256).all (fun j => valid (182*256+j)) = true := by decide +kernel
private theorem block183 : (List.range 256).all (fun j => valid (183*256+j)) = true := by decide +kernel
private theorem block184 : (List.range 256).all (fun j => valid (184*256+j)) = true := by decide +kernel
private theorem block185 : (List.range 256).all (fun j => valid (185*256+j)) = true := by decide +kernel
private theorem block186 : (List.range 256).all (fun j => valid (186*256+j)) = true := by decide +kernel
private theorem block187 : (List.range 256).all (fun j => valid (187*256+j)) = true := by decide +kernel
private theorem block188 : (List.range 256).all (fun j => valid (188*256+j)) = true := by decide +kernel
private theorem block189 : (List.range 256).all (fun j => valid (189*256+j)) = true := by decide +kernel
private theorem block190 : (List.range 256).all (fun j => valid (190*256+j)) = true := by decide +kernel
private theorem block191 : (List.range 256).all (fun j => valid (191*256+j)) = true := by decide +kernel
private theorem block192 : (List.range 256).all (fun j => valid (192*256+j)) = true := by decide +kernel
private theorem block193 : (List.range 256).all (fun j => valid (193*256+j)) = true := by decide +kernel
private theorem block194 : (List.range 256).all (fun j => valid (194*256+j)) = true := by decide +kernel
private theorem block195 : (List.range 256).all (fun j => valid (195*256+j)) = true := by decide +kernel
private theorem block196 : (List.range 256).all (fun j => valid (196*256+j)) = true := by decide +kernel
private theorem block197 : (List.range 256).all (fun j => valid (197*256+j)) = true := by decide +kernel
private theorem block198 : (List.range 256).all (fun j => valid (198*256+j)) = true := by decide +kernel
private theorem block199 : (List.range 256).all (fun j => valid (199*256+j)) = true := by decide +kernel
private theorem block200 : (List.range 256).all (fun j => valid (200*256+j)) = true := by decide +kernel
private theorem block201 : (List.range 256).all (fun j => valid (201*256+j)) = true := by decide +kernel
private theorem block202 : (List.range 256).all (fun j => valid (202*256+j)) = true := by decide +kernel
private theorem block203 : (List.range 256).all (fun j => valid (203*256+j)) = true := by decide +kernel
private theorem block204 : (List.range 256).all (fun j => valid (204*256+j)) = true := by decide +kernel
private theorem block205 : (List.range 256).all (fun j => valid (205*256+j)) = true := by decide +kernel
private theorem block206 : (List.range 256).all (fun j => valid (206*256+j)) = true := by decide +kernel
private theorem block207 : (List.range 256).all (fun j => valid (207*256+j)) = true := by decide +kernel
private theorem block208 : (List.range 256).all (fun j => valid (208*256+j)) = true := by decide +kernel
private theorem block209 : (List.range 256).all (fun j => valid (209*256+j)) = true := by decide +kernel
private theorem block210 : (List.range 256).all (fun j => valid (210*256+j)) = true := by decide +kernel
private theorem block211 : (List.range 256).all (fun j => valid (211*256+j)) = true := by decide +kernel
private theorem block212 : (List.range 256).all (fun j => valid (212*256+j)) = true := by decide +kernel
private theorem block213 : (List.range 256).all (fun j => valid (213*256+j)) = true := by decide +kernel
private theorem block214 : (List.range 256).all (fun j => valid (214*256+j)) = true := by decide +kernel
private theorem block215 : (List.range 256).all (fun j => valid (215*256+j)) = true := by decide +kernel
private theorem block216 : (List.range 256).all (fun j => valid (216*256+j)) = true := by decide +kernel
private theorem block217 : (List.range 256).all (fun j => valid (217*256+j)) = true := by decide +kernel
private theorem block218 : (List.range 256).all (fun j => valid (218*256+j)) = true := by decide +kernel
private theorem block219 : (List.range 256).all (fun j => valid (219*256+j)) = true := by decide +kernel
private theorem block220 : (List.range 256).all (fun j => valid (220*256+j)) = true := by decide +kernel
private theorem block221 : (List.range 256).all (fun j => valid (221*256+j)) = true := by decide +kernel
private theorem block222 : (List.range 256).all (fun j => valid (222*256+j)) = true := by decide +kernel
private theorem block223 : (List.range 256).all (fun j => valid (223*256+j)) = true := by decide +kernel
private theorem block224 : (List.range 256).all (fun j => valid (224*256+j)) = true := by decide +kernel
private theorem block225 : (List.range 256).all (fun j => valid (225*256+j)) = true := by decide +kernel
private theorem block226 : (List.range 256).all (fun j => valid (226*256+j)) = true := by decide +kernel
private theorem block227 : (List.range 256).all (fun j => valid (227*256+j)) = true := by decide +kernel
private theorem block228 : (List.range 256).all (fun j => valid (228*256+j)) = true := by decide +kernel
private theorem block229 : (List.range 256).all (fun j => valid (229*256+j)) = true := by decide +kernel
private theorem block230 : (List.range 256).all (fun j => valid (230*256+j)) = true := by decide +kernel
private theorem block231 : (List.range 256).all (fun j => valid (231*256+j)) = true := by decide +kernel
private theorem block232 : (List.range 256).all (fun j => valid (232*256+j)) = true := by decide +kernel
private theorem block233 : (List.range 256).all (fun j => valid (233*256+j)) = true := by decide +kernel
private theorem block234 : (List.range 256).all (fun j => valid (234*256+j)) = true := by decide +kernel
private theorem block235 : (List.range 256).all (fun j => valid (235*256+j)) = true := by decide +kernel
private theorem block236 : (List.range 256).all (fun j => valid (236*256+j)) = true := by decide +kernel
private theorem block237 : (List.range 256).all (fun j => valid (237*256+j)) = true := by decide +kernel
private theorem block238 : (List.range 256).all (fun j => valid (238*256+j)) = true := by decide +kernel
private theorem block239 : (List.range 256).all (fun j => valid (239*256+j)) = true := by decide +kernel
private theorem block240 : (List.range 256).all (fun j => valid (240*256+j)) = true := by decide +kernel
private theorem block241 : (List.range 256).all (fun j => valid (241*256+j)) = true := by decide +kernel
private theorem block242 : (List.range 256).all (fun j => valid (242*256+j)) = true := by decide +kernel
private theorem block243 : (List.range 256).all (fun j => valid (243*256+j)) = true := by decide +kernel
private theorem block244 : (List.range 256).all (fun j => valid (244*256+j)) = true := by decide +kernel
private theorem block245 : (List.range 256).all (fun j => valid (245*256+j)) = true := by decide +kernel
private theorem block246 : (List.range 256).all (fun j => valid (246*256+j)) = true := by decide +kernel
private theorem block247 : (List.range 256).all (fun j => valid (247*256+j)) = true := by decide +kernel
private theorem block248 : (List.range 256).all (fun j => valid (248*256+j)) = true := by decide +kernel
private theorem block249 : (List.range 256).all (fun j => valid (249*256+j)) = true := by decide +kernel
private theorem block250 : (List.range 256).all (fun j => valid (250*256+j)) = true := by decide +kernel
private theorem block251 : (List.range 256).all (fun j => valid (251*256+j)) = true := by decide +kernel
private theorem block252 : (List.range 256).all (fun j => valid (252*256+j)) = true := by decide +kernel
private theorem block253 : (List.range 256).all (fun j => valid (253*256+j)) = true := by decide +kernel
private theorem block254 : (List.range 256).all (fun j => valid (254*256+j)) = true := by decide +kernel
private theorem block255 : (List.range 256).all (fun j => valid (255*256+j)) = true := by decide +kernel
private theorem block_ok (q : ℕ) (hq : q<256) :
    (List.range 256).all (fun j => valid (q*256+j))=true := by
  match q with
  | 0 => exact block0
  | 1 => exact block1
  | 2 => exact block2
  | 3 => exact block3
  | 4 => exact block4
  | 5 => exact block5
  | 6 => exact block6
  | 7 => exact block7
  | 8 => exact block8
  | 9 => exact block9
  | 10 => exact block10
  | 11 => exact block11
  | 12 => exact block12
  | 13 => exact block13
  | 14 => exact block14
  | 15 => exact block15
  | 16 => exact block16
  | 17 => exact block17
  | 18 => exact block18
  | 19 => exact block19
  | 20 => exact block20
  | 21 => exact block21
  | 22 => exact block22
  | 23 => exact block23
  | 24 => exact block24
  | 25 => exact block25
  | 26 => exact block26
  | 27 => exact block27
  | 28 => exact block28
  | 29 => exact block29
  | 30 => exact block30
  | 31 => exact block31
  | 32 => exact block32
  | 33 => exact block33
  | 34 => exact block34
  | 35 => exact block35
  | 36 => exact block36
  | 37 => exact block37
  | 38 => exact block38
  | 39 => exact block39
  | 40 => exact block40
  | 41 => exact block41
  | 42 => exact block42
  | 43 => exact block43
  | 44 => exact block44
  | 45 => exact block45
  | 46 => exact block46
  | 47 => exact block47
  | 48 => exact block48
  | 49 => exact block49
  | 50 => exact block50
  | 51 => exact block51
  | 52 => exact block52
  | 53 => exact block53
  | 54 => exact block54
  | 55 => exact block55
  | 56 => exact block56
  | 57 => exact block57
  | 58 => exact block58
  | 59 => exact block59
  | 60 => exact block60
  | 61 => exact block61
  | 62 => exact block62
  | 63 => exact block63
  | 64 => exact block64
  | 65 => exact block65
  | 66 => exact block66
  | 67 => exact block67
  | 68 => exact block68
  | 69 => exact block69
  | 70 => exact block70
  | 71 => exact block71
  | 72 => exact block72
  | 73 => exact block73
  | 74 => exact block74
  | 75 => exact block75
  | 76 => exact block76
  | 77 => exact block77
  | 78 => exact block78
  | 79 => exact block79
  | 80 => exact block80
  | 81 => exact block81
  | 82 => exact block82
  | 83 => exact block83
  | 84 => exact block84
  | 85 => exact block85
  | 86 => exact block86
  | 87 => exact block87
  | 88 => exact block88
  | 89 => exact block89
  | 90 => exact block90
  | 91 => exact block91
  | 92 => exact block92
  | 93 => exact block93
  | 94 => exact block94
  | 95 => exact block95
  | 96 => exact block96
  | 97 => exact block97
  | 98 => exact block98
  | 99 => exact block99
  | 100 => exact block100
  | 101 => exact block101
  | 102 => exact block102
  | 103 => exact block103
  | 104 => exact block104
  | 105 => exact block105
  | 106 => exact block106
  | 107 => exact block107
  | 108 => exact block108
  | 109 => exact block109
  | 110 => exact block110
  | 111 => exact block111
  | 112 => exact block112
  | 113 => exact block113
  | 114 => exact block114
  | 115 => exact block115
  | 116 => exact block116
  | 117 => exact block117
  | 118 => exact block118
  | 119 => exact block119
  | 120 => exact block120
  | 121 => exact block121
  | 122 => exact block122
  | 123 => exact block123
  | 124 => exact block124
  | 125 => exact block125
  | 126 => exact block126
  | 127 => exact block127
  | 128 => exact block128
  | 129 => exact block129
  | 130 => exact block130
  | 131 => exact block131
  | 132 => exact block132
  | 133 => exact block133
  | 134 => exact block134
  | 135 => exact block135
  | 136 => exact block136
  | 137 => exact block137
  | 138 => exact block138
  | 139 => exact block139
  | 140 => exact block140
  | 141 => exact block141
  | 142 => exact block142
  | 143 => exact block143
  | 144 => exact block144
  | 145 => exact block145
  | 146 => exact block146
  | 147 => exact block147
  | 148 => exact block148
  | 149 => exact block149
  | 150 => exact block150
  | 151 => exact block151
  | 152 => exact block152
  | 153 => exact block153
  | 154 => exact block154
  | 155 => exact block155
  | 156 => exact block156
  | 157 => exact block157
  | 158 => exact block158
  | 159 => exact block159
  | 160 => exact block160
  | 161 => exact block161
  | 162 => exact block162
  | 163 => exact block163
  | 164 => exact block164
  | 165 => exact block165
  | 166 => exact block166
  | 167 => exact block167
  | 168 => exact block168
  | 169 => exact block169
  | 170 => exact block170
  | 171 => exact block171
  | 172 => exact block172
  | 173 => exact block173
  | 174 => exact block174
  | 175 => exact block175
  | 176 => exact block176
  | 177 => exact block177
  | 178 => exact block178
  | 179 => exact block179
  | 180 => exact block180
  | 181 => exact block181
  | 182 => exact block182
  | 183 => exact block183
  | 184 => exact block184
  | 185 => exact block185
  | 186 => exact block186
  | 187 => exact block187
  | 188 => exact block188
  | 189 => exact block189
  | 190 => exact block190
  | 191 => exact block191
  | 192 => exact block192
  | 193 => exact block193
  | 194 => exact block194
  | 195 => exact block195
  | 196 => exact block196
  | 197 => exact block197
  | 198 => exact block198
  | 199 => exact block199
  | 200 => exact block200
  | 201 => exact block201
  | 202 => exact block202
  | 203 => exact block203
  | 204 => exact block204
  | 205 => exact block205
  | 206 => exact block206
  | 207 => exact block207
  | 208 => exact block208
  | 209 => exact block209
  | 210 => exact block210
  | 211 => exact block211
  | 212 => exact block212
  | 213 => exact block213
  | 214 => exact block214
  | 215 => exact block215
  | 216 => exact block216
  | 217 => exact block217
  | 218 => exact block218
  | 219 => exact block219
  | 220 => exact block220
  | 221 => exact block221
  | 222 => exact block222
  | 223 => exact block223
  | 224 => exact block224
  | 225 => exact block225
  | 226 => exact block226
  | 227 => exact block227
  | 228 => exact block228
  | 229 => exact block229
  | 230 => exact block230
  | 231 => exact block231
  | 232 => exact block232
  | 233 => exact block233
  | 234 => exact block234
  | 235 => exact block235
  | 236 => exact block236
  | 237 => exact block237
  | 238 => exact block238
  | 239 => exact block239
  | 240 => exact block240
  | 241 => exact block241
  | 242 => exact block242
  | 243 => exact block243
  | 244 => exact block244
  | 245 => exact block245
  | 246 => exact block246
  | 247 => exact block247
  | 248 => exact block248
  | 249 => exact block249
  | 250 => exact block250
  | 251 => exact block251
  | 252 => exact block252
  | 253 => exact block253
  | 254 => exact block254
  | 255 => exact block255
  | q+256 => omega

/-- All four-point complement traces satisfy the weighted fiber inequality. -/
theorem four_point_balance (n : ℕ) (hn : n < 65536) (h0 : n.testBit 0=true)
    (hc : closed n=true) : balanced n=true := by
  have h := List.all_eq_true.mp (block_ok (n/256) (by omega)) (n%256)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : n/256*256+n%256=n := by omega
  simpa only [eq,valid,h0,hc,Bool.not_true,Bool.false_or] using h

end OMA.PhanFour

namespace OMA.PhanTransfer
open Finset

variable {α : Type*} [DecidableEq α]

/-- Transpose the member–monomial incidence matrix. This identity is also used
in the official ancestor's proof of `coordinate_of_extension_counts`. -/
private theorem transpose_layer {U : Finset α} (S : Finset (Finset α))
    (f : Finset α → Finset α) (hf : ∀ A ∈ S, f A ⊆ U) (m : ℕ) (c : Finset α → ℝ) :
    (∑ A ∈ S, ∑ B ∈ (f A).powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, ((S.filter (fun A => B ⊆ f A)).card : ℝ) * c B := by
  classical
  calc
    _ = ∑ A ∈ S, ∑ B ∈ U.powersetCard m, if B ⊆ f A then c B else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter]
      congr 1
      ext B
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun ⟨h,hm⟩ => ⟨⟨h.trans (hf A hA),hm⟩,h⟩, fun ⟨⟨_,hm⟩,h⟩ => ⟨h,hm⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro B _
      rw [← sum_filter]
      simp

def balance (F : Finset (Finset α)) (B : Finset α) (k : α) : ℤ :=
  ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)

theorem point_excess {U : Finset α} (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) (k : α) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
    ∑ B ∈ U.powersetCard m, c B * (if k ∈ B then 0 else (balance F B k : ℝ)) := by
  classical
  rw [transpose_layer (F.filter (k ∈ ·)) (fun A => A.erase k)
        (fun A hA => (erase_subset k A).trans (hsub A (mem_filter.mp hA).1)) m c,
      transpose_layer (F.filter (k ∉ ·)) (fun A => A)
        (fun A hA => hsub A (mem_filter.mp hA).1) m c,← sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  by_cases hk : k ∈ B
  · have hl : ((F.filter (k ∈ ·)).filter fun A => B ⊆ A.erase k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha => notMem_erase k A ((mem_filter.mp ha).2 hk)
    have hr : ((F.filter (k ∉ ·)).filter fun A => B ⊆ A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha =>
        (mem_filter.mp (mem_filter.mp ha).1).2 ((mem_filter.mp ha).2 hk)
    simp [hl,hr,hk]
  · have cnt := card_filter_add_card_filter_not (s := F.filter (B ⊆ ·)) (fun A => k ∈ A)
    simp only [filter_filter] at cnt
    have ce : (((F.filter (fun A => B ⊆ A ∧ k ∈ A)).card : ℝ) +
                ((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℝ)) =
                ((F.filter (B ⊆ ·)).card : ℝ) := by exact_mod_cast cnt
    simp only [filter_filter,subset_erase,hk,not_false_eq_true,and_true,
      if_false,balance,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    simp only [and_comm (a := k ∈ _) (b := B ⊆ _),and_comm (a := k ∉ _) (b := B ⊆ _)]
    rw [← ce]
    ring

/-- A positive coordinate weight vector valid on every m-set gives one coordinate
for each nonnegative choice of layer coefficients. -/
theorem weighted_transfer {U : Finset α} (hu : U.Nonempty)
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∀ k ∈ U, 0 < w k)
    (hscore : ∀ B ∈ U.powersetCard m, 0 ≤ ∑ k ∈ U \ B, (w k : ℤ)*balance F B k)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  by_contra! neg
  have bad : ∀ k ∈ U,
      (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) < 0 := by
    intro k hk
    rw [← mul_sum,← point_excess F hsub]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hw k hk) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg bad hu
  rw [sum_comm] at hneg
  refine (not_lt_of_ge (sum_nonneg fun B hB => ?_)) hneg
  have eq : (∑ k ∈ U, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) =
       c B * (∑ k ∈ U \ B, (w k : ℝ)*(balance F B k:ℝ)) := by
    rw [mul_sum,sdiff_eq_filter, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : k ∈ B
    · simp [h]
    · simp [h]; ring
  rw [eq]
  apply mul_nonneg (hc B)
  exact_mod_cast hscore B hB

end OMA.PhanTransfer

namespace OMA.PhanSupport
open Finset

variable {α : Type*} [DecidableEq α]

def column (D : Finset (Finset α)) (i : α) := D.filter (i ∈ ·)

def hull (U : Finset α) (D : Finset (Finset α)) (i : α) :=
  U.filter (fun j => column D i ⊆ column D j)

def twins (U : Finset α) (D : Finset (Finset α)) (i : α) :=
  U.filter (fun j => column D i = column D j)

def supportWeight (U : Finset α) (D : Finset (Finset α)) (i : α) : ℕ :=
  if (column D i).Nonempty ∧
      (4 ≤ (hull U D i).card ∨ (2 ≤ (hull U D i).card ∧ (twins U D i).card = 1))
  then 3 else 1

def trace (D : Finset (Finset α)) (C : Finset α) := D.filter (· ⊆ C)

def score (D : Finset (Finset α)) (i : α) : ℤ :=
  (D.card : ℤ) - 2*((column D i).card : ℤ)

theorem weight_values (U : Finset α) (D : Finset (Finset α)) (i : α) :
    supportWeight U D i = 1 ∨ supportWeight U D i = 3 := by
  unfold supportWeight; split <;> simp

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset

def subsetMask (j : Fin 16) : Finset (Fin 4) := univ.filter (fun i => j.val.testBit i.val)
def decodeFamily (n : ℕ) : Finset (Finset (Fin 4)) :=
  (univ.filter (fun j : Fin 16 => n.testBit j.val)).image subsetMask

theorem family_encodable (D : Finset (Finset (Fin 4))) : ∃ n<65536, decodeFamily n=D := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0,by decide,by decide⟩
  | insert x s _ ih =>
    obtain ⟨n,hn,e⟩ := ih
    have subset_repr : ∀ S : Finset (Fin 4), ∃ j : Fin 16, subsetMask j=S := by decide +kernel
    obtain ⟨j,rfl⟩ := subset_repr x
    refine ⟨n ||| 2^j.val,Nat.or_lt_two_pow (n:=16) hn (Nat.pow_lt_pow_right (by decide) j.isLt),?_⟩
    rw [← e]
    ext y
    simp only [decodeFamily,Finset.mem_insert,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
      true_and,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨k,ha|ha,hk⟩
      · exact Or.inr ⟨k,ha,hk⟩
      · exact Or.inl (hk.symm.trans (congrArg subsetMask (Fin.ext ha.symm)))
    · rintro (rfl|⟨k,hk,he⟩)
      · exact ⟨j,Or.inr rfl,rfl⟩
      · exact ⟨k,Or.inl hk,he⟩

def intrinsicValid (n : ℕ) : Bool :=
  let D:=decodeFamily n
  if ∅∈D ∧ (∀ A∈D, ∀ B∈D, A∩B∈D) then
    decide (0 ≤ ∑ i : Fin 4, (supportWeight univ D i : ℤ)*score D i)
  else true

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanFour

theorem mask_injective : Function.Injective subsetMask := by decide +kernel

theorem mem_decoded (n : ℕ) (j : Fin 16) :
    subsetMask j ∈ decodeFamily n ↔ n.testBit j.val = true := by
  simp [decodeFamily,mask_injective.eq_iff]

theorem mask_coordinate (j : Fin 16) (i : Fin 4) :
    i ∈ subsetMask j ↔ j.val.testBit i.val = true := by simp [subsetMask]

theorem coordinate_mask (i : Fin 4) (j : Fin 16) :
    ([43690,52428,61680,65280][i.val]!).testBit j.val = j.val.testBit i.val := by
  revert i j; decide +kernel

theorem decoded_column (n : ℕ) (i : Fin 4) :
    column (decodeFamily n) i = decodeFamily (support n i.val) := by
  have repr : ∀ S : Finset (Fin 4), ∃ j : Fin 16, subsetMask j = S := by decide +kernel
  ext S
  obtain ⟨j,rfl⟩ := repr S
  simp only [column,mem_filter,mem_decoded,support,Nat.testBit_and,Bool.and_eq_true,coordinate_mask,mask_coordinate]

theorem decoded_and (b c : ℕ) :
    decodeFamily (b &&& c) = decodeFamily b ∩ decodeFamily c := by
  have repr : ∀ S : Finset (Fin 4), ∃ j : Fin 16, subsetMask j = S := by decide +kernel
  ext S
  obtain ⟨j,rfl⟩ := repr S
  simp [mem_decoded,Nat.testBit_and]

theorem bounded_decoding_injective {b c : ℕ} (hb : b<65536) (hc : c<65536) :
    decodeFamily b = decodeFamily c ↔ b=c := by
  refine ⟨fun e => Nat.eq_of_testBit_eq fun j => ?_,congrArg _⟩
  by_cases h : j<16
  · have eq := Finset.ext_iff.mp e (subsetMask ⟨j,h⟩)
    simp only [mem_decoded] at eq
    exact Bool.eq_iff_iff.mpr eq
  have big : 65536 ≤ 2^j := Nat.pow_le_pow_right (n:=2) (by decide) (show 16≤j by omega)
  simp [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (hb.trans_le big),Nat.div_eq_of_lt (hc.trans_le big)]

theorem decoded_subset {b c : ℕ} (hb : b<65536) :
    decodeFamily b ⊆ decodeFamily c ↔ b &&& c = b := by
  rw [← inter_eq_left,←decoded_and,bounded_decoding_injective _ hb]
  exact Nat.lt_of_le_of_lt Nat.and_le_left hb

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanFour

theorem decoded_closed (n : ℕ) (h : ∀ A∈decodeFamily n, ∀ B∈decodeFamily n, A∩B∈decodeFamily n) :
    closed n = true := by
  have implies (i j k : ℕ) (hi : i<16) (hj : j<16) (hk : k<16)
      (hmask : subsetMask ⟨i,hi⟩ ∩ subsetMask ⟨j,hj⟩ = subsetMask ⟨k,hk⟩) :
      !n.testBit i || !n.testBit j || n.testBit k := by
    by_cases a : n.testBit i = true
    · by_cases b : n.testBit j = true
      · have row := h _ ((mem_decoded _ ⟨i,hi⟩).mpr a) _ ((mem_decoded _ ⟨j,hj⟩).mpr b)
        rw [hmask] at row
        simp [a,b,(mem_decoded _ ⟨k,hk⟩).mp row]
      · simp [b]
    · simp [a]
  unfold closed
  simp only [Bool.and_eq_true]
  repeat' apply And.intro
  all_goals exact implies _ _ _ (by decide) (by decide) (by decide) (by decide)

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanFour

private def bitCount (n i : ℕ) : ℕ := if n.testBit i then 1 else 0

private lemma digit_sum (n k : ℕ) : card16 ((n / 2^k)%16) =
    bitCount n k + bitCount n (k+1) + bitCount n (k+2) + bitCount n (k+3) := by
  have digit : ∀ u : Fin 16, card16 u.val =
      bitCount u 0 + bitCount u 1 + bitCount u 2 + bitCount u 3 := by decide +kernel
  have b (i : ℕ) (hi : i<4) : bitCount ((n / 2^k)%16) i = bitCount n (k+i) := by
    change (if (((n / 2^k)%2^4).testBit i) then _ else _) = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
      ←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
    rfl
  rw [digit ⟨_,Nat.mod_lt _ (by decide)⟩]
  simp only [b 0 (by decide),b 1 (by decide),b 2 (by decide),b 3 (by decide),Nat.add_zero]

private lemma split_card16 (n : ℕ) : card16 n =
    card16 (n%16) + card16 (n/16%16) + card16 (n/256%16) + card16 (n/4096%16) := by
  have lt (a : ℕ) : a%16 < 16 := Nat.mod_lt _ (by decide)
  have d1 (a : ℕ) : a%16 /16=0 := Nat.div_eq_of_lt (lt _)
  have d2 (a : ℕ) : a%16 /256=0 := Nat.div_eq_of_lt (by have := lt a; omega)
  have d3 (a : ℕ) : a%16 /4096=0 := Nat.div_eq_of_lt (by have := lt a; omega)
  simp only [card16,Nat.mod_mod,d1,d2,d3]
  rfl

theorem decoded_card (n : ℕ) : (decodeFamily n).card = card16 n := by
  rw [decodeFamily,card_image_of_injective _ mask_injective]
  have unroll (a : ℕ → ℕ) : (∑ j : Fin 16, a j.val) =
      a 0+a 1+a 2+a 3+(a 4+a 5+a 6+a 7)+(a 8+a 9+a 10+a 11)+(a 12+a 13+a 14+a 15) := by
    simp [Fin.sum_univ_succ,add_assoc]
  have eq : (univ.filter (fun j : Fin 16 => n.testBit j.val)).card =
      ∑ j : Fin 16, bitCount n j.val := by simp [bitCount]
  rw [eq,unroll,split_card16]
  have a := digit_sum n 0
  have b := digit_sum n 4
  have c := digit_sum n 8
  have d := digit_sum n 12
  simp only [pow_zero,Nat.div_one] at a
  norm_num1 at a b c d
  rw [a,b,c,d]

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]
variable {D : Finset (Finset α)} {C U : Finset α} {i j : α}

/-- Intersecting an arbitrary global row with a local witness tests every column implication locally. -/
theorem local_inclusion (closed : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D)
    (hi : (column (trace D C) i).Nonempty) :
    column (trace D C) i ⊆ column (trace D C) j ↔ column D i ⊆ column D j := by
  obtain ⟨S,hS⟩ := hi
  obtain ⟨hS₁,hSi⟩ := mem_filter.mp hS
  obtain ⟨hSD,hSC⟩ := mem_filter.mp hS₁
  constructor
  · intro sub A hA
    obtain ⟨hAD,hAi⟩ := mem_filter.mp hA
    have localRow : A ∩ S ∈ trace D C := mem_filter.mpr ⟨closed A hAD S hSD,
      fun _ hx => hSC (mem_inter.mp hx).2⟩
    have hit := sub (mem_filter.mpr ⟨localRow,mem_inter.mpr ⟨hAi,hSi⟩⟩)
    exact mem_filter.mpr ⟨hAD,(mem_inter.mp (mem_filter.mp hit).2).1⟩
  · intro sub A hA
    obtain ⟨hA₁,hAi⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hA₁,(mem_filter.mp (sub (mem_filter.mpr
      ⟨(mem_filter.mp hA₁).1,hAi⟩))).2⟩

theorem local_twin (closed : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D)
    (hi : (column (trace D C) i).Nonempty) :
    column (trace D C) i = column (trace D C) j ↔ column D i = column D j := by
  constructor
  · intro h
    exact Subset.antisymm ((local_inclusion closed hi).mp h.subset)
      ((local_inclusion closed (h ▸ hi)).mp h.symm.subset)
  · intro h
    have sub := (local_inclusion (j:=j) closed hi).mpr h.subset
    exact Subset.antisymm sub ((local_inclusion closed (hi.mono sub)).mpr h.symm.subset)

theorem local_hull_subset (hi : (column (trace D C) i).Nonempty)
    (sub : column (trace D C) i ⊆ column (trace D C) j) : j ∈ C := by
  obtain ⟨S,hS⟩ := hi
  have hj := mem_filter.mp (sub hS)
  exact (mem_filter.mp hj.1).2 hj.2

theorem weight_restrict (closed : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D)
    (hCU : C ⊆ U) (hi : (column (trace D C) i).Nonempty) :
    supportWeight C (trace D C) i = supportWeight U D i := by
  have supp : (column D i).Nonempty := by
    obtain ⟨A,hA⟩ := hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hA
    exact ⟨A,mem_filter.mpr ⟨(mem_filter.mp h₁).1,h₂⟩⟩
  have hullEq : hull C (trace D C) i = hull U D i := by
    ext j
    simp only [hull,mem_filter]
    constructor
    · exact fun h => ⟨hCU h.1,(local_inclusion closed hi).mp h.2⟩
    · intro h
      have sub := (local_inclusion closed hi).mpr h.2
      exact ⟨local_hull_subset hi sub,sub⟩
  have twinEq : twins C (trace D C) i = twins U D i := by
    ext j
    simp only [twins,mem_filter]
    constructor
    · exact fun h => ⟨hCU h.1,(local_twin closed hi).mp h.2⟩
    · intro h
      have eq := (local_twin closed hi).mpr h.2
      exact ⟨local_hull_subset hi eq.subset,eq⟩
  simp [supportWeight,hi,supp,hullEq,twinEq]

/-- A locally unsupported column has positive balance; replacing its local weight by any
global weight from the rule can only increase its term. -/
theorem lift_score (closed : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D) (hCU : C ⊆ U)
    (good : 0 ≤ ∑ i ∈ C, (supportWeight C (trace D C) i : ℤ)*score (trace D C) i) :
    0 ≤ ∑ i ∈ C, (supportWeight U D i : ℤ)*score (trace D C) i := by
  refine good.trans (sum_le_sum (fun i _ => ?_))
  by_cases hi : (column (trace D C) i).Nonempty
  · rw [weight_restrict closed hCU hi]
  have zero := not_nonempty_iff_eq_empty.mp hi
  have localOne : supportWeight C (trace D C) i = 1 := by simp [supportWeight,hi]
  rw [localOne]
  rcases weight_values U D i with h | h
  · rw [h]
  · simp [h,score,zero]
    omega

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma column_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    column (D.map (mapEmbedding f).toEmbedding) (f i) =
    (column D i).map (mapEmbedding f).toEmbedding := by
  simp [column, filter_map, Function.comp_def]

lemma weight_map (f : α ↪ β) (U : Finset α) (D : Finset (Finset α)) (i : α) :
    supportWeight (U.map f) (D.map (mapEmbedding f).toEmbedding) (f i) =
    supportWeight U D i := by
  simp [supportWeight,hull,twins,column_map,filter_map,map_subset_map]
  congr! 8

lemma score_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    score (D.map (mapEmbedding f).toEmbedding) (f i) = score D i := by
  simp [score,column_map]

/-- Lift the finite four-point theorem to every four-point trace of a meet-closed family. -/
theorem four_window
    (four : ∀ L : Finset (Finset (Fin 4)), ∅ ∈ L →
      (∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) →
      0 ≤ ∑ i : Fin 4, (supportWeight univ L i : ℤ)*score L i)
    (U : Finset α) (D : Finset (Finset α)) (empty : ∅ ∈ D)
    (closed : ∀ A ∈ D, ∀ B ∈ D, A ∩ B ∈ D)
    (C : Finset α) (sub : C ⊆ U) (size : C.card = 4) :
    0 ≤ ∑ i ∈ C, (supportWeight U D i : ℤ)*score (trace D C) i := by
  classical
  apply lift_score closed sub
  let e : Fin 4 ≃ C := Fintype.equivOfCardEq (by simp [size])
  let f : Fin 4 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have vals : (univ:Finset (Fin 4)).map f = C := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
  let L := (univ : Finset (Fin 4)).powerset.filter (fun A => A.map f ∈ trace D C)
  have lm (A : Finset (Fin 4)) : A ∈ L ↔ A.map f ∈ trace D C := by
    simp [L]
  have same : L.map (mapEmbedding f).toEmbedding = trace D C := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_map.mp ha
      exact (lm B).mp hB
    · intro ha
      have subC := (mem_filter.mp ha).2
      let B := (univ : Finset (Fin 4)).filter (fun i => f i ∈ A)
      have eq : B.map f = A := by
        ext a
        constructor
        · intro h
          obtain ⟨i,hi,rfl⟩ := mem_map.mp h
          exact (mem_filter.mp hi).2
        · intro h
          have ac : a ∈ (univ : Finset (Fin 4)).map f := vals ▸ subC h
          obtain ⟨i,_,rfl⟩ := mem_map.mp ac
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      exact mem_map.mpr ⟨B,(lm B).mpr (eq ▸ ha),eq⟩
  have zero : ∅ ∈ L := (lm _).mpr (by simpa [trace] using empty)
  have inter (A) (hA : A ∈ L) (B) (hB : B ∈ L) : A ∩ B ∈ L := by
    have ha := mem_filter.mp ((lm A).mp hA)
    have hb := mem_filter.mp ((lm B).mp hB)
    apply (lm _).mpr
    rw [map_inter]
    exact mem_filter.mpr ⟨closed _ ha.1 _ hb.1,fun _ h => ha.2 (mem_inter.mp h).1⟩
  rw [←same,←vals,sum_map]
  simpa only [weight_map,score_map] using four L zero inter

end OMA.PhanSupport

/-! Fiber balances under relative complementation of a union-closed family. -/
namespace OMA.PhanSupport
open Finset

variable {α : Type*} [DecidableEq α]

def complementFamily (U : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.image (fun A => U \ A)

theorem complement_empty {U : Finset α} {F : Finset (Finset α)} (hU : U ∈ F) :
    ∅ ∈ complementFamily U F := mem_image.mpr ⟨U,hU,by simp⟩

theorem complement_closed {U : Finset α} {F : Finset (Finset α)}
    (union : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ complementFamily U F, ∀ B ∈ complementFamily U F, A ∩ B ∈ complementFamily U F := by
  intro A ha B hb
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨X∪Y,union _ hX _ hY,sdiff_union_distrib _ _ _⟩

private theorem reverse_subset {U B A : Finset α} (hb : B ⊆ U) :
    U \ A ⊆ U \ B ↔ B ⊆ A := by
  constructor
  · intro h x hx
    by_contra n
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hb hx,n⟩))).2 hx
  · intro h x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu,fun hx => hn (h hx)⟩

private theorem comp_card (U : Finset α) (S : Finset (Finset α))
    (hs : ∀ A ∈ S, A ⊆ U) : (complementFamily U S).card = S.card := by
  apply card_image_of_injOn
  intro A ha B hb h
  have eq := congrArg (fun X : Finset α => U \ X) h
  simpa [sdiff_sdiff_eq_sdiff_union (hs A ha),sdiff_sdiff_eq_sdiff_union (hs B hb)] using eq

private theorem trace_complement {U B : Finset α} {F : Finset (Finset α)} (hb : B ⊆ U) :
    trace (complementFamily U F) (U \ B) = complementFamily U (F.filter (B ⊆ ·)) := by
  ext Y
  simp only [trace,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(reverse_subset hb).mp hY⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,(reverse_subset hb).mpr hY⟩

private theorem column_complement {U : Finset α} {F : Finset (Finset α)} {i : α} (hi : i∈U) :
    column (complementFamily U F) i = complementFamily U (F.filter (i ∉ ·)) := by
  ext Y
  simp only [column,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(mem_sdiff.mp hY).2⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,mem_sdiff.mpr ⟨hi,hY⟩⟩

theorem complement_score {U B : Finset α} {F : Finset (Finset α)} {i : α}
    (hsub : ∀ A ∈ F, A ⊆ U) (hB : B ⊆ U) (hi : i ∈ U) :
    score (trace (complementFamily U F) (U \ B)) i = OMA.PhanTransfer.balance F B i := by
  rw [score,trace_complement hB,column_complement hi]
  have h₁ : ∀ A ∈ F.filter (B ⊆ ·), A ⊆ U := fun A h => hsub A (mem_filter.mp h).1
  rw [comp_card U _ h₁,comp_card U _ (fun A h => h₁ A (mem_filter.mp h).1)]
  simp [OMA.PhanTransfer.balance,filter_filter]

/-- The same weights work for every codimension-four fiber of the original family. -/
theorem weights_four
    (four : ∀ L : Finset (Finset (Fin 4)), ∅ ∈ L →
      (∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L) →
      0 ≤ ∑ i : Fin 4, (supportWeight univ L i : ℤ)*score L i)
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (hsub : ∀ A∈F,A⊆U)
    (union : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (m : ℕ) (hsize : U.card=m+4) :
    ∃ w : α → ℕ, (∀ i, w i=1 ∨ w i=3) ∧
      ∀ B ∈ U.powersetCard m, 0 ≤ ∑ i ∈ U \ B, (w i : ℤ)*OMA.PhanTransfer.balance F B i := by
  let D := complementFamily U F
  refine ⟨supportWeight U D,weight_values U D,?_⟩
  intro B hB
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hB
  have h₄ : (U \ B).card=4 := by rw [card_sdiff_of_subset sub,hsize,size];omega
  have f := four_window four U D (complement_empty hU) (complement_closed union)
    (U \ B) sdiff_subset h₄
  apply f.trans_eq
  apply sum_congr rfl;intro i hi
  rw [show score (trace D (U \ B)) i = OMA.PhanTransfer.balance F B i from
    complement_score hsub sub (mem_sdiff.mp hi).1]

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanFour

private def rot (i : Fin 4) (t : ℕ) : Fin 4 := ⟨(i.val+t)%4,Nat.mod_lt _ (by decide)⟩


private def rule (i : Fin 4) (p q : Fin 4 → Bool) : Prop := p i=true → q i=true →
    ((4≤(univ.filter (fun j => p j=true)).card ∨
      (2≤(univ.filter (fun j => p j=true)).card ∧
       (univ.filter (fun j => q j=true)).card=1)) ↔
    (((p (rot i 1)=true ∧ p (rot i 2)=true ∧ p (rot i 3)=true)) ∨
      ((q (rot i 1)≠true ∧ q (rot i 2)≠true ∧ q (rot i 3)≠true) ∧
        (p (rot i 1)=true ∨ p (rot i 2)=true ∨ p (rot i 3)=true)))) 
private def vec (a b c d : Bool) (j : Fin 4) : Bool := [a,b,c,d][j.val]!

private theorem table : ∀ (i : Fin 4) (a b c d e f g h : Bool),
    rule i (vec a b c d) (vec e f g h) := by
  unfold rule; decide +kernel

private theorem pattern (i : Fin 4) (p q : Fin 4 → Bool) : rule i p q := by
  have eq (b : Fin 4 → Bool) : vec (b 0) (b 1) (b 2) (b 3)=b := by
    funext j; obtain ⟨j,hj⟩ := j; interval_cases j <;> rfl
  rw [←eq p,←eq q]
  apply table

theorem decoded_weight (n : ℕ) (hn : n<65536) (i : Fin 4) :
    supportWeight univ (decodeFamily n) i =
      weight (support n i.val) (support n ((i.val+1)%4))
        (support n ((i.val+2)%4)) (support n ((i.val+3)%4)) := by
  have bd (j : Fin 4) : support n j.val < 65536 := Nat.lt_of_le_of_lt Nat.and_le_left hn
  have zero : decodeFamily 0=∅ := by decide +kernel
  have alive : (column (decodeFamily n) i).Nonempty ↔ support n i.val≠0 := by
    rw [decoded_column,Finset.nonempty_iff_ne_empty,←zero]
    exact not_congr (bounded_decoding_injective (bd i) (by decide))
  let p (j : Fin 4) := decide (support n i.val &&& support n j.val=support n i.val)
  let q (j : Fin 4) := decide (support n i.val=support n j.val)
  have hu : hull univ (decodeFamily n) i=univ.filter (fun j => p j=true) := by
    ext j;simp [hull,p,decoded_column,decoded_subset (bd i)]
  have tw : twins univ (decodeFamily n) i=univ.filter (fun j => q j=true) := by
    ext j;simp [twins,q,decoded_column,bounded_decoding_injective (bd i) (bd j)]
  have h := pattern i p q (by simp [p]) (by simp [q])
  unfold supportWeight weight
  simp only [alive,hu,tw,h]
  simp only [rot,p,q,decide_eq_true_eq]
  by_cases h : support n i.val=0 <;> simp [h]

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanFour

/-- Interpret a balanced 16-bit trace as the integral inequality on a family of four-point sets. -/
theorem four_from_bit_semantics
    (weightRule : ∀ n : ℕ, n<65536 → ∀ i : Fin 4,
      supportWeight univ (decodeFamily n) i = weight (support n i.val)
        (support n ((i.val+1)%4)) (support n ((i.val+2)%4)) (support n ((i.val+3)%4)))
    (D : Finset (Finset (Fin 4))) (h0 : ∅ ∈ D)
    (inter : ∀ A∈D, ∀ B∈D, A∩B∈D) :
    0 ≤ ∑ i : Fin 4, (supportWeight univ D i : ℤ)*score D i := by
  obtain ⟨n,hn,rfl⟩ := family_encodable D
  have first : n.testBit 0 = true := (mem_decoded _ (0 : Fin 16)).mp (by
    rwa [show subsetMask 0 = ∅ by decide])
  have balancedN := four_point_balance n hn first (decoded_closed n inter)
  let u := weight (support n 0) (support n 1) (support n 2) (support n 3)
  let v := weight (support n 1) (support n 2) (support n 3) (support n 0)
  let w := weight (support n 2) (support n 3) (support n 0) (support n 1)
  let z := weight (support n 3) (support n 0) (support n 1) (support n 2)
  have natBound : 2*(u*card16 (support n 0) + v*card16 (support n 1) +
      w*card16 (support n 2) + z*card16 (support n 3)) ≤ (u+v+w+z)*card16 n :=
    of_decide_eq_true balancedN
  have intBound : 2*((u:ℤ)*card16 (support n 0) + (v:ℤ)*card16 (support n 1) +
      (w:ℤ)*card16 (support n 2) + (z:ℤ)*card16 (support n 3)) ≤
      ((u:ℤ)+v+w+z)*card16 n := by exact_mod_cast natBound
  have expand (f : Fin 4 → ℤ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
    simp [Fin.sum_univ_succ,add_assoc]
  rw [expand]
  simp only [weightRule n hn,score,decoded_column,decoded_card]
  change 0 ≤ (u:ℤ)*((card16 n:ℤ)-2*card16 (support n 0)) +
    (v:ℤ)*((card16 n:ℤ)-2*card16 (support n 1)) +
    (w:ℤ)*((card16 n:ℤ)-2*card16 (support n 2)) +
    (z:ℤ)*((card16 n:ℤ)-2*card16 (support n 3))
  linarith only [intBound]

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset

theorem four_intrinsic_symbolic (D : Finset (Finset (Fin 4))) (h0 : ∅ ∈ D)
    (inter : ∀ A∈D, ∀ B∈D, A∩B∈D) :
    0 ≤ ∑ i : Fin 4, (supportWeight univ D i : ℤ)*score D i :=
  four_from_bit_semantics decoded_weight D h0 inter

/-- A single positive vector, taking only the values 1 and 3, works for every
size-m fiber of a union-closed family on m+4 points. -/
theorem universal_three_weights {α : Type*} [DecidableEq α]
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (hsub : ∀ A∈F,A⊆U)
    (union : ∀ A∈F, ∀ B∈F, A∪B∈F) (m : ℕ) (hsize : U.card=m+4) :
    ∃ w : α → ℕ, (∀ i, w i=1 ∨ w i=3) ∧
      ∀ B ∈ U.powersetCard m, 0 ≤ ∑ i ∈ U \ B, (w i : ℤ)*OMA.PhanTransfer.balance F B i :=
  weights_four four_intrinsic_symbolic U F hU hsub union m hsize

end OMA.PhanSupport
