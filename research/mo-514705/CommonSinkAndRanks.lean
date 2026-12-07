import Mathlib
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
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Common forced coatoms and bounded ranks in the degree-five complement windows of Phan’s union-closed problem. Credits for earlier local bounds appear at their declarations. -/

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

namespace OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]
theorem score_as_sum (D : Finset (Finset α)) (i : α) :
  score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1) := by
  have signed (T : Finset α) : (if i∈T then (-1:ℤ) else 1) = 1 - 2*(if i∈T then 1 else 0) := by
    split <;> decide
  simp_rw [signed]
  rw [sum_sub_distrib,←mul_sum]
  simp [score,column]

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset
open OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

theorem missing_singleton_forces (D : Finset (Finset α)) (U : Finset α) (a : α)
    (size : 1 < U.card) (missing : {a}∉D) (sub : ∀ X∈D, X⊆U)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D) :
    ∃ b∈U, a≠b ∧ ∀ X∈D, a∈X → b∈X := by
  by_cases active : (column D a).Nonempty
  · obtain ⟨S,hS,minimal⟩ := (column D a).exists_min_image Finset.card active
    obtain ⟨sD,aS⟩ := mem_filter.mp hS
    have big : 1 < S.card := by
      by_contra! small
      have same : {a}=S := eq_of_subset_of_card_le (singleton_subset_iff.mpr aS) (by simpa using small)
      exact missing (same ▸ sD)
    obtain ⟨b,bS,ne⟩ := exists_mem_ne big a
    refine ⟨b,sub _ sD bS,ne.symm,fun X xD aX => ?_⟩
    have hXS : S∩X ∈ column D a := mem_filter.mpr ⟨closed _ sD _ xD,mem_inter.mpr ⟨aS,aX⟩⟩
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₂:=X)) (minimal _ hXS)
    exact (mem_inter.mp (eq ▸ bS)).2
  · obtain ⟨b,bU,ne⟩ := exists_mem_ne size a
    exact ⟨b,bU,ne.symm,fun X xD aX => (active ⟨X,mem_filter.mpr ⟨xD,aX⟩⟩).elim⟩

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]

private theorem sum_score (C : Finset α) (D : Finset (Finset α)) (sub : ∀ A∈D,A⊆C) :
    (∑ i ∈ C, score D i)=∑ A∈D, ((C.card:ℤ)-2*(A.card:ℤ)) := by
  have tc (i : α) : ((column D i).card:ℤ) =
      ∑ A∈D, (if i∈A then 1 else 0:ℤ) := by rw [←sum_filter];simp [column]
  have tr (A : Finset α) (hA : A∈D) : (∑ i∈C,(if i∈A then 1 else 0:ℤ)) = (A.card:ℤ) := by
    rw [←sum_filter]
    have eq : C.filter (·∈A)=A := by ext i;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub A hA h,h⟩⟩
    simp [eq]
  simp_rw [score,tc]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_comm (C.card:ℤ)]
  congr 2
  exact sum_congr rfl tr

private theorem five_mass_lift
    (five : ∀ L : Finset (Finset (Fin 5)), ∅ ∈ L → (∀ i : Fin 5, {i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → 0≤∑T∈L,(5-2*(T.card:ℤ)))
    (C : Finset α) (D : Finset (Finset α)) (hC : C.card=5) (sub : ∀ A∈D,A⊆C)
    (bot : ∅∈D) (sing : ∀ i∈C,{i}∈D) (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D) :
    0 ≤ ∑ i∈C, score D i := by
  classical
  let e : Fin 5 ≃ C := Fintype.equivOfCardEq (by simp [hC])
  let f : Fin 5 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have vals : (univ:Finset (Fin 5)).map f = C := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
  let L := (univ : Finset (Fin 5)).powerset.filter (fun A => A.map f ∈ D)
  have lm (A : Finset (Fin 5)) : A∈L ↔ A.map f∈D := by simp [L]
  have same : L.map (mapEmbedding f).toEmbedding=D := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_map.mp ha
      exact (lm B).mp hB
    · intro ha
      let B := (univ : Finset (Fin 5)).filter (fun i => f i ∈ A)
      have eq : B.map f=A := by
        ext a
        constructor
        · intro h
          obtain ⟨i,hi,rfl⟩ := mem_map.mp h
          exact (mem_filter.mp hi).2
        · intro h
          have ac : a∈(univ : Finset (Fin 5)).map f := vals ▸ sub A ha h
          obtain ⟨i,_,rfl⟩ := mem_map.mp ac
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      exact mem_map.mpr ⟨B,(lm B).mpr (eq ▸ ha),eq⟩
  have z : ∅∈L := (lm _).mpr (by simpa using bot)
  have sn (i : Fin 5) : {i}∈L := (lm _).mpr (by simpa using sing (f i) (e i).property)
  have cl (A) (hA : A∈L) (B) (hB : B∈L) : A∩B∈L := by
    apply (lm _).mpr;rw [map_inter];exact closed _ ((lm _).mp hA) _ ((lm _).mp hB)
  rw [sum_score C D sub,hC,←same,sum_map]
  simpa using five L z sn cl

/-- All coatoms force the uniform weight vector to work on every codimension-five fiber. -/
theorem five_coatom_scores
    (five : ∀ L : Finset (Finset (Fin 5)), ∅∈L → (∀ i : Fin 5,{i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → 0≤∑T∈L,(5-2*(T.card:ℤ)))
    (U : Finset α) (F : Finset (Finset α)) (top : U∈F) (sub : ∀ A∈F,A⊆U)
    (union : ∀ A∈F,∀ B∈F,A∪B∈F) (coat : ∀ i∈U,U.erase i∈F)
    (m : ℕ) (hsize : U.card=m+5) :
    ∀ B∈U.powersetCard m,0≤∑i∈U \ B, OMA.PhanTransfer.balance F B i := by
  intro B hB
  obtain ⟨hBU,sz⟩ := mem_powersetCard.mp hB
  let C := U \ B
  let D := trace (complementFamily U F) C
  have hC : C.card=5 := by dsimp [C];rw [card_sdiff_of_subset hBU,hsize,sz];omega
  have db : ∅∈D := mem_filter.mpr ⟨complement_empty top,empty_subset _⟩
  have ds (i) (hi : i∈C) : {i}∈D := by
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨U.erase i,coat i (mem_sdiff.mp hi).1,?_⟩,singleton_subset_iff.mpr hi⟩
    ext j
    simp only [mem_sdiff,mem_erase,mem_singleton]
    by_cases h : j=i
    · subst j;simp [(mem_sdiff.mp hi).1]
    · simp [h]
  have cl (X) (hx : X∈D) (Y) (hy : Y∈D) : X∩Y∈D :=
    mem_filter.mpr ⟨complement_closed union _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1,
      inter_subset_left.trans (mem_filter.mp hx).2⟩
  apply (five_mass_lift five C D hC (fun _ h => (mem_filter.mp h).2) db ds cl).trans_eq
  exact sum_congr rfl (fun _ hi => complement_score sub hBU (mem_sdiff.mp hi).1)

/-- Phan's coordinate inequality for arbitrary nonnegative layer coefficients. -/
theorem five_coatom_coordinate
    (five : ∀ L : Finset (Finset (Fin 5)), ∅∈L → (∀ i : Fin 5,{i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → 0≤∑T∈L,(5-2*(T.card:ℤ)))
    (U : Finset α) (F : Finset (Finset α)) (top : U∈F) (sub : ∀ A∈F,A⊆U)
    (union : ∀ A∈F,∀ B∈F,A∪B∈F) (coat : ∀ i∈U,U.erase i∈F)
    (m : ℕ) (hsize : U.card=m+5) (c : Finset α→ℝ) (hc : ∀ B,0≤c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  apply OMA.PhanTransfer.weighted_transfer (card_pos.mp (by omega)) F sub m
    (fun _ => 1) (by simp) _ c hc
  simpa using five_coatom_scores five U F top sub union coat m hsize

end OMA.PhanSupport

namespace OMA.SevenSinks
open Finset
variable {α : Type*} [DecidableEq α]

theorem swap_mass (U : Finset α) (m : ℕ) (a b j : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀ k,0≤x k) (less : x j≤x b) :
    (∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B), ∏i∈B,x i) ≤
      ∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B), ∏i∈B,x i := by
  classical
  by_cases same : j=b
  · subst j;simp
  let L := (U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B)
  let R := (U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B)
  let f (B : Finset α) := insert b (B.erase j)
  have props (B) (h : B∈L) : B⊆U ∧ B.card=m ∧ a∉B ∧ j∈B ∧ b∉B :=
    ⟨(mem_powersetCard.mp (mem_filter.mp h).1).1,(mem_powersetCard.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have recover (B) (h : B∈L) : insert j ((f B).erase b)=B := by
    obtain ⟨_,_,_,hj,hb⟩ := props _ h
    have hb' : b∉B.erase j := fun y => hb (mem_of_mem_erase y)
    simp [f,hb',hj]
  have inj : Set.InjOn f ↑L := by
    intro B hb C hc eq
    rw [←recover B hb,←recover C hc,eq]
  have sub : L.image f ⊆ R := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    obtain ⟨bu,bs,ba,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨bU,(erase_subset _ _).trans bu⟩,?_⟩,?_⟩
    · change (insert b (B.erase j)).card=m
      rw [card_insert_of_notMem hb',card_erase_of_mem bj]
      have := card_pos.mpr ⟨j,bj⟩;omega
    · exact ⟨fun ha => (mem_insert.mp ha).elim ab (fun y => ba (mem_of_mem_erase y)),mem_insert_self _ _,
        fun hj => (mem_insert.mp hj).elim same (notMem_erase j B)⟩
  have mono (B) (hB : B∈L) : (∏i∈B,x i) ≤ ∏i∈f B,x i := by
    obtain ⟨_,_,_,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    change (∏ i∈B,x i) ≤ ∏ i∈insert b (B.erase j),x i
    rw [prod_insert hb']
    calc _ = x j * ∏i∈B.erase j,x i := (mul_prod_erase B x bj).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right less (prod_nonneg (fun i _ => hx i))
  calc
    _ ≤ ∑ B∈L,∏i∈f B,x i := sum_le_sum mono
    _ = ∑ C∈L.image f,∏i∈C,x i := (sum_image (f:=fun C : Finset α => ∏ i∈C,x i) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun C _ _ => prod_nonneg (fun i _ => hx i))

theorem flow (U S : Finset α) (m : ℕ) (a b : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀k,0≤x k) (great : ∀j∈S,x j≤x b) :
    0 ≤ ∑ B∈(U.powersetCard m).filter (a ∉ ·), (∏i∈B,x i)*
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
  classical
  let Q := (U.powersetCard m).filter (a∉·)
  let w (B : Finset α) := ∏ i∈B,x i
  let pos (j : α) (B : Finset α) : ℝ := if b∈B ∧ j∉B then w B else 0
  let neg (j : α) (B : Finset α) : ℝ := if j∈B ∧ b∉B then w B else 0
  have marg (j) (jS : j∈S) : (∑ B∈Q,neg j B) ≤ ∑ B∈Q,pos j B := by
    dsimp only [pos,neg]
    rw [← sum_filter,← sum_filter]
    simp only [Q,filter_filter]
    apply swap_mass U m a b j ab bU x hx (great j jS)
  have point (B : Finset α) : (∑ j∈S,(pos j B-neg j B))=
      w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
    by_cases bB : b∈B
    · simp only [pos,neg,bB,true_and,not_true_eq_false,and_false,if_false,sub_zero,if_true]
      rw [←sum_filter]
      simp [mul_comm, filter_notMem_eq_sdiff]
    · simp only [pos,neg,bB,false_and,not_false_eq_true,and_true,if_false,zero_sub]
      rw [sum_neg_distrib,←sum_filter]
      simp [mul_comm,filter_mem_eq_inter]
  have all := sum_le_sum marg
  rw [sum_comm, sum_comm (s:=S)] at all
  change 0 ≤ ∑ B∈Q, w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ))
  simp_rw [← point]
  simp only [sum_sub_distrib]
  linarith

end OMA.SevenSinks

namespace OMA.SevenSinks
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Cost of one forcing coordinate when the complement of a rank window has arbitrary size. -/
theorem general_local (D : Finset (Finset α)) (W S : Finset α) (a b : α)
    (h : ℕ) (size : W.card=h+2) (sinks : 2^h≤S.card+1) (aW : a∈W) (aS : a∉S) (bS : b∈S)
    (empty : ∅∈D) (sing : ∀ j∈S,{j}∈D) (force : ∀X∈D,a∈X → b∈X) :
    (if b∈W then -((S \ W).card:ℤ) else ((S ∩ W).card:ℤ)) ≤ score (trace D W) a := by
  classical
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have htot : hi.card + lo.card=L.card := card_filter_add_card_filter_not (fun A => a∈A)
  have sc : score L a = (lo.card:ℤ)-(hi.card:ℤ) := by
    change (L.card:ℤ)-2*(hi.card:ℤ)=_
    omega
  have ca : 1+(S∩W).card≤lo.card := by
    let N := (S∩W).image (fun j => ({j}:Finset α))
    have zero : (∅:Finset α)∉N := by simp [N]
    have inj : Function.Injective (fun j:α => ({j}:Finset α)) := by intro j k h;simpa using h
    have c : (insert ∅ N).card=1+(S∩W).card := by
      rw [card_insert_of_notMem zero,show N.card=(S∩W).card from card_image_of_injective _ inj,Nat.add_comm]
    rw [←c]
    apply card_le_card
    intro A h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨empty,empty_subset _⟩,notMem_empty _⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨jS,jW⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sing j jS,singleton_subset_iff.mpr jW⟩,
        fun eq => aS (mem_singleton.mp eq ▸ jS)⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    have ab : a≠b := fun eq => aS (eq ▸ bS)
    let K : Finset α := {a,b}
    have kW : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have tw : K.card=2 := by simp [K,ab]
    have kk (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      have xD := (mem_filter.mp hL).1
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force X xD ax)⟩
    have bound : hi.card≤((W\K).powerset).card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K ((mem_filter.mp (mem_filter.mp hx).1).2))
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [← union_sdiff_of_subset (kk X hx),← union_sdiff_of_subset (kk Y hy),eq]
    rw [card_powerset,card_sdiff_of_subset kW,size,tw,show h+2-2=h by omega] at bound
    have part := card_sdiff_add_card_inter S W
    omega
  · rw [if_neg bw]
    have zero : hi=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨xl,ax⟩ := mem_filter.mp hx
      obtain ⟨xd,xw⟩ := mem_filter.mp xl
      exact bw (xw (force _ xd ax))
    rw [zero,card_empty,Nat.cast_zero,sub_zero]
    omega

end OMA.SevenSinks

-- Reduction mo-514705.R1.H2.R1.H2.R1.H2.R2 of step mo-514705.R1.H2.R1.H2.R1.H2
-- Credit: @JJYYY-JJY

/-! The codimension-five case of the weighted union-closed inequality when all coatoms occur. -/

namespace OMA.CommonSink.Previous

open Finset

private theorem rank_subset {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hG : ∀ D ∈ G, D ⊆ T) (r : ℕ) :
    G.filter (fun D => D.card = r) ⊆ T.powersetCard r := by
  intro D hD
  obtain ⟨hD, hr⟩ := Finset.mem_filter.mp hD
  exact Finset.mem_powersetCard.mpr ⟨hG D hD, hr⟩

private theorem triple_extensions {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) {P : Finset α} (hP : P ∈ T.powersetCard 2) :
    ((G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)).card ≤
      if P ∈ G then 3 else 1 := by
  obtain ⟨hPT, hp⟩ := Finset.mem_powersetCard.mp hP
  let E := (G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)
  have hD (D : Finset α) (h : D ∈ E) : D ∈ G ∧ D.card = 3 ∧ P ⊆ D := by
    simpa [E, Finset.mem_filter, and_assoc] using h
  by_cases hg : P ∈ G
  · rw [if_pos hg]
    calc E.card ≤ ((T \ P).powersetCard 1).card := by
          refine Finset.card_le_card_of_injOn (fun D => D \ P) ?_ ?_
          · intro D hd
            obtain ⟨hdG, hdc, hpd⟩ := hD D hd
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left P (hG D hdG), by
              rw [Finset.card_sdiff_of_subset hpd, hdc, hp]⟩
          · intro D hd D' hd' he
            change D \ P = D' \ P at he
            rw [← Finset.union_sdiff_of_subset (hD D hd).2.2,
              ← Finset.union_sdiff_of_subset (hD D' hd').2.2, he]
      _ = 3 := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hPT, hT, hp]; decide
  · rw [if_neg hg]
    by_contra! hbig
    obtain ⟨D, hd, D', hd', hneq⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨hdG, hdc, hpd⟩ := hD D hd
    obtain ⟨hdG', hdc', hpd'⟩ := hD D' hd'
    have hlt : (D ∩ D').card < 3 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₂ := D') (s₁ := D))
      by_contra! hge
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := D') (s₁ := D)) (by omega)
      have hsub : D ⊆ D' := heq ▸ Finset.inter_subset_right
      exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_inter hpd hpd') (by omega)
    exact hg (he ▸ hclosed D hdG D' hdG')

private theorem triple_pair_bound {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) :
    3 * (G.filter (fun D => D.card = 3)).card ≤
      10 + 2 * (G.filter (fun D => D.card = 2)).card := by
  classical
  let Tr := G.filter (fun D => D.card = 3)
  let Pairs := T.powersetCard 2
  have hpairs : Pairs.card = 10 := by simp [Pairs, Finset.card_powersetCard, hT]; decide
  have hin (P : Finset α) :
      (P ∈ Pairs.filter (· ∈ G)) ↔ P ∈ G.filter (fun D => D.card = 2) := by
    simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hG P h.1, h.2⟩, h.1⟩⟩
  have hcount (D : Finset α) (hD : D ∈ Tr) :
      (Pairs.filter fun P => P ⊆ D).card = 3 := by
    obtain ⟨hdG, hdc⟩ := Finset.mem_filter.mp hD
    have he : (Pairs.filter fun P => P ⊆ D) = D.powersetCard 2 := by
      ext P
      simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hG D hdG), h.2⟩, h.1⟩⟩
    rw [he, Finset.card_powersetCard, hdc]
    decide
  calc
    3 * Tr.card = (∑ D ∈ Tr, ∑ P ∈ Pairs, (if P ⊆ D then 1 else 0)) := by
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      rw [Finset.sum_congr rfl hcount]
      simp [mul_comm]
    _ = (∑ P ∈ Pairs, (Tr.filter fun D => P ⊆ D).card) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ (∑ P ∈ Pairs, (if P ∈ G then 3 else 1)) :=
      Finset.sum_le_sum (fun P hP => triple_extensions hT hG hclosed hP)
    _ = 10 + 2 * (G.filter (fun D => D.card = 2)).card := by
      have hsum : (∑ P ∈ Pairs, if P ∈ G then 3 else 1) =
          ∑ P ∈ Pairs, (1 + (if P ∈ G then 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro P _
        split <;> simp_all
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, hpairs, Finset.ext hin, mul_comm]
      simp

theorem five_point_complement_average {α : Type*} [DecidableEq α] {T : Finset α}
    (G : Finset (Finset α)) (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) (h0 : ∅ ∈ G)
    (h1 : ∀ i ∈ T, ({i} : Finset α) ∈ G) :
    0 ≤ ∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ)) := by
  classical
  let L (r : ℕ) := G.filter (fun D => D.card = r)
  have hk (r : ℕ) : (L r).card ≤ (5 : ℕ).choose r := by
    simpa [Finset.card_powersetCard, hT] using Finset.card_le_card (rank_subset hG r)
  have hc0 : (L 0).card = 1 := by
    have hzero : L 0 = {∅} := by
      ext D
      rcases eq_or_ne D ∅ with rfl | hn
      · simp [L, h0]
      · simp [L, hn, Finset.card_eq_zero]
    simp [hzero]
  have hc1 : (L 1).card = 5 := by
    have hL1 : L 1 = T.powersetCard 1 := by
      refine le_antisymm (rank_subset hG 1) ?_
      intro D hD
      obtain ⟨hDT, hd⟩ := Finset.mem_powersetCard.mp hD
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
      exact Finset.mem_filter.mpr ⟨h1 i (hDT (Finset.mem_singleton_self i)), by simp⟩
    simp [hL1, Finset.card_powersetCard, hT]
  have hc5 : (L 5).card ≤ 1 := by simpa using hk 5
  have hc4 : (L 4).card ≤ 5 := by simpa using hk 4
  have hc3 : (L 3).card ≤ 10 := (hk 3).trans (by decide)
  have h23 : 3 * (L 3).card ≤ 10 + 2 * (L 2).card := triple_pair_bound hT hG hclosed
  have h6 : ∀ D ∈ G, D.card ∈ Finset.range 6 := by
    intro D hD
    have := Finset.card_le_card (hG D hD)
    rw [hT] at this
    exact Finset.mem_range.mpr (by omega)
  have hexpand : (∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ))) =
      ∑ r ∈ Finset.range 6, ((L r).card : ℤ) * (5 - 2 * (r : ℤ)) := by
    symm
    calc _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (r : ℤ)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (D.card : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_filter.mp hD).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to h6 _
  rw [hexpand]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1]
  push_cast
  norm_num
  by_cases heq : (L 4).card = 5
  · have hfull : L 4 = T.powersetCard 4 :=
      Finset.eq_of_subset_of_card_le (rank_subset hG 4) (by simp [heq, Finset.card_powersetCard, hT])
    have hdel : ∀ i ∈ T, T.erase i ∈ G := by
      intro i hi
      have hm : T.erase i ∈ T.powersetCard 4 := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i T, by rw [Finset.card_erase_of_mem hi, hT]⟩
      exact (Finset.mem_filter.mp (hfull ▸ hm)).1
    have hcomp : ∀ E ⊆ T, E.Nonempty → T \ E ∈ G := by
      intro E
      induction E using Finset.induction_on with
      | empty => simp
      | @insert i E hi ih =>
        intro hET _
        have hiT := hET (Finset.mem_insert_self i E)
        by_cases hn : E.Nonempty
        · have hE := ih ((Finset.subset_insert i E).trans hET) hn
          have he : T \ insert i E = T.erase i ∩ (T \ E) := by
            ext x
            simp [and_left_comm]
          rw [he]
          exact hclosed _ (hdel i hiT) _ hE
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simpa [Finset.sdiff_singleton_eq_erase] using hdel i hiT
    have hL2 : T.powersetCard 2 ⊆ L 2 := by
      intro D hD
      obtain ⟨hd, hdc⟩ := Finset.mem_powersetCard.mp hD
      have hDcomp : (T \ D).card = 3 := by rw [Finset.card_sdiff_of_subset hd, hT, hdc]
      have hg := hcomp (T \ D) Finset.sdiff_subset (Finset.card_pos.mp (by omega))
      rw [Finset.sdiff_sdiff_eq_self hd] at hg
      exact Finset.mem_filter.mpr ⟨hg, hdc⟩
    have hc2 : 10 ≤ (L 2).card := by
      have hle := Finset.card_le_card hL2
      rwa [Finset.card_powersetCard, hT, show (5 : ℕ).choose 2 = 10 by decide] at hle
    omega
  · omega

end OMA.CommonSink.Previous

namespace OMA.CommonSink
open OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]

private theorem sum_score (C : Finset α) (D : Finset (Finset α)) (sub : ∀ A∈D,A⊆C) :
    (∑ i ∈ C, score D i)=∑ A∈D, ((C.card:ℤ)-2*(A.card:ℤ)) := by
  have tc (i : α) : ((column D i).card:ℤ) =
      ∑ A∈D, (if i∈A then 1 else 0:ℤ) := by rw [←sum_filter];simp [column]
  have tr (A : Finset α) (hA : A∈D) : (∑ i∈C,(if i∈A then 1 else 0:ℤ)) = (A.card:ℤ) := by
    rw [←sum_filter]
    have eq : C.filter (·∈A)=A := by ext i;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub A hA h,h⟩⟩
    simp [eq]
  simp_rw [score,tc]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul]
  rw [mul_comm (C.card:ℤ)]
  congr 2
  exact sum_congr rfl tr

theorem five_mass_lift
    (five : ∀ L : Finset (Finset (Fin 5)), ∅ ∈ L → (∀ i : Fin 5, {i}∈L) →
      (∀ X∈L,∀ Y∈L,X∩Y∈L) → 0≤∑T∈L,(5-2*(T.card:ℤ)))
    (C : Finset α) (D : Finset (Finset α)) (hC : C.card=5) (sub : ∀ A∈D,A⊆C)
    (bot : ∅∈D) (sing : ∀ i∈C,{i}∈D) (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D) :
    0 ≤ ∑ i∈C, score D i := by
  classical
  let e : Fin 5 ≃ C := Fintype.equivOfCardEq (by simp [hC])
  let f : Fin 5 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have vals : (univ:Finset (Fin 5)).map f = C := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
  let L := (univ : Finset (Fin 5)).powerset.filter (fun A => A.map f ∈ D)
  have lm (A : Finset (Fin 5)) : A∈L ↔ A.map f∈D := by simp [L]
  have same : L.map (mapEmbedding f).toEmbedding=D := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hB,rfl⟩ := mem_map.mp ha
      exact (lm B).mp hB
    · intro ha
      let B := (univ : Finset (Fin 5)).filter (fun i => f i ∈ A)
      have eq : B.map f=A := by
        ext a
        constructor
        · intro h
          obtain ⟨i,hi,rfl⟩ := mem_map.mp h
          exact (mem_filter.mp hi).2
        · intro h
          have ac : a∈(univ : Finset (Fin 5)).map f := vals ▸ sub A ha h
          obtain ⟨i,_,rfl⟩ := mem_map.mp ac
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
      exact mem_map.mpr ⟨B,(lm B).mpr (eq ▸ ha),eq⟩
  have z : ∅∈L := (lm _).mpr (by simpa using bot)
  have sn (i : Fin 5) : {i}∈L := (lm _).mpr (by simpa using sing (f i) (e i).property)
  have cl (A) (hA : A∈L) (B) (hB : B∈L) : A∩B∈L := by
    apply (lm _).mpr;rw [map_inter];exact closed _ ((lm _).mp hA) _ ((lm _).mp hB)
  rw [sum_score C D sub,hC,←same,sum_map]
  simpa using five L z sn cl

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

lemma weight_one {U : Finset α} {D : Finset (Finset α)} {i : α} (sing : {i}∈D) :
    supportWeight U D i=1 := by
  have small : hull U D i⊆{i} := by
    intro j hj
    have v := (mem_filter.mp hj).2 (show {i}∈column D i from mem_filter.mpr ⟨sing,mem_singleton_self _⟩)
    exact (mem_filter.mp v).2
  have hn := card_le_card small
  simp only [card_singleton] at hn
  simp [supportWeight,show ¬4≤(hull U D i).card by omega,show ¬2≤(hull U D i).card by omega]

lemma four_low (U C : Finset α) (D : Finset (Finset α)) (w : α→ℕ)
    (sub : C⊆U) (size : C.card=4) (bot : ∅∈D)
    (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (pos : ∀i∈C,1≤w i)
    (active : ∀i∈C, (∃X∈D,i∈X) → {i}∈D ∧ w i=1) :
    0 ≤ ∑i∈C,(w i:ℤ)*score (trace D C) i := by
  apply (four_window four_intrinsic_symbolic U D bot meet C sub size).trans
  apply sum_le_sum
  intro i hi
  by_cases h : ∃X∈D,i∈X
  · obtain ⟨sg,one⟩ := active i hi h
    rw [one,weight_one sg]
  · have col : column D i=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun X hx => h ⟨X,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have col' : column (trace D C) i=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun X hx => h ⟨X,(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
    simp only [supportWeight,col,Finset.not_nonempty_empty,false_and,if_false,Nat.cast_one,one_mul,score,col',card_empty,Nat.cast_zero,mul_zero,sub_zero]
    have hw : (1:ℤ)≤(w i:ℤ) := by exact_mod_cast pos i hi
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg (trace D C).card))

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

def low (D : Finset (Finset α)) (b : α) := D.filter (b∉·)
def upper (U : Finset α) (D : Finset (Finset α)) (b : α) :=
  (U.erase b).powerset.filter (fun T => insert b T∈D)

lemma trace_omit {W : Finset α} {D : Finset (Finset α)} {b : α} (hb : b∉W) :
    trace D W = trace (low D b) W := by
  ext T
  simp only [trace,low,mem_filter]
  exact ⟨fun h => ⟨⟨h.1,fun hbT => hb (h.2 hbT)⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

lemma trace_drop {W : Finset α} {D : Finset (Finset α)} {b : α} (hb : ∀T∈D,b∉T) :
    trace D W=trace D (W.erase b) := by
  ext T
  simp only [trace,mem_filter,subset_erase]
  exact ⟨fun h => ⟨h.1,h.2,hb _ h.1⟩,fun h => ⟨h.1,h.2.1⟩⟩

lemma split_score (U W : Finset α) (D : Finset (Finset α)) (b i : α) (sub : W⊆U)
    (bw : b∈W) (ib : i≠b) :
    score (trace D W) i = score (trace (low D b) (W.erase b)) i +
      score (trace (upper U D b) (W.erase b)) i := by
  classical
  let L := trace (low D b) (W.erase b)
  let H := trace (upper U D b) (W.erase b)
  have omitted (T) (ht : T∈H) : b∉T := fun h => notMem_erase b W ((mem_filter.mp ht).2 h)
  have hu (T) (ht : T∈H) : insert b T∈D := (mem_filter.mp (mem_filter.mp ht).1).2
  have dis : Disjoint L (H.image (insert b)) := by
    rw [disjoint_left]
    rintro _ hl h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (mem_filter.mp hl).1).2 (mem_insert_self _ _)
  have e : trace D W=L∪H.image (insert b) := by
    ext T
    constructor
    · intro ht
      obtain ⟨td,tw⟩ := mem_filter.mp ht
      by_cases hit : b∈T
      · apply mem_union_right
        refine mem_image.mpr ⟨T.erase b,mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,erase_subset_erase _ tw⟩,insert_erase hit⟩
        · exact mem_powerset.mpr (erase_subset_erase _ (tw.trans sub))
        · simpa only [insert_erase hit] using td
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨td,hit⟩,subset_erase.mpr ⟨tw,hit⟩⟩)
    · intro ht
      rcases mem_union.mp ht with hl|hh
      · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hl).1).1,(mem_filter.mp hl).2.trans (erase_subset b W)⟩
      · obtain ⟨Y,hy,rfl⟩ := mem_image.mp hh
        exact mem_filter.mpr ⟨hu _ hy,insert_subset_iff.mpr ⟨bw,(mem_filter.mp hy).2.trans (erase_subset b W)⟩⟩
  simp only [score_as_sum]
  rw [e,sum_union dis,sum_image]
  · simp [ib,H,L]
  · intro T hT Y hY eq
    have h := congrArg (fun X : Finset α => X.erase b) eq
    simpa [omitted _ hT,omitted _ hY] using h

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

theorem common_window
    (five : ∀L:Finset (Finset (Fin 5)),∅∈L → (∀i:Fin 5,{i}∈L) →
      (∀X∈L,∀Y∈L,X∩Y∈L) → 0≤∑T∈L,(5-2*(T.card:ℤ)))
    (U : Finset α) (D : Finset (Finset α)) (b : α) (bot : ∅∈D) (sing : {b}∈D)
    (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (forced : ∀i∈U,{i}∉D → ∀X∈D,i∈X → b∈X)
    (pairs : ∀i∈U,i≠b → {i}∈D → {b,i}∈D) :
    ∃ w : α→ℕ, w b=0 ∧ (∀i∈U,i≠b → 0<w i) ∧ ∀W⊆U,W.card=5 →
      0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
  classical
  let L := low D b
  let H := upper U D b
  let v := supportWeight (U.erase b) H
  let w (i : α) := if i=b then 0 else v i
  have wb : w b=0 := if_pos rfl
  have wpos (i) (ib : i≠b) : 0<w i := by
    simp only [w,if_neg ib]
    rcases weight_values (U.erase b) H i with h|h <;> change _ = _ at h <;> dsimp only [v] <;> omega
  have wone (i) (iu : i∈U) (ib : i≠b) (sg : {i}∈D) : w i=1 := by
    suffices {i}∈H by simpa [w,ib,v] using (weight_one (U:=U.erase b) this)
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_erase.mpr ⟨ib,iu⟩)),pairs i iu ib sg⟩
  have bl : ∅∈L := mem_filter.mpr ⟨bot,notMem_empty _⟩
  have ml (X) (hx : X∈L) (Y) (hy : Y∈L) : X∩Y∈L :=
    mem_filter.mpr ⟨meet X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1,
      fun h => (mem_filter.mp hx).2 (mem_inter.mp h).1⟩
  have bh : ∅∈H := by simpa [H,upper] using sing
  have mh (X) (hx : X∈H) (Y) (hy : Y∈H) : X∩Y∈H := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp (mem_filter.mp hx).1)),?_⟩
    have eq : insert b (X∩Y)= insert b X ∩ insert b Y := by
      ext i
      by_cases h:i=b <;> simp [h]
    rw [eq];exact meet _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
  have act (i) (iu : i∈U) (h : ∃X∈L,i∈X) : {i}∈L ∧ w i=1 := by
    rcases h with ⟨X,hX,ix⟩
    obtain ⟨xd,bx⟩ := mem_filter.mp hX
    have ib : i≠b := fun e => bx (e ▸ ix)
    have sg : {i}∈D := by by_contra nope; exact bx (forced i iu nope _ xd ix)
    exact ⟨mem_filter.mpr ⟨sg,by simpa using ib.symm⟩,wone i iu ib sg⟩
  refine ⟨w,wb,fun i _ => wpos i,?_⟩
  intro W wu size
  by_cases bw : b∈W
  · let C := W.erase b
    have card : C.card=4 := by rw [show C.card=W.card-1 from card_erase_of_mem bw,size]
    have sub : C⊆U.erase b := erase_subset_erase _ wu
    have pos (i) (hi : i∈C) : 1≤w i := wpos i (mem_erase.mp hi).1
    have lo := four_low U C L w ((erase_subset b W).trans wu) card bl ml pos
      (fun _ hi => act _ (wu (mem_of_mem_erase hi)))
    have high := four_window four_intrinsic_symbolic (U.erase b) H bh mh C sub card
    have add := add_nonneg lo high
    rw [←sum_add_distrib] at add
    rw [←sum_erase_add _ _ bw,wb,Nat.cast_zero,zero_mul,add_zero]
    apply add.trans_eq
    apply sum_congr rfl
    intro i hi
    have ib := (mem_erase.mp hi).1
    rw [split_score U W D b i wu bw ib,mul_add]
    simp only [w,if_neg ib,v,H,L,C]
  · rw [trace_omit bw]
    change 0 ≤ ∑i∈W,(w i:ℤ)*score (trace L W) i
    by_cases all : ∀i∈W,{i}∈D
    · have sl (i) (hi : i∈W) : {i}∈trace L W :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨all i hi,fun v => bw ((mem_singleton.mp v).symm ▸ hi)⟩,singleton_subset_iff.mpr hi⟩
      have hm := five_mass_lift five W (trace L W) size (fun _ h => (mem_filter.mp h).2)
        (mem_filter.mpr ⟨bl,empty_subset _⟩) sl
        (fun _ h _ h' => mem_filter.mpr ⟨ml _ (mem_filter.mp h).1 _ (mem_filter.mp h').1,
          inter_subset_left.trans (mem_filter.mp h).2⟩)
      apply hm.trans_eq
      apply sum_congr rfl
      intro i hi
      rw [wone i (wu hi) (fun e => bw (e ▸ hi)) (all i hi),Nat.cast_one,one_mul]
    · push Not at all
      obtain ⟨z,zw,abs⟩ := all
      have none (X) (hX : X∈L) : z∉X := fun hz =>
        (mem_filter.mp hX).2 (forced z (wu zw) abs _ (mem_filter.mp hX).1 hz)
      have sz : (W.erase z).card=4 := by rw [card_erase_of_mem zw,size]
      have lo := four_low U (W.erase z) L w ((erase_subset z W).trans wu) sz bl ml
        (fun i hi => wpos i (fun e => bw (e ▸ mem_of_mem_erase hi)))
        (fun _ hi => act _ (wu (mem_of_mem_erase hi)))
      have c0 : column (trace L W) z=∅ := eq_empty_iff_forall_notMem.mpr
        (fun X h => none X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
      have sc : 0≤score (trace L W) z := by simp [score,c0]
      rw [←sum_erase_add _ _ zw]
      apply add_nonneg _ (mul_nonneg (Int.natCast_nonneg _) sc)
      rwa [trace_drop none (W:=W)]

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]
theorem weighted_transfer_nonzero {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∃ k∈U,0<w k)
    (hscore : ∀ B ∈ U.powersetCard m, 0 ≤ ∑ k ∈ U \ B, (w k : ℤ)*balance F B k)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  by_contra! neg
  let f (k : α) := (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ))))
  have bad (k) (hk : k∈U) : f k≤0 := by
    dsimp only [f];rw [←mul_sum,←point_excess F hsub];exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_neg.mpr (neg k hk)).le
  have serious : ∃ k ∈ U,
      (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) < 0 := by
    obtain ⟨k,hk,pos⟩ := hw
    refine ⟨k,hk,?_⟩
    rw [← mul_sum,← point_excess F hsub]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg' bad serious
  dsimp only [f] at hneg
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

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- One common forced present coatom suffices with arbitrarily many missing
coatoms when it pairs with every other present coatom. The coefficients of all
rank-m monomials can be independently nonnegative. -/
theorem common_coatom (U : Finset α) (F : Finset (Finset α)) (m : ℕ)
    (size : U.card=m+5) (sub : ∀A∈F,A⊆U) (top : U∈F) (union : ∀A∈F,∀B∈F,A∪B∈F)
    (b : α) (bU : b∈U) (coat : U.erase b∈F)
    (links : ∀i∈U,U.erase i∉F → ∀X∈F,i∉X → b∉X)
    (pairs : ∀i∈U,i≠b → U.erase i∈F → (U.erase i).erase b∈F)
    (c : Finset α→ℝ) (hc : ∀B,0≤c B) :
    ∃k∈U, (∑A∈F.filter (k∉·),∑B∈A.powersetCard m,c B) ≤
      ∑A∈F.filter (k∈·),∑B∈(A.erase k).powersetCard m,c B := by
  classical
  let D := complementFamily U F
  have equiv (i) (iU : i∈U) : {i}∈D ↔ U.erase i∈F := by
    constructor
    · intro h
      obtain ⟨A,hA,eq⟩:=mem_image.mp h
      have r := congrArg (fun T : Finset α => U\T) eq
      simp [sdiff_sdiff_eq_sdiff_union (sub A hA)] at r
      rw [sdiff_singleton_eq_erase] at r
      rwa [←r]
    · intro h
      refine mem_image.mpr ⟨_,h,?_⟩
      ext j
      by_cases e:j=i <;> simp [e,iU]
  have force (i) (iU : i∈U) (ns : {i}∉D) (X) (hX : X∈D) (ix : i∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,links _ iU (fun e => ns ((equiv _ iU).mpr e)) _ hY (mem_sdiff.mp ix).2⟩
  have pr (i) (iU : i∈U) (ib : i≠b) (sg : {i}∈D) : {b,i}∈D := by
    refine mem_image.mpr ⟨_,pairs _ iU ib ((equiv _ iU).mp sg),?_⟩
    ext j
    by_cases x : j=b <;> by_cases y : j=i <;> simp [x,y,bU,iU]
  have five (L:Finset (Finset (Fin 5))) (bot : ∅∈L) (sing : ∀i:Fin 5,{i}∈L)
      (closed : ∀X∈L,∀Y∈L,X∩Y∈L) : 0≤∑T∈L,(5-2*(T.card:ℤ)) :=
    Previous.five_point_complement_average (T:=univ) L (by decide) (fun _ _ => subset_univ _) closed bot
      (fun i _ => sing i)
  obtain ⟨w,_,pos,bound⟩ := common_window five U D b (complement_empty top) ((equiv b bU).mpr coat)
    (complement_closed union) force pr
  have z : (U.erase b).Nonempty := card_pos.mp (by rw [card_erase_of_mem bU];omega)
  obtain ⟨k,hk⟩ := z
  apply weighted_transfer_nonzero F sub m w ⟨k,mem_of_mem_erase hk,pos k (mem_of_mem_erase hk) (mem_erase.mp hk).1⟩ _ c hc
  intro B hB
  obtain ⟨bu,bc⟩ := mem_powersetCard.mp hB
  apply (bound (U\B) sdiff_subset (by rw [card_sdiff_of_subset bu,size,bc];omega)).trans_eq
  apply sum_congr rfl
  intro i hi
  rw [show score (trace D (U\B)) i=balance F B i from complement_score sub bu (mem_sdiff.mp hi).1]

end OMA.CommonSink

namespace OMA.SevenSinks
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- The forcing source itself satisfies Phan's inequality whenever its target
dominates sufficiently many present coatoms in the given coordinate weights. -/
theorem fixed_largest (U : Finset α) (F : Finset (Finset α)) (hsub : ∀A∈F,A⊆U)
    (top : U∈F) (m h : ℕ) (size : U.card=m+(h+2)) (S : Finset α) (sU : S⊆U)
    (enough : 2^h≤S.card+1) (coat : ∀b∈S,U.erase b∈F)
    (a b : α) (aU : a∈U) (bS : b∈S) (ab : a≠b) (link : ∀X∈F,a∉X → b∉X)
    (x : α→ℝ) (hx : ∀i,0≤x i) (great : ∀j∈S,x j≤x b) :
    (∑ A∈F.filter (a∉·), ∑ B∈A.powersetCard m, ∏i∈B,x i) ≤
      ∑ A∈F.filter (a∈·), ∑ B∈(A.erase a).powersetCard m, ∏ i∈B,x i := by
  classical
  have bU := sU bS
  let D := complementFamily U F
  have sing (j) (jS : j∈S) : {j}∈D := by
    refine mem_image.mpr ⟨U.erase j,coat j jS,?_⟩
    ext i
    by_cases ij : i=j
    · subst i;simp [sU jS]
    · simp [ij]
  have force (X) (hX : X∈D) (ha : a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ha).2⟩
  have aS : a∉S := fun ha => ab (mem_singleton.mp (force {a} (sing a ha) (mem_singleton_self a))).symm
  let w (B : Finset α) := ∏ i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  have est (B) (hB : B∈Q) :
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) ≤ (balance F B a : ℝ) := by
    obtain ⟨hB,aB⟩ := mem_filter.mp hB
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
    have z : (U\B).card=h+2 := by rw [card_sdiff_of_subset sub,size,sz];omega
    have h := general_local D (U\B) S a b h z enough (mem_sdiff.mpr ⟨aU,aB⟩) aS bS
      (complement_empty top) sing force
    change _ ≤ score (trace (complementFamily U F) (U\B)) a at h
    rw [complement_score hsub sub aU] at h
    have l : S\(U\B)=S∩B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      constructor
      · rintro ⟨is,hn⟩
        exact ⟨is,by by_contra n;exact hn ⟨sU is,n⟩⟩
      · rintro ⟨is,ib⟩
        exact ⟨is,fun h => h.2 ib⟩
    have r : S∩(U\B)=S\B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sU h.1,h.2⟩⟩
    rw [l,r] at h
    by_cases bb : b∈B <;> simp [bU,bb] at h ⊢ <;> exact_mod_cast h
  apply sub_nonneg.mp
  rw [point_excess F hsub m w a]
  have ft : ∑ B∈U.powersetCard m, w B*(if a∈B then 0 else (balance F B a:ℝ)) =
      ∑ B∈Q, w B*(balance F B a:ℝ) := by
    dsimp only [Q]
    rw [sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases ha : a∈B <;> simp [ha]
  rw [ft]
  exact (flow U S m a b ab bU x hx great).trans
    (sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (est B hB) (prod_nonneg (fun i _ => hx i))))

/-- In any counterexample, each forced present coatom has at most six present
coatoms of weight at most its own, counting itself and all ties. -/
theorem counterexample_forces_low (U : Finset α) (F : Finset (Finset α))
    (sub : ∀A∈F,A⊆U) (top : U∈F) (m : ℕ) (size : U.card=m+5)
    (x : α→ℝ) (hx : ∀i,0≤x i)
    (bad : ∀a∈U, (∑ A∈F.filter (a∈·),∑ B∈(A.erase a).powersetCard m,∏i∈B,x i) <
      ∑ A∈F.filter (a∉·),∑ B∈A.powersetCard m,∏i∈B,x i)
    (a b : α) (aU : a∈U) (bU : b∈U) (ab : a≠b) (coat : U.erase b∈F)
    (link : ∀A∈F,a∉A → b∉A) :
    (U.filter (fun j => U.erase j∈F ∧ x j≤x b)).card≤6 := by
  let S := U.filter (fun j => U.erase j∈F ∧ x j≤x b)
  change S.card≤6
  by_contra! many
  have enough : 2^3≤S.card+1 := by change 8≤_+1; omega
  exact (bad a aU).not_ge (fixed_largest U F sub top m 3 size S (filter_subset _ _)
    enough (fun _ h => (mem_filter.mp h).2.1) a b aU (mem_filter.mpr ⟨bU,coat,le_rfl⟩) ab
    link x hx (fun _ h => (mem_filter.mp h).2.2))

end OMA.SevenSinks

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

lemma crude_score (D : Finset (Finset α)) (W : Finset α) (a b : α) (ab : a≠b)
    (size : W.card=5) (aW : a∈W) (bot : ∅∈D) (force : ∀X∈D,a∈X→b∈X) :
    (if b∈W then (-7:ℤ) else 1) ≤ score (trace D W) a := by
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have ct : hi.card+lo.card=L.card := card_filter_add_card_filter_not _
  have sc : score L a=(lo.card:ℤ)-(hi.card:ℤ) := by change (L.card:ℤ)-2*(hi.card:ℤ)=_;omega
  have pos : 0<lo.card := card_pos.mpr ⟨∅,mem_filter.mpr ⟨mem_filter.mpr ⟨bot,empty_subset _⟩,notMem_empty _⟩⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    let K : Finset α := {a,b}
    have kw : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have kd : K.card=2 := by simp [K,ab]
    have contains (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force _ (mem_filter.mp hL).1 ax)⟩
    have cnt : hi.card≤(W\K).powerset.card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K (mem_filter.mp (mem_filter.mp hx).1).2)
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [←union_sdiff_of_subset (contains _ hx),←union_sdiff_of_subset (contains _ hy),eq]
    rw [card_powerset,card_sdiff_of_subset kw,size,kd] at cnt
    omega
  · rw [if_neg bw]
    have e : hi=∅ := eq_empty_iff_forall_notMem.mpr (fun X hx =>
      bw ((mem_filter.mp (mem_filter.mp hx).1).2 (force X (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2)))
    rw [e,card_empty,Nat.cast_zero,sub_zero];omega

/-- All coordinates are eligible exchange partners, independently of their coatoms. -/
theorem fixed_rank (U : Finset α) (F : Finset (Finset α)) (top : U∈F)
    (sub : ∀A∈F,A⊆U) (m : ℕ) (size : U.card=m+5) (a b : α) (aU : a∈U) (bU : b∈U)
    (ab : a≠b) (link : ∀A∈F,a∉A→b∉A) (x : α→ℝ) (hx : ∀i,0≤x i)
    (rank : 32≤((U.erase a).filter (fun i => x i≤x b)).card) :
    (∑A∈F.filter (a∉·),∑B∈A.powersetCard m,∏i∈B,x i) ≤
      ∑A∈F.filter (a∈·),∑B∈(A.erase a).powersetCard m,∏i∈B,x i := by
  classical
  let S := (U.erase a).filter (fun i => x i≤x b)
  let w (B : Finset α) := ∏i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  let D := complementFamily U F
  have force (X) (hX:X∈D) (ax:a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ax).2⟩
  have split (B) (hB:B∈Q) :
      (if b∈B then ((S\B).card:ℤ) else -((S∩B).card:ℤ)) ≤ 4*balance F B a := by
    obtain ⟨hB,aB⟩:=mem_filter.mp hB
    obtain ⟨bs,bc⟩:=mem_powersetCard.mp hB
    have nw : (U\B).card=5 := by rw [card_sdiff_of_subset bs,size,bc];omega
    have aw : a∈U\B := mem_sdiff.mpr ⟨aU,aB⟩
    have s4 : (S\B).card≤4 := by
      have h : S\B ⊆ (U\B).erase a := by
        intro j hj
        obtain ⟨jS,jB⟩:=mem_sdiff.mp hj
        obtain ⟨ja,jU⟩:=mem_erase.mp (mem_filter.mp jS).1
        exact mem_erase.mpr ⟨ja,mem_sdiff.mpr ⟨jU,jB⟩⟩
      have bound:=card_le_card h
      rwa [card_erase_of_mem aw,nw] at bound
    have h32 : 32≤S.card := rank
    have part := card_sdiff_add_card_inter S B
    have est := crude_score D (U\B) a b ab nw aw (complement_empty top) force
    rw [show score (trace D (U\B)) a=balance F B a from complement_score sub bs aU] at est
    by_cases hit : b∈B <;> simp only [mem_sdiff,bU,true_and,hit,not_true_eq_false,not_false_eq_true,if_true,if_false] at est ⊢ <;> omega
  have flow := OMA.SevenSinks.flow U S m a b ab bU x hx (fun _ hj => (mem_filter.mp hj).2)
  have weighted := sum_le_sum (s:=Q) (fun B hB => mul_le_mul_of_nonneg_left
    (show (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) ≤ 4*(balance F B a:ℝ) from by
      by_cases hit : b∈B <;> simpa [hit] using (show (((if b∈B then ((S\B).card:ℤ) else -((S∩B).card:ℤ)):ℤ):ℝ)
        ≤ ((4*balance F B a:ℤ):ℝ) from by exact_mod_cast split B hB))
    (show 0≤w B from prod_nonneg (fun i _ => hx i)))
  have tot := flow.trans weighted
  change 0≤∑B∈Q,w B*(4*(balance F B a:ℝ)) at tot
  simp_rw [show ∀B, w B*(4*(balance F B a:ℝ))=4*(w B*(balance F B a:ℝ)) from fun B => by ring] at tot
  rw [←mul_sum] at tot
  apply sub_nonneg.mp
  rw [point_excess F sub m w a]
  have cut : (∑B∈U.powersetCard m,w B*(if a∈B then 0 else (balance F B a:ℝ))) =
      ∑B∈Q,w B*(balance F B a:ℝ) := by
    dsimp only [Q];rw [sum_filter];apply sum_congr rfl;intro B _
    by_cases h:a∈B <;> simp [h]
  rw [cut];linarith
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Every missing coatom is a valid coordinate for constant weights once the
greatest set has at least 33 coordinates and codimension five. -/
theorem missing_constant (U : Finset α) (F : Finset (Finset α)) (top : U∈F)
    (sub : ∀A∈F,A⊆U) (union : ∀A∈F,∀B∈F,A∪B∈F)
    (m : ℕ) (size : U.card=m+5) (large : 33≤U.card) (r : ℝ) (hr : 0≤r)
    (a : α) (aU : a∈U) (miss : U.erase a∉F) :
    (∑A∈F.filter (a∉·),∑B∈A.powersetCard m,∏_i∈B,r) ≤
      ∑A∈F.filter (a∈·),∑B∈(A.erase a).powersetCard m,∏_i∈B,r := by
  let D := complementFamily U F
  have no : {a}∉D := by
    intro h
    obtain ⟨A,hA,eq⟩:=mem_image.mp h
    have z := congrArg (fun T:Finset α => U\T) eq
    simp [sdiff_sdiff_eq_sdiff_union (sub A hA),sdiff_singleton_eq_erase] at z
    exact miss (z ▸ hA)
  have bounds (X) (hX:X∈D) : X⊆U := by obtain ⟨A,_,rfl⟩:=mem_image.mp hX;exact sdiff_subset
  obtain ⟨b,bU,ab,forced⟩ := missing_singleton_forces D U a (by omega) no bounds (complement_closed union)
  have link (A) (hA:A∈F) (aA:a∉A) : b∉A :=
    (mem_sdiff.mp (forced (U\A) (mem_image.mpr ⟨_,hA,rfl⟩) (mem_sdiff.mpr ⟨aU,aA⟩))).2
  apply fixed_rank U F top sub m size a b aU bU ab link (fun _ => r) (fun _ => hr)
  simp [card_erase_of_mem aU];omega

/-- Phan's codimension-five inequality for all constant nonnegative coordinate
weights once the greatest member contains at least 33 coordinates. -/
theorem uniform_five (U : Finset α) (F : Finset (Finset α)) (top : U∈F)
    (sub : ∀A∈F,A⊆U) (union : ∀A∈F,∀B∈F,A∪B∈F)
    (m : ℕ) (size : U.card=m+5) (large : 33≤U.card) (r : ℝ) (hr : 0≤r) :
    ∃a∈U,(∑A∈F.filter (a∉·),∑B∈A.powersetCard m,∏_i∈B,r) ≤
      ∑A∈F.filter (a∈·),∑B∈(A.erase a).powersetCard m,∏_i∈B,r := by
  classical
  by_cases all : ∀i∈U,U.erase i∈F
  · apply five_coatom_coordinate _ U F top sub union all m size (fun B => ∏_i∈B,r)
      (fun _ => prod_nonneg fun _ _ => hr)
    intro L bot sg cl
    exact Previous.five_point_complement_average (T:=univ) L (by decide) (fun _ _ => subset_univ _)
      cl bot (fun i _ => sg i)
  · push Not at all
    obtain ⟨i,iu,miss⟩:=all
    exact ⟨i,iu,missing_constant U F top sub union m size large r hr i iu miss⟩
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

lemma present_score (D : Finset (Finset α)) (W P : Finset α) (a b : α) (ab : a≠b)
    (aP : a∉P) (sing : ∀i∈P,{i}∈D) (size : W.card=5) (aW : a∈W) (bot : ∅∈D) (force : ∀X∈D,a∈X→b∈X) :
    (if b∈W then ((P∩W).card:ℤ)-7 else ((P∩W).card:ℤ)+1) ≤ score (trace D W) a := by
  classical
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have ct : hi.card+lo.card=L.card := card_filter_add_card_filter_not _
  have sc : score L a=(lo.card:ℤ)-(hi.card:ℤ) := by change (L.card:ℤ)-2*(hi.card:ℤ)=_;omega
  have ca : 1+(P∩W).card≤lo.card := by
    let N := (P∩W).image (fun j => ({j}:Finset α))
    have zero : (∅:Finset α)∉N := by simp [N]
    have inj : Function.Injective (fun j:α => ({j}:Finset α)) := by intro j k h;simpa using h
    have c : (insert ∅ N).card=1+(P∩W).card := by
      rw [card_insert_of_notMem zero,show N.card=(P∩W).card from card_image_of_injective _ inj,Nat.add_comm]
    rw [←c]
    apply card_le_card
    intro A h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨bot,empty_subset _⟩,notMem_empty _⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨jP,jW⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sing j jP,singleton_subset_iff.mpr jW⟩,
        fun eq => aP (mem_singleton.mp eq ▸ jP)⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    let K : Finset α := {a,b}
    have kw : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have kd : K.card=2 := by simp [K,ab]
    have contains (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force _ (mem_filter.mp hL).1 ax)⟩
    have cnt : hi.card≤(W\K).powerset.card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K (mem_filter.mp (mem_filter.mp hx).1).2)
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [←union_sdiff_of_subset (contains _ hx),←union_sdiff_of_subset (contains _ hy),eq]
    rw [card_powerset,card_sdiff_of_subset kw,size,kd] at cnt
    omega
  · rw [if_neg bw]
    have e : hi=∅ := eq_empty_iff_forall_notMem.mpr (fun X hx =>
      bw ((mem_filter.mp (mem_filter.mp hx).1).2 (force X (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2)))
    rw [e,card_empty,Nat.cast_zero,sub_zero];omega

/-- All coordinates are eligible exchange partners, independently of their coatoms. -/
theorem combined_rank (U : Finset α) (F : Finset (Finset α)) (top : U∈F)
    (sub : ∀A∈F,A⊆U) (m : ℕ) (size : U.card=m+5) (a b : α) (aU : a∈U) (bU : b∈U)
    (ab : a≠b) (link : ∀A∈F,a∉A→b∉A) (x : α→ℝ) (hx : ∀i,0≤x i)
    (rank : 32≤((U.erase a).filter (fun i => x i≤x b)).card+
      4*((U.erase a).filter (fun i => x i≤x b ∧ U.erase i∈F)).card) :
    (∑A∈F.filter (a∉·),∑B∈A.powersetCard m,∏i∈B,x i) ≤
      ∑A∈F.filter (a∈·),∑B∈(A.erase a).powersetCard m,∏i∈B,x i := by
  classical
  let S := (U.erase a).filter (fun i => x i≤x b)
  let P := (U.erase a).filter (fun i => x i≤x b ∧ U.erase i∈F)
  let w (B : Finset α) := ∏i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  let D := complementFamily U F
  have force (X) (hX:X∈D) (ax:a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ax).2⟩
  have pU : P⊆U := (filter_subset _ _).trans (erase_subset _ _)
  have aP : a∉P := fun h => notMem_erase a U (mem_filter.mp h).1
  have sg (j) (h:j∈P) : {j}∈D := by
    refine mem_image.mpr ⟨_,(mem_filter.mp h).2.2,?_⟩
    ext i
    by_cases eq:i=j <;> simp [eq,pU h]
  let term (G B : Finset α) := if b∈B then ((G\B).card:ℤ) else -((G∩B).card:ℤ)
  have split (B) (hB:B∈Q) : term S B+4*term P B≤4*balance F B a := by
    obtain ⟨hB,aB⟩:=mem_filter.mp hB
    obtain ⟨bs,bc⟩:=mem_powersetCard.mp hB
    have nw : (U\B).card=5 := by rw [card_sdiff_of_subset bs,size,bc];omega
    have aw : a∈U\B := mem_sdiff.mpr ⟨aU,aB⟩
    have s4 : (S\B).card≤4 := by
      have h : S\B ⊆ (U\B).erase a := by
        intro j hj
        obtain ⟨jS,jB⟩:=mem_sdiff.mp hj
        obtain ⟨ja,jU⟩:=mem_erase.mp (mem_filter.mp jS).1
        exact mem_erase.mpr ⟨ja,mem_sdiff.mpr ⟨jU,jB⟩⟩
      have bound:=card_le_card h
      rwa [card_erase_of_mem aw,nw] at bound
    have eq : P∩(U\B)=P\B := by
      ext i
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,pU h.1,h.2⟩⟩
    have hr : 32≤S.card+4*P.card := rank
    have part := card_sdiff_add_card_inter S B
    have part' := card_sdiff_add_card_inter P B
    have est := present_score D (U\B) P a b ab aP sg nw aw (complement_empty top) force
    rw [show score (trace D (U\B)) a=balance F B a from complement_score sub bs aU,eq] at est
    by_cases hit : b∈B <;> simp only [term,mem_sdiff,bU,true_and,hit,not_true_eq_false,not_false_eq_true,if_true,if_false] at est ⊢ <;> omega
  have flowG (G : Finset α) (less : ∀i∈G,x i≤x b) : 0≤∑B∈Q,w B*(term G B:ℝ) := by
    simpa only [term,apply_ite,Int.cast_natCast,Int.cast_neg] using OMA.SevenSinks.flow U G m a b ab bU x hx less
  have hs := flowG S (fun _ h => (mem_filter.mp h).2)
  have hp := flowG P (fun _ h => (mem_filter.mp h).2.1)
  have tot : 0≤∑B∈Q,w B*(4*(balance F B a:ℝ)) := calc
    0 ≤ (∑B∈Q,w B*(term S B:ℝ))+4*(∑B∈Q,w B*(term P B:ℝ)) := by linarith
    _ = ∑B∈Q,w B*((term S B:ℝ)+4*(term P B:ℝ)) := by
      rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro B _;ring
    _ ≤ _ := sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (by exact_mod_cast split B hB)
      (show 0≤w B from prod_nonneg (fun i _ => hx i)))
  change 0≤∑B∈Q,w B*(4*(balance F B a:ℝ)) at tot
  simp_rw [show ∀B, w B*(4*(balance F B a:ℝ))=4*(w B*(balance F B a:ℝ)) from fun B => by ring] at tot
  rw [←mul_sum] at tot
  apply sub_nonneg.mp
  rw [point_excess F sub m w a]
  have cut : (∑B∈U.powersetCard m,w B*(if a∈B then 0 else (balance F B a:ℝ))) =
      ∑B∈Q,w B*(balance F B a:ℝ) := by
    dsimp only [Q];rw [sum_filter];apply sum_congr rfl;intro B _
    by_cases h:a∈B <;> simp [h]
  rw [cut];linarith
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Count high rows by the distinct principal cores visible outside the chosen core. -/
theorem core_count (D : Finset (Finset α)) (W : Finset α) (a : α) (K : α→Finset α)
    (extensive : ∀z,z∈K z) (least : ∀X∈D,∀z∈X,K z⊆X)
    (realized : ∀X∈D,∀z∈X,K z∈D) (maximal : ∀X∈D,∀z∈X,K a⊆K z → K z=K a)
    (base : Finset (Finset α)) (hb : ∀Y∈base,Y∈D ∧ Y⊆K a ∧ a∉Y)
    (active : (column (trace D W) a).Nonempty) :
    ∃t≤(W\K a).card, (column (trace D W) a).card≤2^t ∧
      base.card+t≤((trace D W).filter (a∉·)).card := by
  classical
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  let V := (W\K a).filter (fun i => ∃X∈H,i∈X)
  let T := V.image K
  have hsub (X) (hX:X∈H) : X⊆W := (mem_filter.mp (mem_filter.mp hX).1).2
  have hD (X) (hX:X∈H) : X∈D := (mem_filter.mp (mem_filter.mp hX).1).1
  have contains (X) (hX:X∈H) : K a⊆X := least X (hD _ hX) a (mem_filter.mp hX).2
  obtain ⟨X₀,h₀⟩ := active
  have kw : K a⊆W := (contains X₀ h₀).trans (hsub X₀ h₀)
  have tv : T.card≤(W\K a).card := card_image_le.trans (card_le_card (filter_subset _ _))
  have inT (X) (hx:X∈H) : (X\K a).image K⊆T := by
    apply image_subset_image
    intro i hi
    obtain ⟨ix,nk⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub _ hx ix,nk⟩,X,hx,ix⟩
  have incl (X) (hx:X∈H) (Y) (hy:Y∈H) (eq : (X\K a).image K=(Y\K a).image K) : X⊆Y := by
    intro i ix
    by_cases ik : i∈K a
    · exact contains _ hy ik
    · have hit : K i∈(Y\K a).image K := eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨ix,ik⟩)
      obtain ⟨j,jy,e⟩ := mem_image.mp hit
      exact (least Y (hD _ hy) j (mem_sdiff.mp jy).1) (e ▸ extensive i)
  have hc : H.card≤T.powerset.card := by
    apply card_le_card_of_injOn (fun X => (X\K a).image K)
    · exact fun X hx => mem_powerset.mpr (inT _ hx)
    · intro X hx Y hy h
      exact Subset.antisymm (incl _ hx _ hy h) (incl _ hy _ hx h.symm)
  rw [card_powerset] at hc
  have outside (Y) (hy:Y∈T) : ∃i∈Y,i∉K a := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    exact ⟨i,extensive i,(mem_sdiff.mp (mem_filter.mp hi).1).2⟩
  have lowT : T⊆L := by
    intro Y hy
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    obtain ⟨outside,⟨X,hX,ix⟩⟩:=mem_filter.mp hi
    have d := realized X (hD _ hX) i ix
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨d,(least X (hD _ hX) i ix).trans (hsub _ hX)⟩,?_⟩
    intro ak
    have same := maximal X (hD _ hX) i ix (least _ d a ak)
    exact (mem_sdiff.mp outside).2 (same ▸ extensive i)
  have lowB : base⊆L := fun Y hy => mem_filter.mpr ⟨mem_filter.mpr ⟨(hb Y hy).1,(hb Y hy).2.1.trans kw⟩,(hb Y hy).2.2⟩
  have dis : Disjoint base T := disjoint_left.mpr (by
    intro Y hY yT
    obtain ⟨i,iy,no⟩:=outside Y yT
    exact no ((hb _ hY).2.1 iy))
  have lo := card_le_card (union_subset lowB lowT)
  rw [card_union_of_disjoint dis] at lo
  exact ⟨T.card,tv,hc,lo⟩

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- The least row through an active point, with a singleton convention at inactive points. -/
noncomputable def principal (D : Finset (Finset α)) (a : α) : Finset α :=
  if h : (column D a).Nonempty then
    Classical.choose ((column D a).exists_min_image Finset.card h)
  else {a}

lemma properties (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (a : α) :
    a∈principal D a ∧ ∀X∈D,a∈X → principal D a∈D ∧ principal D a⊆X := by
  classical
  by_cases hit : (column D a).Nonempty
  · let E := (column D a).exists_min_image Finset.card hit
    have min := Classical.choose_spec E
    have p : principal D a=Classical.choose E := dif_pos hit
    rw [p]
    obtain ⟨eD,ae⟩ := mem_filter.mp min.1
    refine ⟨ae,?_⟩
    intro X hX ax
    have h : Classical.choose E ∩ X∈column D a := mem_filter.mpr ⟨meet _ eD _ hX,mem_inter.mpr ⟨ae,ax⟩⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (min.2 _ h)
    exact ⟨eD,eq ▸ inter_subset_right⟩
  · rw [principal,dif_neg hit]
    exact ⟨mem_singleton_self _,fun X hX ax => (hit ⟨X,mem_filter.mpr ⟨hX,ax⟩⟩).elim⟩

/-- A maximal core with four points, or a non-atomic maximal core with three,
makes its coordinate good separately on every five-window. -/
theorem maximal_core_score (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (bot : ∅∈D)
    (a : α) (maximal : ∀X∈D,∀z∈X,principal D a⊆principal D z → principal D z=principal D a)
    (shape : 4≤(principal D a).card ∨ 3≤(principal D a).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂principal D a)
    (W : Finset α) (size : W.card=5) : 0≤score (trace D W) a := by
  classical
  let K := principal D
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  have tot : H.card+L.card=(trace D W).card := card_filter_add_card_filter_not _
  change 0≤((trace D W).card:ℤ)-2*(H.card:ℤ)
  by_cases nh : H.Nonempty
  · obtain ⟨X,hX⟩:=nh
    have nh : H.Nonempty := ⟨X,hX⟩
    obtain ⟨xl,xin⟩ := mem_filter.mp hX
    obtain ⟨xd,xw⟩ := mem_filter.mp xl
    have least (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i⊆Y := ((properties D meet i).2 Y hy iy).2
    have real (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i∈D := ((properties D meet i).2 Y hy iy).1
    have eng := core_count D W a K (fun z => (properties D meet z).1) least real maximal
    have c : (W\K a).card=5-(K a).card := by rw [card_sdiff_of_subset ((least _ xd _ xin).trans xw),size]
    rcases shape with large|⟨medium,Y,yD,yne,ss⟩
    · obtain ⟨t,ht,hp,hl⟩ := eng {∅} (fun T h => by
        obtain rfl:=mem_singleton.mp h;exact ⟨bot,empty_subset _,notMem_empty _⟩) nh
      change 4≤(K a).card at large
      rw [c] at ht; simp only [card_singleton] at hl
      change H.card≤2^t at hp;change 1+t≤L.card at hl
      have small : t≤1 := by omega
      interval_cases t <;> omega
    · have away : a∉Y := fun ay => (ss.not_ge (least Y yD a ay))
      obtain ⟨t,ht,hp,hl⟩ := eng {∅,Y} (fun T h => by
        rcases mem_insert.mp h with e|e
        · subst T;exact ⟨bot,empty_subset _,notMem_empty _⟩
        · obtain rfl := mem_singleton.mp e;exact ⟨yD,ss.le,away⟩) nh
      change 3≤(K a).card at medium
      have two : ({∅,Y}:Finset (Finset α)).card=2 := by simp [yne.ne_empty.symm]
      rw [c] at ht;rw [two] at hl
      change H.card≤2^t at hp;change 2+t≤L.card at hl
      have small : t≤2 := by omega
      interval_cases t <;> omega
  · have cz : H.card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp nh]
    omega
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

private theorem mass_by_level (W : Finset α) (G : Finset (Finset α)) (wu : W.card ≤4)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G) :
    0 ≤ ∑X∈G,((W.card:ℤ)-2*(X.card:ℤ)) := by
  classical
  let lvl (k:ℕ) := G.filter (fun X => X.card=k)
  have hk (k) : (lvl k).card≤W.card.choose k := by
    rw [←card_powersetCard]
    refine card_le_card (fun X hx => mem_powersetCard.mpr ⟨sub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have z : lvl 0={∅} := by ext X;by_cases e:X=∅ <;> simp [lvl,e,bot]
  have o : lvl 1=W.powersetCard 1 := by
    ext X;constructor
    · intro h;exact mem_powersetCard.mpr ⟨sub X (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨xw,xd⟩:=mem_powersetCard.mp h
      obtain ⟨i,rfl⟩:=card_eq_one.mp xd
      exact mem_filter.mpr ⟨sing _ (xw (mem_singleton_self _)),card_singleton _⟩
  have sum := sum_fiberwise_of_maps_to (s:=G) (g:=fun X:Finset α => X.card)
    (f:=fun X:Finset α => (W.card:ℤ)-2*(X.card:ℤ)) (t:=range 5)
    (fun X hX => mem_range.mpr (by have := card_le_card (sub _ hX);omega))
  have eq : ∑ X∈G,((W.card:ℤ)-2*(X.card:ℤ)) =
      ∑k∈range 5,((lvl k).card:ℤ)*((W.card:ℤ)-2*(k:ℤ)) := by
    rw [←sum]
    apply sum_congr rfl;intro k _
    trans ∑ _X∈lvl k, ((W.card:ℤ)-2*(k:ℤ))
    · apply sum_congr rfl;intro X hx;rw [(mem_filter.mp hx).2]
    · simp [mul_sub]
  rw [eq]
  have zero : (lvl 0).card=1 := by rw [z,card_singleton]
  have one : (lvl 1).card=W.card := by rw [o,card_powersetCard,Nat.choose_one_right]
  have two:=hk 2;have three:=hk 3;have four:=hk 4
  simp only [sum_range_succ,sum_range_zero,zero_add,zero,one]
  generalize hw : W.card=t at wu two three four ⊢
  interval_cases t
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤1 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤3 at two
    change (lvl 3).card≤1 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤6 at two
    change (lvl 3).card≤4 at three
    change (lvl 4).card≤1 at four
    norm_num;omega

theorem small_scores (W : Finset α) (G : Finset (Finset α)) (wc : W.card≤5)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G)
    (meet : ∀X∈G,∀Y∈G,X∩Y∈G) :
    0≤∑i∈W, score G i := by
  by_cases five : W.card=5
  · apply five_mass_lift _ W G five sub bot sing meet
    intro L z o cl
    exact Previous.five_point_complement_average (T:=univ) L (by decide) (fun _ _ => subset_univ _) cl z (fun i _=>o i)
  have row (i) : ((column G i).card:ℤ) = ∑X∈G,(if i∈X then (1:ℤ) else 0) := by rw [←sum_filter];simp [column]
  have col (X) (hX:X∈G) : (∑i∈W,(if i∈X then (1:ℤ) else 0))=(X.card:ℤ) := by
    rw [←sum_filter]
    have eq : W.filter (·∈X)=X := by ext j;simp only [mem_filter];exact ⟨And.right,fun h=>⟨sub _ hX h,h⟩⟩
    simp [eq]
  simp_rw [score,row]
  rw [sum_sub_distrib,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul]
  have mass := mass_by_level W G (by omega) sub bot sing
  rw [sum_sub_distrib,←mul_sum] at mass
  simp only [sum_const,nsmul_eq_mul] at mass
  rwa [sum_congr rfl col,mul_comm (W.card:ℤ)]
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Collapse disjoint atoms to representatives. Only atoms completely visible
in the window can occur; all other visible representatives have positive score. -/
theorem atom_window (U : Finset α) (D : Finset (Finset α)) (r : α→α)
    (rep : ∀i∈U,r i∈U ∧ r (r i)=r i)
    (saturated : ∀X∈D,∀i∈U,i∈X ↔ r i∈X)
    (atoms : ∀i∈U,U.filter (fun j => r j=r i)∈D)
    (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (W : Finset α) (wu : W⊆U) (wc : W.card≤5) :
    0≤∑i∈W, (if r i=i then (1:ℤ) else 0)*score (trace D W) i := by
  classical
  let G := trace D W
  let L := G.image (fun X => X.image r)
  let J := W.filter (fun i => r i=i)
  let T := J.filter (fun i => ∃X∈G,i∈X)
  have gu (X) (hx:X∈G) : X⊆U := (mem_filter.mp hx).2.trans wu
  have member (X) (hx:X∈G) (i) (iu:i∈U) : r i∈X.image r ↔ i∈X := by
    constructor
    · intro h;obtain ⟨j,jx,eq⟩:=mem_image.mp h
      exact (saturated _ (mem_filter.mp hx).1 _ iu).mpr (eq ▸ (saturated _ (mem_filter.mp hx).1 _ (gu X hx jx)).mp jx)
    · exact mem_image_of_mem _
  have inj : Set.InjOn (fun X : Finset α => X.image r) ↑G := by
    intro X hx Y hy eq
    change X.image r=Y.image r at eq
    ext i
    by_cases iu : i∈U
    · rw [←member X hx i iu,←member Y hy i iu,eq]
    · exact ⟨fun h => (iu (gu _ hx h)).elim,fun h => (iu (gu _ hy h)).elim⟩
  have su (A) (ha:A∈L) : A⊆T := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    intro i hi
    obtain ⟨j,jx,rfl⟩:=mem_image.mp hi
    have ju := gu X hX jx
    have x := (saturated _ (mem_filter.mp hX).1 _ ju).mp jx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hX).2 x,(rep _ ju).2⟩,X,hX,x⟩
  have tl : T.card≤5 := (card_le_card ((filter_subset _ _).trans (filter_subset _ _):T⊆W)).trans wc
  have zero : ∅∈G := mem_filter.mpr ⟨bot,empty_subset _⟩
  have zero' : ∅∈L := mem_image.mpr ⟨∅,zero,image_empty _⟩
  have sing (i) (it:i∈T) : {i}∈L := by
    obtain ⟨ij,⟨X,hX,ix⟩⟩:=mem_filter.mp it
    obtain ⟨iw,ri⟩:=mem_filter.mp ij
    let A := U.filter (fun j => r j=r i)
    have hit : A⊆X := by
      intro j hj
      obtain ⟨ju,e⟩:=mem_filter.mp hj
      exact (saturated _ (mem_filter.mp hX).1 _ ju).mpr (e ▸ ri.symm ▸ ix)
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨atoms i (wu iw),hit.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_singleton.mpr ((mem_filter.mp hy).2.trans ri)
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨wu iw,rfl⟩,ri.trans (mem_singleton.mp h).symm⟩
  have closed (A) (ha:A∈L) (B) (hb:B∈L) : A∩B∈L := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hb
    refine mem_image.mpr ⟨X∩Y,mem_filter.mpr ⟨meet _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1,
      inter_subset_left.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).1,mem_image_of_mem _ (mem_inter.mp hy).2⟩
    · intro h;obtain ⟨y,yx,rfl⟩:=mem_image.mp (mem_inter.mp h).1
      exact mem_image_of_mem _ (mem_inter.mpr ⟨yx,(member Y hY y (gu X hX yx)).mp (mem_inter.mp h).2⟩)
  have sc (i) (it:i∈T) : score L i=score G i := by
    obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp it).1
    rw [score_as_sum,score_as_sum]
    dsimp only [L]
    rw [sum_image inj]
    apply sum_congr rfl;intro X hX
    have e : i∈X.image r ↔ i∈X := by simpa only [ri] using member X hX i (wu iw)
    simp only [e]
  have good := small_scores T L tl su zero' sing closed
  have trg : ∑i∈W,(if r i=i then (1:ℤ) else 0)*score (trace D W) i=∑i∈J,score G i := by
    dsimp only [J];rw [sum_filter];apply sum_congr rfl;intro i _;by_cases e:r i=i <;> simp [e,G]
  rw [trg]
  apply good.trans
  rw [sum_congr rfl sc]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i ij no
  have zeroCol : column G i=∅ := eq_empty_iff_forall_notMem.mpr
    (fun X h => no (mem_filter.mpr ⟨ij,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  simp [score,zeroCol]
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [LinearOrder α]

/-- Common witnesses for all independent coefficients when the complement
system contains no forced singleton point. -/
theorem no_sink_weights (U : Finset α) (D : Finset (Finset α)) (ne : U.Nonempty)
    (sub : ∀X∈D,X⊆U) (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (free : ∀i∈U,∀j∈U,i≠j → {j}∈D → ¬(∀X∈D,i∈X → j∈X)) :
    ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 →
      0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
  classical
  let K := principal D
  have ext' (i) : i∈K i := (properties D meet i).1
  have least (X) (hx:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 X hx ix).2
  have realized (X) (hx:X∈D) (i) (ix:i∈X) : K i∈D := ((properties D meet i).2 X hx ix).1
  have singleWeight (i) (iu:i∈U) (win : ∀W⊆U,W.card=5 → 0≤score (trace D W) i) :
      ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 → 0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
    refine ⟨fun j => if j=i then 1 else 0,⟨i,iu,by simp⟩,?_⟩
    intro W wu wc
    by_cases iw:i∈W <;> simp [Nat.cast_ite,ite_mul,iw,win W wu wc]
  by_cases full : ∀i∈U,∃X∈D,i∈X
  swap
  · push Not at full
    obtain ⟨i,iu,abs⟩:=full
    apply singleWeight i iu
    intro W _ _
    have col : column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h => abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,col]
  have kd (i) (iu:i∈U) : K i∈D := by obtain ⟨X,xd,ix⟩:=full i iu;exact realized _ xd _ ix
  let Max (i:α) := ∀X∈D,∀z∈X,K i⊆K z → K z=K i
  let Shape (i:α) := 4≤(K i).card ∨ 3≤(K i).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K i
  by_cases ready : ∃i∈U,Max i ∧ Shape i
  · obtain ⟨i,iu,mx,sh⟩:=ready
    exact singleWeight i iu (fun W _ wc => maximal_core_score D meet bot i mx sh W wc)
  have atom (i) (iu:i∈U) (Y) (yD:Y∈D) (ypos:Y.Nonempty) (yk:Y⊆K i) : Y=K i := by
    let A := U.filter (fun j => K i⊆K j)
    have ai : i∈A := mem_filter.mpr ⟨iu,Subset.rfl⟩
    obtain ⟨z,za,big⟩ := A.exists_max_image (fun j => (K j).card) ⟨i,ai⟩
    obtain ⟨zu,iz⟩ := mem_filter.mp za
    have mz : Max z := by
      intro X xd j jx zj
      exact eq_of_subset_of_card_le zj (big j (mem_filter.mpr ⟨sub X xd jx,iz.trans zj⟩)) |>.symm
    have no : ¬Shape z := fun sh => ready ⟨z,zu,mz,sh⟩
    have yz := yk.trans iz
    by_contra neq
    have yz' : Y⊂K z := ssubset_of_subset_of_ne yz (fun eq => neq (Subset.antisymm yk (eq.symm ▸ iz)))
    have small : (K z).card≤2 := by
      by_contra! hi
      exact no (Or.inr ⟨hi,Y,yD,ypos,yz'⟩)
    have ones : Y.card=1 := by have := card_lt_card yz';have := card_pos.mpr ypos;omega
    obtain ⟨j,rfl⟩:=card_eq_one.mp ones
    have jz : j∈K z := yz (mem_singleton_self _)
    have zj : z≠j := by
      intro e;subst z
      exact yz'.not_ge (least _ yD _ (mem_singleton_self _))
    exact (free z zu j (sub _ (kd _ zu) jz) zj yD) (fun X xd zx => least _ xd _ zx jz)
  have same (i) (iu:i∈U) (j) (ji:j∈K i) : K j=K i :=
    atom i iu (K j) (kd _ (sub _ (kd i iu) ji)) ⟨j,ext' j⟩ (least _ (kd i iu) _ ji)
  let r (i:α) := (K i).min' ⟨i,ext' i⟩
  have inK (i) : r i∈K i := min'_mem _ _
  have congrK (i j) (h:K i=K j) : r i=r j := by dsimp [r];congr 1
  have repr (i) (iu:i∈U) : r i∈U ∧ r (r i)=r i :=
    ⟨sub _ (kd i iu) (inK i),congrK _ _ (same _ iu _ (inK i))⟩
  have eqcore (i j) (iu:i∈U) (ju:j∈U) : r i=r j ↔ K i=K j := by
    refine ⟨?_,congrK i j⟩
    intro e
    exact (same _ iu _ (inK i)).symm.trans ((congrArg K e).trans (same _ ju _ (inK j)))
  have sat (X) (xD:X∈D) (i) (iu:i∈U) : i∈X ↔ r i∈X := by
    refine ⟨fun h => least _ xD _ h (inK i),?_⟩
    intro h
    exact least _ xD _ h ((same i iu _ (inK i)).symm ▸ ext' i)
  have atomD (i) (iu:i∈U) : U.filter (fun j => r j=r i)∈D := by
    have eq : U.filter (fun j => r j=r i)=K i := by
      ext j;constructor
      · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h;exact (eqcore j i ju iu).mp e ▸ ext' j
      · intro h;exact mem_filter.mpr ⟨sub _ (kd i iu) h,congrK _ _ (same _ iu _ h)⟩
    exact eq ▸ kd _ iu
  obtain ⟨i,iu⟩:=ne
  refine ⟨fun j => if r j=j then 1 else 0,⟨r i,(repr i iu).1,by simp [(repr i iu).2]⟩,?_⟩
  intro W wu wc
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    atom_window U D r repr sat atomD bot meet W wu wc.le

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [LinearOrder α]

/-- In codimension five, if no present coatom is forced by any other coordinate,
one coordinate works for each independently nonnegative layer-coefficient assignment. -/
theorem no_forced_coatom (U : Finset α) (F : Finset (Finset α)) (m : ℕ)
    (size : U.card=m+5) (top : U∈F) (sub : ∀A∈F,A⊆U)
    (union : ∀A∈F,∀B∈F,A∪B∈F)
    (free : ∀i∈U,∀j∈U,i≠j → U.erase j∈F → ¬(∀A∈F,i∉A → j∉A))
    (c : Finset α→ℝ) (hc : ∀B,0≤c B) :
    ∃k∈U,(∑A∈F.filter (k∉·),∑B∈A.powersetCard m,c B) ≤
      ∑A∈F.filter (k∈·),∑B∈(A.erase k).powersetCard m,c B := by
  let D := complementFamily U F
  have dd (X) (hX:X∈D) : X⊆U := by obtain ⟨A,_,rfl⟩:=mem_image.mp hX;exact sdiff_subset
  have dn (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (sg:{j}∈D) :
      ¬(∀X∈D,i∈X→j∈X) := by
    intro link
    obtain ⟨A,hA,eq⟩:=mem_image.mp sg
    have r := congrArg (fun T:Finset α => U\T) eq
    simp [sdiff_sdiff_eq_sdiff_union (sub A hA),sdiff_singleton_eq_erase] at r
    exact free i iu j ju ij (r ▸ hA) (fun A hA ai =>
      (mem_sdiff.mp (link (U\A) (mem_image.mpr ⟨_,hA,rfl⟩) (mem_sdiff.mpr ⟨iu,ai⟩))).2)
  obtain ⟨w,pos,score⟩ := no_sink_weights U D (card_pos.mp (by omega)) dd (complement_empty top) (complement_closed union) dn
  apply weighted_transfer_nonzero F sub m w pos _ c hc
  intro B hB
  obtain ⟨bu,bc⟩:=mem_powersetCard.mp hB
  apply (score (U\B) sdiff_subset (by rw [card_sdiff_of_subset bu,size,bc];omega)).trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z:ℤ => (w i:ℤ)*z) (complement_score sub bu (mem_sdiff.mp hi).1)
end OMA.CommonSink
#print axioms OMA.CommonSink.common_coatom
#print axioms OMA.CommonSink.fixed_rank
#print axioms OMA.CommonSink.uniform_five
#print axioms OMA.SevenSinks.counterexample_forces_low
#print axioms OMA.CommonSink.combined_rank
#print axioms OMA.CommonSink.maximal_core_score
#print axioms OMA.CommonSink.no_forced_coatom
