import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
/-! Exact five-point star trace inequalities for at most one named forced sink. 
The 91 layouts use one membership split and 92 affine certificates. The
arithmetic checker is the same one used in the earlier three-missing cases. -/

namespace OMA.FivePartner
open Finset

def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
def v (D : Finset (Finset (Fin 5))) (s : ℕ) : ℤ := if mask s∈D then 1 else 0
theorem vlo (D : Finset (Finset (Fin 5))) (s : ℕ) : 0 ≤ v D s := by unfold v; split <;> decide
theorem vhi (D : Finset (Finset (Fin 5))) (s : ℕ) : v D s ≤ 1 := by unfold v; split <;> decide
theorem vmeet (D : Finset (Finset (Fin 5))) (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (s t : ℕ) :
    v D s + v D t ≤ 1 + v D (s &&& t) := by
  have e : mask (s &&& t)= mask s ∩ mask t := by
    ext i; simp [mask,Nat.testBit_and]
  by_cases hs : mask s∈D
  · by_cases ht : mask t∈D
    · simp [v,hs,ht,e,closed _ hs _ ht]
    · have := vlo D (s &&& t); simpa [v,hs,ht] using this
  · have h1 := vlo D (s &&& t)
    have h2 := vhi D t
    simp only [v,hs,if_false] at *
    omega
end OMA.FivePartner

namespace OMA.ThreeReplay
open Finset OMA.FivePartner
abbrev I := Fin 32
/-- Each row is an affine inequality in the 32 membership indicators. -/
inductive Row where
  | const | lo (i : I) | hi (i : I) | yes (i : I) | no (i : I) | meet (i j k : I)
  deriving DecidableEq, Repr

def Row.c : Row → ℤ
  | .const | .hi _ | .meet .. => 1
  | .yes _ => -1
  | _ => 0

def delta (i j : I) : ℤ := if j=i then 1 else 0
def Row.a (r : Row) (j : I) : ℤ := match r with
  | .const => 0
  | .lo i | .yes i => delta i j
  | .hi i | .no i => -delta i j
  | .meet i l k => delta k j - delta i j - delta l j

def Row.ok (yes no : ℕ) : Row → Bool
  | .yes i => yes.testBit i.val
  | .no i => no.testBit i.val
  | .meet i j k => k.val == (i.val &&& j.val)
  | _ => true

def Aff (c : ℤ) (a : I → ℤ) (x : I → ℤ) : ℤ := c + ∑ j, a j * x j
theorem delta_sum (i : I) (x : I → ℤ) : (∑ j,delta i j * x j)=x i := by
  simp [delta,ite_mul]
theorem row_sound (yes no : ℕ) (D : Finset (Finset (Fin 5)))
    (py : ∀ i : I, yes.testBit i.val=true → mask i.val ∈ D)
    (pn : ∀ i : I, no.testBit i.val=true → mask i.val ∉ D)
    (meet : ∀ X∈D,∀Y∈D,X∩Y∈D) (r : Row) (ok : r.ok yes no) :
    0 ≤ Aff r.c r.a (fun j => v D j.val) := by
  cases r with
  | const => simp [Aff,Row.c,Row.a]
  | lo i => simpa [Aff, Row.c, Row.a,delta_sum] using vlo D i.val
  | hi i =>
    simp [Aff, Row.c,Row.a, neg_mul,sum_neg_distrib,delta_sum]
    have := vhi D i.val
    omega
  | yes i =>
    change yes.testBit i.val = true at ok
    simp only [Aff,Row.c,Row.a,delta_sum]
    simp [v,py i ok]
  | no i =>
    change no.testBit i.val = true at ok
    simp only [Aff,Row.c,Row.a,neg_mul,sum_neg_distrib,delta_sum]
    simp [v,pn i ok]
  | meet i j k =>
    have hk : k.val = (i.val &&& j.val) := beq_iff_eq.mp ok
    simp only [Aff,Row.c,Row.a,sub_mul,sum_sub_distrib,delta_sum]
    rw [hk]
    have := vmeet D meet i.val j.val
    omega

abbrev Terms := List (ℕ × Row)
def total (ts : Terms) (f : Row → ℤ) : ℤ :=
  (ts.map (fun t => (t.1 : ℤ)* f t.2)).sum

theorem total_eval (ts : Terms) (x : I → ℤ) :
    Aff (total ts Row.c) (fun j => total ts (fun r => r.a j)) x =
      total ts (fun r => Aff r.c r.a x) := by
  induction ts with
  | nil => simp [total,Aff]
  | cons t ts ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    unfold Aff at ih ⊢
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc] at ih ⊢
    linarith

theorem from_certificate (yes no : ℕ) (D : Finset (Finset (Fin 5)))
    (py : ∀ i : I, yes.testBit i.val=true → mask i.val ∈ D)
    (pn : ∀ i : I, no.testBit i.val=true → mask i.val ∉ D)
    (meet : ∀ X∈D,∀Y∈D,X∩Y∈D) (score : I → ℤ) (scale : ℕ) (ts : Terms)
    (pos : 0 < scale) (valid : ts.all (fun t => t.2.ok yes no))
    (hc : total ts Row.c = 0)
    (ha : ∀ j, total ts (fun r => r.a j)=(scale : ℤ)*score j) :
    0 ≤ ∑ j,score j*v D j.val := by
  have nn : 0 ≤ total ts (fun r => Aff r.c r.a (fun j => v D j.val)) := by
    clear hc ha
    induction ts with
    | nil => simp [total]
    | cons t ts ih =>
      simp only [List.all_cons,Bool.and_eq_true] at valid
      simp only [total,List.map_cons,List.sum_cons]
      exact add_nonneg (mul_nonneg (by positivity) (row_sound yes no D py pn meet t.2 valid.1)) (ih valid.2)
  rw [←total_eval,hc] at nn
  simp only [Aff,zero_add,ha,mul_assoc,← mul_sum] at nn
  exact nonneg_of_mul_nonneg_right nn (by exact_mod_cast pos)

end OMA.ThreeReplay

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
inductive Role where | source | center | low | high | unused deriving DecidableEq, Repr, BEq

def role (s c l h i : ℕ) : Role :=
  if i<s then .source else if i<s+c then .center else if i<s+c+l then .low else if i<s+c+l+h then .high else .unused

def wt : Role → ℤ
  | .source => 23 | .center => 6 | .low => 12 | .high => 11 | .unused => 0

def forceYes (r : Fin 5→Role) (z : ℕ) : Bool :=
  z==0 || (List.finRange 5).any (fun i => (r i==.center || r i==.low || r i==.high) && z==2^i.val)
  || (List.finRange 5).any (fun i => r i==.center && (List.finRange 5).any
      (fun j => (r j==.source || r j==.high) && z==(2^i.val+2^j.val)))

def forceNo (r : Fin 5→Role) (z : ℕ) : Bool :=
  (List.finRange 5).any (fun i => z.testBit i.val && (r i==.unused ||
    (r i==.source && ! (List.finRange 5).any (fun j => r j==.center && z.testBit j.val))))
  || (List.finRange 5).any (fun i => r i==.center && (List.finRange 5).any
      (fun j => r j==.low && z==(2^i.val+2^j.val)))

def coeff (r : Fin 5→Role) (z : ℕ) := ∑i:Fin 5, wt (r i)*(if z.testBit i.val then (-1:ℤ) else 1)

def Result (s c l h : ℕ) : Prop :=
  let r := fun i : Fin 5 => role s c l h i.val
  ∀ D:Finset (Finset (Fin 5)), (∀j:I,forceYes r j.val=true → mask j.val∈D) →
      (∀j:I,forceNo r j.val=true → mask j.val∉D) →
      (∀X∈D,∀Y∈D,X∩Y∈D) → 0≤∑j:I,coeff r j.val*v D j.val
end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window0 : Result 0 0 0 0 := by
  let r := fun i : Fin 5 => role 0 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∈D := by
    intro j hj
    simp at hj
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := []
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window7 : Result 0 0 1 1 := by
  let r := fun i : Fin 5 => role 0 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311520:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311520:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(23,.yes 0),(1,.hi 1),(1,.yes 2),(23,.hi 3),(23,.lo 4),(1,.no 5),(1,.lo 6),(23,.no 7),(23,.lo 8),(1,.no 9),(1,.lo 10),(23,.no 11),(23,.lo 12),(1,.no 13),(1,.lo 14),(23,.no 15),(23,.lo 16),(1,.no 17),(1,.lo 18),(23,.no 19),(23,.lo 20),(1,.no 21),(1,.lo 22),(23,.no 23),(23,.lo 24),(1,.no 25),(1,.lo 26),(23,.no 27),(23,.lo 28),(1,.no 29),(1,.lo 30),(23,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window14 : Result 0 0 2 3 := by
  let r := fun i : Fin 5 => role 0 0 2 3 i.val
  intro D py pn meet
  let co : List ℤ := [57,33,33,9,35,11,11,-13,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,13,-11,-11,-35,-9,-33,-33,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(57,.yes 0),(33,.yes 1),(33,.yes 2),(8,.hi 3),(35,.yes 4),(1,.hi 6),(35,.yes 8),(8,.hi 15),(35,.yes 16),(8,.meet 22 21 20),(27,.meet 23 15 7),(9,.meet 26 25 24),(17,.meet 27 7 3),(9,.meet 27 13 9),(3,.meet 27 21 17),(3,.meet 27 22 18),(3,.meet 27 23 19),(5,.meet 28 23 20),(2,.meet 28 25 24),(2,.meet 28 26 24),(1,.hi 29),(11,.meet 29 7 5),(2,.meet 29 11 9),(11,.meet 29 14 12),(8,.meet 29 19 17),(12,.meet 30 7 6),(11,.meet 30 11 10),(2,.meet 30 13 12),(8,.meet 30 19 18),(57,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window21 : Result 0 1 0 0 := by
  let r := fun i : Fin 5 => role 0 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(6,.yes 0),(6,.hi 1),(6,.lo 2),(6,.no 3),(6,.lo 4),(6,.no 5),(6,.lo 6),(6,.no 7),(6,.lo 8),(6,.no 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(6,.lo 14),(6,.no 15),(6,.lo 16),(6,.no 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(6,.lo 22),(6,.no 23),(6,.lo 24),(6,.no 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(6,.lo 30),(6,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window28 : Result 0 1 1 2 := by
  let r := fun i : Fin 5 => role 0 1 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [40,28,16,4,18,6,-6,-18,18,6,-6,-18,-4,-16,-28,-40,40,28,16,4,18,6,-6,-18,18,6,-6,-18,-4,-16,-28,-40]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (823:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (823:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441352:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441352:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(40,.yes 0),(28,.yes 1),(16,.yes 2),(14,.no 3),(18,.yes 4),(6,.yes 5),(6,.hi 6),(18,.yes 8),(6,.yes 9),(6,.hi 10),(18,.meet 11 7 3),(4,.hi 12),(16,.hi 13),(28,.hi 14),(40,.hi 15),(40,.lo 16),(28,.lo 17),(16,.lo 18),(4,.lo 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(4,.no 28),(16,.no 29),(28,.no 30),(40,.no 31),(14,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window35 : Result 0 1 4 0 := by
  let r := fun i : Fin 5 => role 0 1 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [54,42,30,18,30,18,6,-6,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,6,-6,-18,-30,-18,-30,-42,-54]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  by_cases hb7 : mask 7∈D
  ·
    have hY : ∀ j:I, (65943:ℕ).testBit j.val=true → mask j.val∈D := by
      have h : ∀ j:I, (65943:ℕ).testBit j.val=true → forceYes r j.val=true ∨ j.val=7 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact py j h
      · simpa only [h] using (show mask 7 ∈ D from hb7)
    have hN : ∀ j:I, (40:ℕ).testBit j.val=true → mask j.val∉D := by
      have h : ∀ j:I, (40:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
      intro j hj
      exact pn j (h j hj)
    let ts : Terms := [(54,.yes 0),(42,.yes 1),(30,.yes 2),(24,.no 3),(30,.yes 4),(24,.no 5),(12,.hi 6),(30,.yes 8),(18,.lo 9),(6,.hi 10),(6,.meet 11 7 3),(12,.hi 12),(6,.meet 13 7 5),(18,.hi 15),(30,.yes 16),(12,.lo 17),(6,.meet 19 7 3),(6,.lo 20),(6,.meet 21 7 5),(18,.meet 22 7 6),(18,.hi 23),(6,.lo 24),(6,.meet 25 23 17),(12,.meet 26 15 10),(6,.meet 26 23 18),(30,.meet 27 7 3),(18,.meet 28 14 12),(30,.meet 29 7 5),(42,.hi 30),(54,.hi 31),(96,.yes 7),(6,.const)]
    apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel
  ·
    have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
      have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
      intro j hj
      exact py j (h j hj)
    have hN : ∀ j:I, (131712:ℕ).testBit j.val=true → mask j.val∉D := by
      have h : ∀ j:I, (131712:ℕ).testBit j.val=true → forceNo r j.val=true ∨ j.val=7 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact pn j h
      · simpa only [h] using (show mask 7 ∉ D from hb7)
    let ts : Terms := [(54,.yes 0),(42,.yes 1),(30,.yes 2),(18,.lo 3),(30,.yes 4),(18,.lo 5),(30,.yes 8),(6,.no 9),(30,.yes 16),(6,.no 17),(6,.meet 22 14 6),(18,.meet 23 15 7),(6,.meet 25 23 17),(6,.meet 26 14 10),(6,.meet 26 22 18),(6,.meet 27 13 9),(12,.meet 27 15 11),(6,.meet 27 21 17),(6,.meet 27 23 19),(6,.meet 28 14 12),(6,.meet 28 22 20),(6,.meet 28 26 24),(18,.meet 29 11 9),(12,.meet 29 19 17),(42,.hi 30),(54,.hi 31),(24,.no 7)]
    apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window42 : Result 1 0 1 1 := by
  let r := fun i : Fin 5 => role 1 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2829625512:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2829625512:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(22,.yes 2),(24,.no 3),(24,.yes 4),(22,.no 5),(46,.no 7),(46,.lo 8),(22,.lo 10),(24,.no 11),(24,.lo 12),(22,.no 13),(46,.no 15),(46,.lo 16),(22,.lo 18),(24,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(46,.lo 24),(22,.lo 26),(24,.no 27),(24,.lo 28),(22,.no 29),(46,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window49 : Result 1 0 3 1 := by
  let r := fun i : Fin 5 => role 1 0 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [70,24,46,0,46,0,22,-24,46,0,22,-24,22,-24,-2,-48,48,2,24,-22,24,-22,0,-46,24,-22,0,-46,0,-46,-24,-70]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179904:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179904:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(70,.yes 0),(24,.lo 1),(46,.yes 2),(46,.yes 4),(22,.lo 6),(24,.no 7),(46,.yes 8),(22,.lo 10),(24,.no 11),(22,.lo 12),(24,.no 13),(2,.hi 14),(48,.no 15),(48,.yes 16),(2,.lo 17),(24,.lo 18),(22,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(24,.lo 24),(22,.no 25),(46,.no 27),(46,.no 29),(24,.hi 30),(70,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window56 : Result 1 1 1 1 := by
  let r := fun i : Fin 5 => role 1 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [52,6,40,-6,28,-18,16,-30,30,-16,18,-28,6,-40,-6,-52,52,6,40,-6,28,-18,16,-30,30,-16,18,-28,6,-40,-6,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1301:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1301:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(6,.lo 1),(40,.yes 2),(6,.hi 3),(28,.yes 4),(18,.no 5),(16,.lo 6),(30,.hi 7),(30,.yes 8),(16,.no 9),(18,.yes 10),(28,.hi 11),(6,.lo 12),(40,.no 13),(6,.hi 14),(52,.hi 15),(52,.lo 16),(6,.lo 17),(40,.lo 18),(6,.no 19),(28,.lo 20),(18,.no 21),(16,.lo 22),(30,.no 23),(30,.lo 24),(16,.no 25),(18,.lo 26),(28,.no 27),(6,.lo 28),(40,.no 29),(6,.no 30),(52,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window63 : Result 2 0 0 2 := by
  let r := fun i : Fin 5 => role 2 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [68,22,22,-24,46,0,0,-46,46,0,0,-46,24,-22,-22,-68,68,22,22,-24,46,0,0,-46,46,0,0,-46,24,-22,-22,-68]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901286536:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901286536:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(68,.yes 0),(22,.lo 1),(22,.lo 2),(24,.no 3),(46,.yes 4),(46,.no 7),(46,.yes 8),(46,.no 11),(24,.lo 12),(22,.no 13),(22,.no 14),(68,.no 15),(68,.lo 16),(22,.lo 17),(22,.lo 18),(24,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(24,.lo 28),(22,.no 29),(22,.no 30),(68,.no 31),(160,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window70 : Result 2 0 3 0 := by
  let r := fun i : Fin 5 => role 2 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [82,36,36,-10,58,12,12,-34,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,34,-12,-12,-58,10,-36,-36,-82]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(82,.yes 0),(36,.lo 1),(36,.lo 2),(10,.no 3),(58,.yes 4),(12,.lo 5),(12,.lo 6),(34,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.yes 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(34,.lo 24),(12,.no 25),(12,.no 26),(58,.no 27),(10,.lo 28),(36,.no 29),(36,.no 30),(82,.no 31),(256,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window77 : Result 3 0 0 0 := by
  let r := fun i : Fin 5 => role 3 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(23,.lo 2),(23,.no 3),(23,.lo 4),(23,.no 5),(23,.no 6),(69,.no 7),(69,.lo 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(69,.lo 24),(23,.lo 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(23,.no 30),(69,.no 31),(69,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window84 : Result 3 1 0 1 := by
  let r := fun i : Fin 5 => role 3 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [86,40,40,-6,40,-6,-6,-52,74,28,28,-18,28,-18,-18,-64,64,18,18,-28,18,-28,-28,-74,52,6,6,-40,6,-40,-40,-86]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (16848641:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (16848641:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (15204584:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (15204584:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(86,.yes 0),(40,.lo 1),(40,.lo 2),(6,.no 3),(40,.lo 4),(6,.no 5),(6,.no 6),(52,.no 7),(74,.yes 8),(28,.yes 9),(28,.yes 10),(18,.hi 11),(28,.yes 12),(18,.hi 13),(18,.hi 14),(64,.hi 15),(64,.yes 16),(18,.lo 17),(18,.lo 18),(28,.no 19),(18,.lo 20),(28,.no 21),(28,.no 22),(74,.no 23),(52,.yes 24),(6,.lo 25),(6,.lo 26),(40,.hi 27),(6,.lo 28),(40,.hi 29),(40,.hi 30),(86,.hi 31),(36,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window1 : Result 0 0 0 1 := by
  let r := fun i : Fin 5 => role 0 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(11,.yes 0),(11,.hi 1),(11,.lo 2),(11,.no 3),(11,.lo 4),(11,.no 5),(11,.lo 6),(11,.no 7),(11,.lo 8),(11,.no 9),(11,.lo 10),(11,.no 11),(11,.lo 12),(11,.no 13),(11,.lo 14),(11,.no 15),(11,.lo 16),(11,.no 17),(11,.lo 18),(11,.no 19),(11,.lo 20),(11,.no 21),(11,.lo 22),(11,.no 23),(11,.lo 24),(11,.no 25),(11,.lo 26),(11,.no 27),(11,.lo 28),(11,.no 29),(11,.lo 30),(11,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window8 : Result 0 0 1 2 := by
  let r := fun i : Fin 5 => role 0 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(34,.yes 0),(10,.yes 1),(12,.yes 2),(12,.hi 3),(12,.yes 4),(12,.hi 5),(10,.hi 6),(34,.hi 7),(34,.lo 8),(10,.lo 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(10,.no 14),(34,.no 15),(34,.lo 16),(10,.lo 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(10,.no 22),(34,.no 23),(34,.lo 24),(10,.lo 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(10,.no 30),(34,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window15 : Result 0 0 3 0 := by
  let r := fun i : Fin 5 => role 0 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(36,.yes 0),(12,.yes 1),(12,.yes 2),(12,.hi 3),(12,.yes 4),(12,.hi 5),(12,.hi 6),(36,.hi 7),(36,.lo 8),(12,.lo 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(12,.no 14),(36,.no 15),(36,.lo 16),(12,.lo 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(12,.no 22),(36,.no 23),(36,.lo 24),(12,.lo 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(12,.no 30),(36,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window22 : Result 0 1 0 1 := by
  let r := fun i : Fin 5 => role 0 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (3:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (3:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3435973824:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3435973824:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(17,.yes 0),(5,.yes 1),(5,.hi 2),(17,.hi 3),(17,.lo 4),(5,.lo 5),(5,.no 6),(17,.no 7),(17,.lo 8),(5,.lo 9),(5,.no 10),(17,.no 11),(17,.lo 12),(5,.lo 13),(5,.no 14),(17,.no 15),(17,.lo 16),(5,.lo 17),(5,.no 18),(17,.no 19),(17,.lo 20),(5,.lo 21),(5,.no 22),(17,.no 23),(17,.lo 24),(5,.lo 25),(5,.no 26),(17,.no 27),(17,.lo 28),(5,.lo 29),(5,.no 30),(17,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window29 : Result 0 1 1 3 := by
  let r := fun i : Fin 5 => role 0 1 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [51,39,27,15,29,17,5,-7,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,7,-5,-17,-29,-15,-27,-39,-51]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197431:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197431:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (8:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (8:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(51,.yes 0),(39,.yes 1),(27,.yes 2),(21,.no 3),(29,.yes 4),(17,.yes 5),(5,.lo 6),(7,.hi 7),(29,.yes 8),(17,.yes 9),(5,.lo 10),(2,.lo 12),(12,.hi 14),(5,.meet 14 13 12),(29,.yes 16),(17,.yes 17),(5,.lo 18),(7,.meet 19 11 3),(29,.meet 19 15 3),(2,.lo 20),(12,.hi 22),(5,.meet 22 21 20),(2,.lo 24),(12,.hi 26),(5,.meet 26 25 24),(29,.meet 27 23 19),(15,.hi 28),(27,.hi 29),(39,.hi 30),(51,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window36 : Result 1 0 0 0 := by
  let r := fun i : Fin 5 => role 1 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(23,.yes 0),(23,.no 1),(23,.lo 2),(23,.no 3),(23,.lo 4),(23,.no 5),(23,.lo 6),(23,.no 7),(23,.lo 8),(23,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.lo 14),(23,.no 15),(23,.lo 16),(23,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.lo 22),(23,.no 23),(23,.lo 24),(23,.no 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(23,.lo 30),(23,.no 31),(23,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window43 : Result 1 0 1 2 := by
  let r := fun i : Fin 5 => role 1 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [57,11,33,-13,35,-11,11,-35,35,-11,11,-35,13,-33,-11,-57,57,11,33,-13,35,-11,11,-35,35,-11,11,-35,13,-33,-11,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(57,.yes 0),(11,.lo 1),(33,.yes 2),(13,.no 3),(35,.yes 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.yes 8),(11,.no 9),(11,.lo 10),(35,.no 11),(13,.lo 12),(33,.no 13),(11,.hi 14),(57,.no 15),(57,.lo 16),(11,.lo 17),(33,.lo 18),(13,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(13,.lo 28),(33,.no 29),(11,.no 30),(57,.no 31),(149,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window50 : Result 1 0 4 0 := by
  let r := fun i : Fin 5 => role 1 0 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [71,25,47,1,47,1,23,-23,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,23,-23,-1,-47,-1,-47,-25,-71]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179904:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179904:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(71,.yes 0),(25,.lo 1),(47,.yes 2),(1,.lo 3),(47,.yes 4),(1,.lo 5),(23,.lo 6),(23,.no 7),(47,.yes 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.hi 14),(47,.no 15),(47,.yes 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.hi 22),(47,.no 23),(23,.lo 24),(23,.no 25),(1,.hi 26),(47,.no 27),(1,.hi 28),(47,.no 29),(25,.hi 30),(71,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window57 : Result 1 1 1 2 := by
  let r := fun i : Fin 5 => role 1 1 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [63,17,51,5,39,-7,27,-19,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,19,-27,7,-39,-5,-51,-17,-63]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (328989:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (328989:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(63,.yes 0),(17,.lo 1),(51,.yes 2),(5,.yes 3),(39,.yes 4),(7,.no 5),(27,.lo 6),(60,.hi 7),(41,.yes 8),(5,.no 9),(29,.yes 10),(17,.hi 11),(17,.lo 12),(29,.no 13),(5,.lo 14),(41,.yes 16),(5,.no 17),(29,.yes 18),(17,.hi 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(41,.meet 23 15 7),(19,.lo 24),(27,.no 25),(7,.lo 26),(39,.hi 27),(5,.hi 28),(51,.no 29),(17,.hi 30),(63,.hi 31),(39,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window64 : Result 2 0 0 3 := by
  let r := fun i : Fin 5 => role 2 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [79,33,33,-13,57,11,11,-35,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,35,-11,-11,-57,13,-33,-33,-79]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(79,.yes 0),(33,.lo 1),(33,.lo 2),(13,.no 3),(57,.yes 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.no 14),(57,.no 15),(57,.yes 16),(11,.lo 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(13,.lo 28),(33,.no 29),(33,.no 30),(79,.no 31),(250,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window71 : Result 2 1 0 0 := by
  let r := fun i : Fin 5 => role 2 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577864:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577864:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(6,.lo 1),(6,.lo 2),(40,.no 3),(40,.yes 4),(6,.hi 5),(6,.hi 6),(52,.hi 7),(52,.lo 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(40,.lo 12),(6,.no 13),(6,.no 14),(52,.no 15),(52,.lo 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(40,.lo 20),(6,.no 21),(6,.no 22),(52,.no 23),(52,.lo 24),(6,.lo 25),(6,.lo 26),(40,.no 27),(40,.lo 28),(6,.no 29),(6,.no 30),(52,.no 31),(28,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window78 : Result 3 0 0 1 := by
  let r := fun i : Fin 5 => role 3 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [80,34,34,-12,34,-12,-12,-58,58,12,12,-34,12,-34,-34,-80,80,34,34,-12,34,-12,-12,-58,58,12,12,-34,12,-34,-34,-80]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (257:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (257:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(80,.yes 0),(34,.lo 1),(34,.lo 2),(12,.no 3),(34,.lo 4),(12,.no 5),(12,.no 6),(58,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(34,.no 14),(80,.no 15),(80,.lo 16),(34,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(58,.lo 24),(12,.lo 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(34,.no 30),(80,.no 31),(138,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window85 : Result 3 1 1 0 := by
  let r := fun i : Fin 5 => role 3 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [87,41,41,-5,41,-5,-5,-51,75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75,51,5,5,-41,5,-41,-41,-87]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (71425:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (71425:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (15204584:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (15204584:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(87,.yes 0),(41,.lo 1),(41,.lo 2),(5,.no 3),(41,.lo 4),(5,.no 5),(5,.no 6),(51,.no 7),(75,.yes 8),(29,.yes 9),(29,.yes 10),(17,.hi 11),(29,.yes 12),(17,.hi 13),(17,.hi 14),(63,.hi 15),(63,.yes 16),(17,.lo 17),(17,.lo 18),(29,.no 19),(17,.lo 20),(29,.no 21),(29,.no 22),(75,.no 23),(15,.lo 24),(5,.lo 25),(5,.lo 26),(5,.hi 27),(36,.meet 28 27 24),(41,.meet 30 29 28),(87,.hi 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window2 : Result 0 0 0 2 := by
  let r := fun i : Fin 5 => role 0 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649216:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649216:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(22,.yes 0),(22,.hi 3),(22,.lo 4),(22,.no 7),(22,.lo 8),(22,.no 11),(22,.lo 12),(22,.no 15),(22,.lo 16),(22,.no 19),(22,.lo 20),(22,.no 23),(22,.lo 24),(22,.no 27),(22,.lo 28),(22,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window9 : Result 0 0 1 3 := by
  let r := fun i : Fin 5 => role 0 0 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [45,21,23,-1,23,-1,1,-23,23,-1,1,-23,1,-23,-21,-45,45,21,23,-1,23,-1,1,-23,23,-1,1,-23,1,-23,-21,-45]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936878592:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936878592:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(45,.yes 0),(21,.yes 1),(23,.yes 2),(1,.hi 3),(23,.yes 4),(1,.hi 5),(18,.hi 6),(4,.hi 7),(23,.yes 8),(23,.hi 9),(22,.meet 13 11 9),(19,.meet 14 7 6),(1,.meet 14 11 10),(1,.meet 14 13 12),(45,.hi 15),(45,.lo 16),(21,.lo 17),(23,.lo 18),(1,.no 19),(23,.lo 20),(1,.no 21),(1,.lo 22),(23,.no 23),(23,.lo 24),(1,.no 25),(1,.lo 26),(23,.no 27),(1,.lo 28),(23,.no 29),(21,.no 30),(45,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window16 : Result 0 0 3 1 := by
  let r := fun i : Fin 5 => role 0 0 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [47,23,23,-1,23,-1,-1,-25,25,1,1,-23,1,-23,-23,-47,47,23,23,-1,23,-1,-1,-25,25,1,1,-23,1,-23,-23,-47]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907518464:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907518464:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(47,.yes 0),(23,.yes 1),(23,.yes 2),(1,.hi 3),(23,.yes 4),(1,.hi 5),(22,.hi 6),(4,.hi 7),(25,.yes 8),(21,.hi 9),(22,.meet 13 11 9),(21,.meet 14 7 6),(1,.meet 14 11 10),(1,.meet 14 13 12),(47,.hi 15),(47,.lo 16),(23,.lo 17),(23,.lo 18),(1,.no 19),(23,.lo 20),(1,.no 21),(1,.no 22),(25,.no 23),(25,.lo 24),(1,.lo 25),(1,.lo 26),(23,.no 27),(1,.lo 28),(23,.no 29),(23,.no 30),(47,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window23 : Result 0 1 0 2 := by
  let r := fun i : Fin 5 => role 0 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(28,.yes 0),(16,.yes 1),(6,.yes 2),(6,.hi 3),(6,.yes 4),(6,.hi 5),(16,.hi 6),(28,.hi 7),(28,.lo 8),(16,.lo 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(16,.no 14),(28,.no 15),(28,.lo 16),(16,.lo 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(16,.no 22),(28,.no 23),(28,.lo 24),(16,.lo 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(16,.no 30),(28,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window30 : Result 0 1 2 0 := by
  let r := fun i : Fin 5 => role 0 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(30,.yes 0),(18,.yes 1),(6,.yes 2),(6,.no 3),(6,.yes 4),(6,.no 5),(18,.hi 6),(30,.hi 7),(30,.lo 8),(18,.lo 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(18,.no 14),(30,.no 15),(30,.lo 16),(18,.lo 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(18,.no 22),(30,.no 23),(30,.lo 24),(18,.lo 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(18,.no 30),(30,.no 31),(12,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window37 : Result 1 0 0 1 := by
  let r := fun i : Fin 5 => role 1 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(34,.yes 0),(12,.no 1),(12,.yes 2),(34,.no 3),(34,.lo 4),(12,.no 5),(12,.lo 6),(34,.no 7),(34,.lo 8),(12,.no 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.lo 14),(34,.no 15),(34,.lo 16),(12,.no 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.lo 22),(34,.no 23),(34,.lo 24),(12,.no 25),(12,.lo 26),(34,.no 27),(34,.lo 28),(12,.no 29),(12,.lo 30),(34,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window44 : Result 1 0 1 3 := by
  let r := fun i : Fin 5 => role 1 0 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [68,22,44,-2,46,0,22,-24,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,24,-22,0,-46,2,-44,-22,-68]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179912:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179912:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(68,.yes 0),(22,.lo 1),(44,.yes 2),(2,.no 3),(46,.yes 4),(22,.lo 6),(24,.no 7),(46,.yes 8),(22,.lo 10),(24,.no 11),(24,.lo 12),(22,.no 13),(46,.no 15),(46,.yes 16),(22,.lo 18),(24,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(24,.lo 24),(22,.no 25),(46,.no 27),(2,.lo 28),(44,.no 29),(22,.hi 30),(68,.no 31),(228,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window51 : Result 1 1 0 0 := by
  let r := fun i : Fin 5 => role 1 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311522:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311522:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(29,.yes 0),(17,.no 1),(17,.yes 2),(29,.hi 3),(29,.lo 4),(17,.no 5),(17,.lo 6),(29,.no 7),(29,.lo 8),(17,.no 9),(17,.lo 10),(29,.no 11),(29,.lo 12),(17,.no 13),(17,.lo 14),(29,.no 15),(29,.lo 16),(17,.no 17),(17,.lo 18),(29,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(29,.lo 28),(17,.no 29),(17,.lo 30),(29,.no 31),(17,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window58 : Result 1 1 2 0 := by
  let r := fun i : Fin 5 => role 1 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [53,7,41,-5,29,-17,17,-29,29,-17,17,-29,5,-41,-7,-53,53,7,41,-5,29,-17,17,-29,29,-17,17,-29,5,-41,-7,-53]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(53,.yes 0),(7,.lo 1),(41,.yes 2),(5,.hi 3),(29,.yes 4),(17,.no 5),(17,.lo 6),(29,.hi 7),(29,.yes 8),(17,.no 9),(17,.lo 10),(29,.hi 11),(5,.lo 12),(41,.no 13),(7,.hi 14),(53,.hi 15),(53,.lo 16),(7,.lo 17),(41,.lo 18),(5,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(5,.lo 28),(41,.no 29),(7,.no 30),(53,.no 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window65 : Result 2 0 1 0 := by
  let r := fun i : Fin 5 => role 2 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(58,.yes 0),(12,.lo 1),(12,.lo 2),(34,.no 3),(34,.yes 4),(12,.no 5),(12,.no 6),(58,.no 7),(58,.lo 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.lo 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(58,.lo 24),(12,.lo 25),(12,.lo 26),(34,.no 27),(34,.lo 28),(12,.no 29),(12,.no 30),(58,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window72 : Result 2 1 0 1 := by
  let r := fun i : Fin 5 => role 2 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [63,17,17,-29,51,5,5,-41,41,-5,-5,-51,29,-17,-17,-63,63,17,17,-29,51,5,5,-41,41,-5,-5,-51,29,-17,-17,-63]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (4465:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (4465:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4001893896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4001893896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(63,.yes 0),(17,.lo 1),(17,.lo 2),(29,.no 3),(51,.yes 4),(5,.yes 5),(5,.yes 6),(41,.hi 7),(41,.yes 8),(5,.no 9),(5,.no 10),(51,.no 11),(29,.yes 12),(17,.hi 13),(17,.hi 14),(63,.hi 15),(63,.lo 16),(17,.lo 17),(17,.lo 18),(29,.no 19),(51,.lo 20),(5,.lo 21),(5,.lo 22),(41,.no 23),(41,.lo 24),(5,.no 25),(5,.no 26),(51,.no 27),(29,.lo 28),(17,.no 29),(17,.no 30),(63,.no 31),(56,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window79 : Result 3 0 0 2 := by
  let r := fun i : Fin 5 => role 3 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [91,45,45,-1,45,-1,-1,-47,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,47,1,1,-45,1,-45,-45,-91]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(91,.yes 0),(45,.lo 1),(45,.lo 2),(1,.no 3),(45,.lo 4),(1,.no 5),(1,.no 6),(47,.no 7),(69,.yes 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.yes 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(47,.lo 24),(1,.lo 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(45,.no 30),(91,.no 31),(229,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window86 : Result 4 0 0 0 := by
  let r := fun i : Fin 5 => role 4 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [92,46,46,0,46,0,0,-46,46,0,0,-46,0,-46,-46,-92,92,46,46,0,46,0,0,-46,46,0,0,-46,0,-46,-46,-92]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900762240:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900762240:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(92,.yes 0),(46,.lo 1),(46,.lo 2),(46,.lo 4),(46,.no 7),(46,.lo 8),(46,.no 11),(46,.no 13),(46,.no 14),(92,.no 15),(92,.lo 16),(46,.lo 17),(46,.lo 18),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(46,.no 29),(46,.no 30),(92,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window3 : Result 0 0 0 3 := by
  let r := fun i : Fin 5 => role 0 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(33,.yes 0),(11,.yes 1),(11,.yes 2),(11,.hi 3),(11,.yes 4),(11,.hi 5),(11,.hi 6),(33,.hi 7),(33,.lo 8),(11,.lo 9),(11,.lo 10),(11,.no 11),(11,.lo 12),(11,.no 13),(11,.no 14),(33,.no 15),(33,.lo 16),(11,.lo 17),(11,.lo 18),(11,.no 19),(11,.lo 20),(11,.no 21),(11,.no 22),(33,.no 23),(33,.lo 24),(11,.lo 25),(11,.lo 26),(11,.no 27),(11,.lo 28),(11,.no 29),(11,.no 30),(33,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window10 : Result 0 0 1 4 := by
  let r := fun i : Fin 5 => role 0 0 1 4 i.val
  intro D py pn meet
  let co : List ℤ := [56,32,34,10,34,10,12,-12,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,12,-12,-10,-34,-10,-34,-32,-56]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(56,.yes 0),(32,.yes 1),(34,.yes 2),(34,.yes 4),(34,.yes 8),(2,.meet 14 7 6),(4,.meet 14 11 10),(8,.hi 15),(34,.yes 16),(6,.meet 22 15 6),(4,.meet 22 21 20),(10,.hi 23),(10,.meet 23 13 5),(4,.meet 23 14 6),(2,.meet 25 23 17),(10,.meet 26 25 24),(4,.hi 27),(10,.meet 27 7 3),(10,.meet 27 13 9),(8,.meet 27 21 17),(8,.meet 28 23 20),(2,.meet 28 27 24),(14,.hi 29),(20,.meet 29 15 13),(8,.meet 30 11 10),(12,.meet 30 13 12),(12,.meet 30 19 18),(56,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window17 : Result 0 0 3 2 := by
  let r := fun i : Fin 5 => role 0 0 3 2 i.val
  intro D py pn meet
  let co : List ℤ := [58,34,34,10,34,10,10,-14,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,14,-10,-10,-34,-10,-34,-34,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(58,.yes 0),(34,.yes 1),(34,.yes 2),(34,.yes 4),(4,.hi 5),(36,.yes 8),(6,.meet 14 11 10),(10,.hi 15),(36,.yes 16),(2,.hi 17),(2,.meet 19 7 3),(8,.meet 19 15 3),(12,.meet 22 21 20),(12,.meet 23 15 7),(6,.meet 25 15 9),(6,.meet 26 14 10),(4,.meet 26 25 24),(24,.meet 27 23 19),(10,.meet 28 27 24),(14,.meet 29 7 5),(6,.meet 29 11 9),(14,.meet 29 19 17),(10,.meet 30 7 6),(12,.meet 30 13 12),(12,.meet 30 19 18),(58,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window24 : Result 0 1 0 3 := by
  let r := fun i : Fin 5 => role 0 1 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [39,27,17,5,17,5,-5,-17,17,5,-5,-17,-5,-17,-27,-39,39,27,17,5,17,5,-5,-17,17,5,-5,-17,-5,-17,-27,-39]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (831:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (831:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441344:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441344:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(39,.yes 0),(27,.yes 1),(17,.yes 2),(5,.yes 3),(17,.yes 4),(5,.yes 5),(5,.hi 6),(17,.hi 7),(17,.yes 8),(5,.yes 9),(5,.hi 10),(17,.hi 11),(5,.hi 12),(17,.hi 13),(27,.hi 14),(39,.hi 15),(39,.lo 16),(27,.lo 17),(17,.lo 18),(5,.lo 19),(17,.lo 20),(5,.lo 21),(5,.no 22),(17,.no 23),(17,.lo 24),(5,.lo 25),(5,.no 26),(17,.no 27),(5,.no 28),(17,.no 29),(27,.no 30),(39,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window31 : Result 0 1 2 1 := by
  let r := fun i : Fin 5 => role 0 1 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [41,29,17,5,17,5,-7,-19,19,7,-5,-17,-5,-17,-29,-41,41,29,17,5,17,5,-7,-19,19,7,-5,-17,-5,-17,-29,-41]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (791:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (791:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441352:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441352:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(41,.yes 0),(29,.yes 1),(17,.yes 2),(12,.no 3),(17,.yes 4),(5,.lo 5),(7,.hi 6),(2,.hi 7),(19,.yes 8),(7,.yes 9),(5,.hi 10),(17,.meet 11 7 3),(5,.hi 12),(17,.hi 13),(29,.hi 14),(41,.hi 15),(41,.lo 16),(29,.lo 17),(17,.lo 18),(5,.lo 19),(17,.lo 20),(5,.lo 21),(7,.no 22),(19,.no 23),(19,.lo 24),(7,.lo 25),(5,.no 26),(17,.no 27),(5,.no 28),(17,.no 29),(29,.no 30),(41,.no 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window38 : Result 1 0 0 2 := by
  let r := fun i : Fin 5 => role 1 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(45,.yes 0),(1,.no 1),(23,.yes 2),(23,.no 3),(23,.yes 4),(23,.no 5),(1,.lo 6),(45,.no 7),(45,.lo 8),(1,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.lo 14),(45,.no 15),(45,.lo 16),(1,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.lo 22),(45,.no 23),(45,.lo 24),(1,.no 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(1,.lo 30),(45,.no 31),(91,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window45 : Result 1 0 2 0 := by
  let r := fun i : Fin 5 => role 1 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578024:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578024:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(47,.yes 0),(1,.lo 1),(23,.yes 2),(23,.no 3),(23,.yes 4),(23,.no 5),(1,.hi 6),(47,.no 7),(47,.lo 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.no 14),(47,.no 15),(47,.lo 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.no 22),(47,.no 23),(47,.lo 24),(1,.lo 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(1,.no 30),(47,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window52 : Result 1 1 0 1 := by
  let r := fun i : Fin 5 => role 1 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (85:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (85:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311394:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311394:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(40,.yes 0),(6,.no 1),(28,.yes 2),(18,.hi 3),(18,.yes 4),(28,.no 5),(6,.yes 6),(40,.hi 7),(40,.lo 8),(6,.no 9),(28,.lo 10),(18,.no 11),(18,.lo 12),(28,.no 13),(6,.lo 14),(40,.no 15),(40,.lo 16),(6,.no 17),(28,.lo 18),(18,.no 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(40,.no 23),(40,.lo 24),(6,.no 25),(28,.lo 26),(18,.no 27),(18,.lo 28),(28,.no 29),(6,.lo 30),(40,.no 31),(34,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window59 : Result 1 1 2 1 := by
  let r := fun i : Fin 5 => role 1 1 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [64,18,52,6,40,-6,28,-18,40,-6,28,-18,16,-30,4,-42,42,-4,30,-16,18,-28,6,-40,18,-28,6,-40,-6,-52,-18,-64]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (327965:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (327965:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(64,.yes 0),(18,.lo 1),(52,.yes 2),(6,.yes 3),(40,.yes 4),(6,.no 5),(28,.lo 6),(18,.hi 7),(40,.yes 8),(6,.no 9),(28,.lo 10),(58,.hi 11),(16,.lo 12),(30,.no 13),(4,.lo 14),(2,.hi 15),(42,.yes 16),(4,.no 17),(30,.yes 18),(16,.hi 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(40,.hi 23),(18,.lo 24),(28,.no 25),(6,.lo 26),(40,.meet 27 15 11),(6,.hi 28),(52,.no 29),(18,.hi 30),(64,.hi 31),(12,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window66 : Result 2 0 1 1 := by
  let r := fun i : Fin 5 => role 2 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,23,-23,45,-1,-1,-47,47,1,1,-45,23,-23,-23,-69,69,23,23,-23,45,-1,-1,-47,47,1,1,-45,23,-23,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(23,.lo 2),(23,.no 3),(45,.yes 4),(1,.no 5),(1,.no 6),(47,.no 7),(47,.yes 8),(1,.lo 9),(1,.lo 10),(45,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(45,.lo 20),(1,.no 21),(1,.no 22),(47,.no 23),(47,.lo 24),(1,.lo 25),(1,.lo 26),(45,.no 27),(23,.lo 28),(23,.no 29),(23,.no 30),(69,.no 31),(161,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window73 : Result 2 1 0 2 := by
  let r := fun i : Fin 5 => role 2 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [74,28,28,-18,62,16,16,-30,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,30,-16,-16,-62,18,-28,-28,-74]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1118577:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1118577:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(74,.yes 0),(28,.lo 1),(28,.lo 2),(18,.no 3),(62,.yes 4),(16,.yes 5),(16,.yes 6),(30,.hi 7),(52,.yes 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(40,.yes 12),(6,.hi 13),(6,.hi 14),(52,.hi 15),(52,.yes 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(40,.yes 20),(6,.hi 21),(6,.hi 22),(52,.hi 23),(30,.lo 24),(16,.no 25),(16,.no 26),(62,.no 27),(18,.lo 28),(28,.hi 29),(28,.hi 30),(74,.hi 31),(64,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window80 : Result 3 0 1 0 := by
  let r := fun i : Fin 5 => role 3 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [81,35,35,-11,35,-11,-11,-57,57,11,11,-35,11,-35,-35,-81,81,35,35,-11,35,-11,-11,-57,57,11,11,-35,11,-35,-35,-81]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (257:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (257:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(81,.yes 0),(35,.lo 1),(35,.lo 2),(11,.no 3),(35,.lo 4),(11,.no 5),(11,.no 6),(57,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(35,.no 14),(81,.no 15),(81,.lo 16),(35,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(57,.lo 24),(11,.lo 25),(11,.lo 26),(35,.no 27),(11,.lo 28),(35,.no 29),(35,.no 30),(81,.no 31),(138,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window87 : Result 4 0 0 1 := by
  let r := fun i : Fin 5 => role 4 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [103,57,57,11,57,11,11,-35,57,11,11,-35,11,-35,-35,-81,81,35,35,-11,35,-11,-11,-57,35,-11,-11,-57,-11,-57,-57,-103]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65537:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65537:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(103,.yes 0),(57,.lo 1),(57,.lo 2),(11,.lo 3),(57,.lo 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.lo 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(35,.no 14),(81,.no 15),(81,.yes 16),(35,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(11,.no 28),(57,.no 29),(57,.no 30),(103,.no 31),(184,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window4 : Result 0 0 0 4 := by
  let r := fun i : Fin 5 => role 0 0 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [44,22,22,0,22,0,0,-22,22,0,0,-22,0,-22,-22,-44,44,22,22,0,22,0,0,-22,22,0,0,-22,0,-22,-22,-44]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900702720:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900702720:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(44,.yes 0),(22,.yes 1),(22,.yes 2),(22,.yes 4),(22,.hi 7),(22,.yes 8),(22,.hi 11),(22,.hi 13),(22,.hi 14),(44,.hi 15),(44,.lo 16),(22,.lo 17),(22,.lo 18),(22,.lo 20),(22,.no 23),(22,.lo 24),(22,.no 27),(22,.no 29),(22,.no 30),(44,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window11 : Result 0 0 2 0 := by
  let r := fun i : Fin 5 => role 0 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649216:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649216:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(24,.yes 0),(24,.hi 3),(24,.lo 4),(24,.no 7),(24,.lo 8),(24,.no 11),(24,.lo 12),(24,.no 15),(24,.lo 16),(24,.no 19),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(24,.lo 28),(24,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window18 : Result 0 0 4 0 := by
  let r := fun i : Fin 5 => role 0 0 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [48,24,24,0,24,0,0,-24,24,0,0,-24,0,-24,-24,-48,48,24,24,0,24,0,0,-24,24,0,0,-24,0,-24,-24,-48]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900702720:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900702720:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(48,.yes 0),(24,.yes 1),(24,.yes 2),(24,.yes 4),(24,.hi 7),(24,.yes 8),(24,.hi 11),(24,.hi 13),(24,.hi 14),(48,.hi 15),(48,.lo 16),(24,.lo 17),(24,.lo 18),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(24,.no 29),(24,.no 30),(48,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window25 : Result 0 1 0 4 := by
  let r := fun i : Fin 5 => role 0 1 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [50,38,28,16,28,16,6,-6,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,6,-6,-16,-28,-16,-28,-38,-50]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197439:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197439:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(50,.yes 0),(38,.yes 1),(28,.yes 2),(16,.yes 3),(28,.yes 4),(16,.yes 5),(28,.hi 7),(28,.yes 8),(16,.yes 9),(4,.hi 14),(6,.meet 14 7 6),(6,.meet 14 13 12),(28,.yes 16),(16,.yes 17),(4,.hi 18),(6,.hi 19),(6,.meet 22 21 20),(28,.meet 23 15 7),(4,.hi 26),(6,.meet 26 11 10),(6,.meet 26 25 24),(18,.hi 27),(10,.meet 27 22 18),(16,.hi 28),(28,.hi 29),(38,.hi 30),(50,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window32 : Result 0 1 2 2 := by
  let r := fun i : Fin 5 => role 0 1 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [52,40,28,16,28,16,4,-8,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,8,-4,-16,-28,-16,-28,-40,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197399:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197399:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (8:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (8:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(40,.yes 1),(28,.yes 2),(22,.no 3),(28,.yes 4),(10,.lo 5),(2,.hi 6),(2,.hi 7),(30,.yes 8),(18,.yes 9),(2,.lo 11),(6,.meet 14 13 12),(30,.yes 16),(18,.yes 17),(2,.meet 19 15 3),(6,.lo 20),(6,.meet 21 15 5),(6,.hi 22),(6,.meet 22 14 6),(4,.meet 22 19 18),(8,.meet 23 11 3),(22,.meet 23 15 7),(4,.lo 25),(6,.meet 26 14 10),(2,.meet 26 22 18),(8,.meet 26 25 24),(28,.meet 27 7 3),(16,.hi 28),(28,.hi 29),(40,.hi 30),(52,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window39 : Result 1 0 0 3 := by
  let r := fun i : Fin 5 => role 1 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [56,10,34,-12,34,-12,12,-34,34,-12,12,-34,12,-34,-10,-56,56,10,34,-12,34,-12,12,-34,34,-12,12,-34,12,-34,-10,-56]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(56,.yes 0),(10,.lo 1),(34,.yes 2),(12,.no 3),(34,.yes 4),(12,.no 5),(12,.lo 6),(34,.no 7),(34,.yes 8),(12,.no 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(10,.hi 14),(56,.no 15),(56,.lo 16),(10,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.lo 22),(34,.no 23),(34,.lo 24),(12,.no 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(10,.no 30),(56,.no 31),(148,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window46 : Result 1 0 2 1 := by
  let r := fun i : Fin 5 => role 1 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [58,12,34,-12,34,-12,10,-36,36,-10,12,-34,12,-34,-12,-58,58,12,34,-12,34,-12,10,-36,36,-10,12,-34,12,-34,-12,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(58,.yes 0),(12,.lo 1),(34,.yes 2),(12,.no 3),(34,.yes 4),(12,.no 5),(10,.lo 6),(36,.no 7),(36,.yes 8),(10,.no 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(12,.hi 14),(58,.no 15),(58,.lo 16),(12,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(10,.lo 22),(36,.no 23),(36,.lo 24),(10,.no 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(12,.no 30),(58,.no 31),(150,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window53 : Result 1 1 0 2 := by
  let r := fun i : Fin 5 => role 1 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [51,5,39,-7,29,-17,17,-29,29,-17,17,-29,7,-39,-5,-51,51,5,39,-7,29,-17,17,-29,29,-17,17,-29,7,-39,-5,-51]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1365:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1365:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(51,.yes 0),(5,.lo 1),(39,.yes 2),(7,.hi 3),(29,.yes 4),(17,.no 5),(17,.yes 6),(29,.hi 7),(29,.yes 8),(17,.no 9),(17,.yes 10),(29,.hi 11),(7,.lo 12),(39,.no 13),(5,.hi 14),(51,.hi 15),(51,.lo 16),(5,.lo 17),(39,.lo 18),(7,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(7,.lo 28),(39,.no 29),(5,.no 30),(51,.no 31),(61,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window60 : Result 1 1 3 0 := by
  let r := fun i : Fin 5 => role 1 1 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [65,19,53,7,41,-5,29,-17,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,17,-29,5,-41,-7,-53,-19,-65]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65821:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65821:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(65,.yes 0),(19,.lo 1),(53,.yes 2),(7,.yes 3),(41,.yes 4),(5,.no 5),(10,.lo 6),(2,.lo 7),(41,.yes 8),(5,.no 9),(29,.lo 10),(17,.hi 11),(10,.lo 12),(29,.no 13),(5,.lo 14),(34,.hi 15),(41,.yes 16),(5,.no 17),(29,.lo 18),(58,.hi 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(17,.lo 24),(29,.no 25),(5,.lo 26),(41,.meet 27 23 19),(7,.meet 28 15 12),(53,.no 29),(19,.meet 30 7 6),(65,.hi 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window67 : Result 2 0 1 2 := by
  let r := fun i : Fin 5 => role 2 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [80,34,34,-12,56,10,10,-36,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,36,-10,-10,-56,12,-34,-34,-80]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(80,.yes 0),(34,.lo 1),(34,.lo 2),(12,.no 3),(56,.yes 4),(10,.lo 5),(10,.lo 6),(36,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.yes 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(36,.lo 24),(10,.no 25),(10,.no 26),(56,.no 27),(12,.lo 28),(34,.no 29),(34,.no 30),(80,.no 31),(252,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window74 : Result 2 1 1 0 := by
  let r := fun i : Fin 5 => role 2 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [64,18,18,-28,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64,64,18,18,-28,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (369:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (369:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4001893896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4001893896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(64,.yes 0),(18,.lo 1),(18,.lo 2),(28,.no 3),(52,.yes 4),(6,.yes 5),(6,.yes 6),(40,.hi 7),(40,.yes 8),(6,.no 9),(6,.no 10),(52,.no 11),(28,.lo 12),(18,.hi 13),(18,.hi 14),(64,.hi 15),(64,.lo 16),(18,.lo 17),(18,.lo 18),(28,.no 19),(52,.lo 20),(6,.lo 21),(6,.lo 22),(40,.no 23),(40,.lo 24),(6,.no 25),(6,.no 26),(52,.no 27),(28,.lo 28),(18,.no 29),(18,.no 30),(64,.no 31),(28,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window81 : Result 3 0 1 1 := by
  let r := fun i : Fin 5 => role 3 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [92,46,46,0,46,0,0,-46,68,22,22,-24,22,-24,-24,-70,70,24,24,-22,24,-22,-22,-68,46,0,0,-46,0,-46,-46,-92]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577984:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577984:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(92,.yes 0),(46,.lo 1),(46,.lo 2),(46,.lo 4),(46,.no 7),(68,.yes 8),(22,.lo 9),(22,.lo 10),(24,.no 11),(22,.lo 12),(24,.no 13),(24,.no 14),(70,.no 15),(70,.yes 16),(24,.lo 17),(24,.lo 18),(22,.no 19),(24,.lo 20),(22,.no 21),(22,.no 22),(68,.no 23),(46,.lo 24),(46,.no 27),(46,.no 29),(46,.no 30),(92,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window88 : Result 4 0 1 0 := by
  let r := fun i : Fin 5 => role 4 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [104,58,58,12,58,12,12,-34,58,12,12,-34,12,-34,-34,-80,80,34,34,-12,34,-12,-12,-58,34,-12,-12,-58,-12,-58,-58,-104]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65537:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65537:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(104,.yes 0),(58,.lo 1),(58,.lo 2),(12,.lo 3),(58,.lo 4),(12,.lo 5),(12,.lo 6),(34,.no 7),(58,.lo 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(34,.no 14),(80,.no 15),(80,.yes 16),(34,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(34,.lo 24),(12,.no 25),(12,.no 26),(58,.no 27),(12,.no 28),(58,.no 29),(58,.no 30),(104,.no 31),(184,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window5 : Result 0 0 0 5 := by
  let r := fun i : Fin 5 => role 0 0 0 5 i.val
  intro D py pn meet
  let co : List ℤ := [55,33,33,11,33,11,11,-11,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,11,-11,-11,-33,-11,-33,-33,-55]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(55,.yes 0),(33,.yes 1),(33,.yes 2),(33,.yes 4),(33,.yes 8),(11,.hi 13),(33,.yes 16),(11,.meet 19 7 3),(22,.meet 23 15 7),(11,.meet 26 25 24),(11,.meet 27 15 11),(11,.meet 27 21 17),(11,.meet 27 22 18),(11,.meet 28 23 20),(11,.meet 29 7 5),(11,.meet 29 11 9),(11,.meet 29 14 12),(11,.hi 30),(11,.meet 30 7 6),(11,.meet 30 11 10),(55,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window12 : Result 0 0 2 1 := by
  let r := fun i : Fin 5 => role 0 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(35,.yes 0),(11,.yes 1),(11,.yes 2),(13,.hi 3),(13,.yes 4),(11,.hi 5),(11,.hi 6),(35,.hi 7),(35,.lo 8),(11,.lo 9),(11,.lo 10),(13,.no 11),(13,.lo 12),(11,.no 13),(11,.no 14),(35,.no 15),(35,.lo 16),(11,.lo 17),(11,.lo 18),(13,.no 19),(13,.lo 20),(11,.no 21),(11,.no 22),(35,.no 23),(35,.lo 24),(11,.lo 25),(11,.lo 26),(13,.no 27),(13,.lo 28),(11,.no 29),(11,.no 30),(35,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window19 : Result 0 0 4 1 := by
  let r := fun i : Fin 5 => role 0 0 4 1 i.val
  intro D py pn meet
  let co : List ℤ := [59,35,35,11,35,11,11,-13,35,11,11,-13,11,-13,-13,-37,37,13,13,-11,13,-11,-11,-35,13,-11,-11,-35,-11,-35,-35,-59]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(59,.yes 0),(35,.yes 1),(35,.yes 2),(35,.yes 4),(35,.yes 8),(2,.hi 14),(8,.meet 14 13 12),(13,.hi 15),(37,.yes 16),(11,.meet 19 15 3),(9,.meet 22 21 20),(9,.meet 23 15 7),(2,.meet 25 15 9),(9,.meet 26 25 24),(5,.meet 27 13 9),(2,.meet 27 15 11),(26,.meet 27 23 19),(3,.meet 28 14 12),(2,.meet 28 21 20),(2,.meet 28 22 20),(2,.meet 28 26 24),(2,.meet 28 27 24),(7,.hi 29),(11,.meet 29 7 5),(4,.meet 29 11 9),(13,.meet 29 19 17),(11,.meet 30 7 6),(11,.meet 30 11 10),(13,.meet 30 19 18),(59,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window26 : Result 0 1 1 0 := by
  let r := fun i : Fin 5 => role 0 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (3:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (3:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3435973832:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3435973832:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(18,.yes 0),(6,.yes 1),(6,.hi 2),(18,.no 3),(18,.lo 4),(6,.lo 5),(6,.no 6),(18,.no 7),(18,.lo 8),(6,.lo 9),(6,.no 10),(18,.no 11),(18,.lo 12),(6,.lo 13),(6,.no 14),(18,.no 15),(18,.lo 16),(6,.lo 17),(6,.no 18),(18,.no 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(18,.lo 28),(6,.lo 29),(6,.no 30),(18,.no 31),(18,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window33 : Result 0 1 3 0 := by
  let r := fun i : Fin 5 => role 0 1 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [42,30,18,6,18,6,-6,-18,18,6,-6,-18,-6,-18,-30,-42,42,30,18,6,18,6,-6,-18,18,6,-6,-18,-6,-18,-30,-42]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(42,.yes 0),(30,.yes 1),(18,.yes 2),(6,.lo 3),(18,.yes 4),(6,.lo 5),(6,.hi 6),(18,.hi 7),(18,.yes 8),(12,.no 9),(6,.hi 10),(6,.hi 12),(18,.meet 13 11 9),(30,.hi 14),(42,.hi 15),(42,.lo 16),(30,.lo 17),(18,.lo 18),(6,.lo 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(6,.no 28),(18,.no 29),(30,.no 30),(42,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window40 : Result 1 0 0 4 := by
  let r := fun i : Fin 5 => role 1 0 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [67,21,45,-1,45,-1,23,-23,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,23,-23,1,-45,1,-45,-21,-67]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(67,.yes 0),(21,.lo 1),(45,.yes 2),(1,.no 3),(45,.yes 4),(1,.no 5),(23,.lo 6),(23,.no 7),(45,.yes 8),(1,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.lo 14),(45,.no 15),(45,.yes 16),(1,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.lo 22),(45,.no 23),(23,.lo 24),(23,.no 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(21,.hi 30),(67,.no 31),(226,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window47 : Result 1 0 2 2 := by
  let r := fun i : Fin 5 => role 1 0 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,45,-1,45,-1,21,-25,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,25,-21,1,-45,1,-45,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179944:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179944:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(45,.yes 2),(1,.no 3),(45,.yes 4),(1,.no 5),(21,.lo 6),(25,.no 7),(47,.yes 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.hi 14),(47,.no 15),(47,.yes 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.hi 22),(47,.no 23),(25,.lo 24),(21,.no 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(23,.hi 30),(69,.no 31),(228,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window54 : Result 1 1 0 3 := by
  let r := fun i : Fin 5 => role 1 1 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [62,16,50,4,40,-6,28,-18,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,18,-28,6,-40,-4,-50,-16,-62]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (329053:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (329053:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(62,.yes 0),(16,.lo 1),(50,.yes 2),(4,.yes 3),(40,.yes 4),(6,.no 5),(28,.yes 6),(18,.hi 7),(40,.yes 8),(6,.no 9),(28,.yes 10),(18,.hi 11),(18,.lo 12),(28,.no 13),(6,.lo 14),(40,.hi 15),(40,.yes 16),(6,.no 17),(28,.yes 18),(58,.hi 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(18,.lo 24),(28,.no 25),(6,.lo 26),(40,.meet 27 23 19),(4,.hi 28),(50,.no 29),(16,.hi 30),(62,.hi 31),(64,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window61 : Result 2 0 0 0 := by
  let r := fun i : Fin 5 => role 2 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649224:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649224:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(46,.no 3),(46,.lo 4),(46,.no 7),(46,.lo 8),(46,.no 11),(46,.lo 12),(46,.no 15),(46,.lo 16),(46,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(46,.lo 28),(46,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window68 : Result 2 0 2 0 := by
  let r := fun i : Fin 5 => role 2 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [70,24,24,-22,46,0,0,-46,46,0,0,-46,22,-24,-24,-70,70,24,24,-22,46,0,0,-46,46,0,0,-46,22,-24,-24,-70]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901286536:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901286536:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(70,.yes 0),(24,.lo 1),(24,.lo 2),(22,.no 3),(46,.yes 4),(46,.no 7),(46,.yes 8),(46,.no 11),(22,.lo 12),(24,.no 13),(24,.no 14),(70,.no 15),(70,.lo 16),(24,.lo 17),(24,.lo 18),(22,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(22,.lo 28),(24,.no 29),(24,.no 30),(70,.no 31),(162,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window75 : Result 2 1 1 1 := by
  let r := fun i : Fin 5 => role 2 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [75,29,29,-17,63,17,17,-29,51,5,5,-41,39,-7,-7,-53,53,7,7,-39,41,-5,-5,-51,29,-17,-17,-63,17,-29,-29,-75]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1114481:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1114481:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(75,.yes 0),(29,.lo 1),(29,.lo 2),(17,.no 3),(63,.yes 4),(17,.yes 5),(17,.yes 6),(29,.hi 7),(51,.yes 8),(5,.lo 9),(5,.lo 10),(41,.no 11),(39,.lo 12),(7,.hi 13),(7,.hi 14),(53,.hi 15),(53,.yes 16),(7,.lo 17),(7,.lo 18),(39,.no 19),(41,.yes 20),(5,.hi 21),(5,.hi 22),(51,.hi 23),(29,.lo 24),(17,.no 25),(17,.no 26),(63,.no 27),(17,.lo 28),(29,.hi 29),(29,.hi 30),(75,.hi 31),(27,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window82 : Result 3 0 2 0 := by
  let r := fun i : Fin 5 => role 3 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [93,47,47,1,47,1,1,-45,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,45,-1,-1,-47,-1,-47,-47,-93]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(93,.yes 0),(47,.lo 1),(47,.lo 2),(1,.lo 3),(47,.lo 4),(1,.lo 5),(1,.lo 6),(45,.no 7),(69,.yes 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.yes 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(45,.lo 24),(1,.no 25),(1,.no 26),(47,.no 27),(1,.no 28),(47,.no 29),(47,.no 30),(93,.no 31),(231,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window89 : Result 4 1 0 0 := by
  let r := fun i : Fin 5 => role 4 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [98,52,52,6,52,6,6,-40,52,6,6,-40,6,-40,-40,-86,86,40,40,-6,40,-6,-6,-52,40,-6,-6,-52,-6,-52,-52,-98]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (18284545:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (18284545:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (59520:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (59520:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(98,.yes 0),(52,.lo 1),(52,.lo 2),(6,.lo 3),(52,.lo 4),(6,.lo 5),(6,.lo 6),(40,.no 7),(52,.lo 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(6,.lo 12),(40,.no 13),(40,.no 14),(86,.no 15),(86,.yes 16),(40,.yes 17),(40,.yes 18),(6,.hi 19),(40,.yes 20),(6,.hi 21),(6,.hi 22),(52,.hi 23),(40,.yes 24),(6,.hi 25),(6,.hi 26),(52,.hi 27),(6,.hi 28),(52,.hi 29),(52,.hi 30),(98,.hi 31),(2,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
open Finset OMA.ThreeReplay OMA.FivePartner
set_option maxHeartbeats 0
set_option maxRecDepth 18000
theorem window6 : Result 0 0 1 0 := by
  let r := fun i : Fin 5 => role 0 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(12,.yes 0),(12,.hi 1),(12,.lo 2),(12,.no 3),(12,.lo 4),(12,.no 5),(12,.lo 6),(12,.no 7),(12,.lo 8),(12,.no 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(12,.lo 14),(12,.no 15),(12,.lo 16),(12,.no 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(12,.lo 22),(12,.no 23),(12,.lo 24),(12,.no 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(12,.lo 30),(12,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window13 : Result 0 0 2 2 := by
  let r := fun i : Fin 5 => role 0 0 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [46,22,22,-2,24,0,0,-24,24,0,0,-24,2,-22,-22,-46,46,22,22,-2,24,0,0,-24,24,0,0,-24,2,-22,-22,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901227008:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901227008:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(22,.yes 1),(22,.yes 2),(26,.hi 3),(24,.yes 4),(24,.yes 8),(24,.meet 11 7 3),(20,.hi 13),(20,.hi 14),(2,.meet 14 13 12),(46,.hi 15),(46,.lo 16),(22,.lo 17),(22,.lo 18),(2,.no 19),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(2,.lo 28),(22,.no 29),(22,.no 30),(46,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window20 : Result 0 0 5 0 := by
  let r := fun i : Fin 5 => role 0 0 5 0 i.val
  intro D py pn meet
  let co : List ℤ := [60,36,36,12,36,12,12,-12,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,12,-12,-12,-36,-12,-36,-36,-60]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(60,.yes 0),(36,.yes 1),(36,.yes 2),(36,.yes 4),(36,.yes 8),(12,.hi 13),(36,.yes 16),(12,.meet 19 7 3),(24,.meet 23 15 7),(12,.meet 26 25 24),(12,.meet 27 15 11),(12,.meet 27 21 17),(12,.meet 27 22 18),(12,.meet 28 23 20),(12,.meet 29 7 5),(12,.meet 29 11 9),(12,.meet 29 14 12),(12,.hi 30),(12,.meet 30 7 6),(12,.meet 30 11 10),(60,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window27 : Result 0 1 1 1 := by
  let r := fun i : Fin 5 => role 0 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577864:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577864:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(29,.yes 0),(17,.yes 1),(5,.yes 2),(7,.no 3),(7,.yes 4),(5,.hi 5),(17,.hi 6),(29,.hi 7),(29,.lo 8),(17,.lo 9),(5,.lo 10),(7,.no 11),(7,.lo 12),(5,.no 13),(17,.no 14),(29,.no 15),(29,.lo 16),(17,.lo 17),(5,.lo 18),(7,.no 19),(7,.lo 20),(5,.no 21),(17,.no 22),(29,.no 23),(29,.lo 24),(17,.lo 25),(5,.lo 26),(7,.no 27),(7,.lo 28),(5,.no 29),(17,.no 30),(29,.no 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window34 : Result 0 1 3 1 := by
  let r := fun i : Fin 5 => role 0 1 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [53,41,29,17,29,17,5,-7,29,17,5,-7,5,-7,-19,-31,31,19,7,-5,7,-5,-17,-29,7,-5,-17,-29,-17,-29,-41,-53]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (196887:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (196887:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (32:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (32:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(53,.yes 0),(41,.yes 1),(29,.yes 2),(6,.lo 3),(29,.yes 4),(12,.no 5),(1,.lo 6),(29,.yes 8),(5,.lo 9),(2,.hi 10),(3,.hi 12),(31,.yes 16),(19,.yes 17),(5,.meet 19 11 3),(3,.meet 22 14 6),(5,.meet 22 21 20),(2,.meet 23 11 3),(1,.meet 23 14 6),(26,.meet 23 15 7),(5,.meet 25 15 9),(3,.meet 26 14 10),(7,.meet 26 22 18),(14,.hi 27),(4,.meet 27 7 3),(7,.meet 27 13 9),(4,.meet 27 14 10),(8,.meet 28 14 12),(2,.meet 28 22 20),(7,.meet 28 26 24),(29,.meet 29 7 5),(41,.hi 30),(53,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window41 : Result 1 0 1 0 := by
  let r := fun i : Fin 5 => role 1 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(35,.yes 0),(11,.no 1),(11,.yes 2),(35,.no 3),(35,.lo 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.lo 8),(11,.no 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.lo 14),(35,.no 15),(35,.lo 16),(11,.no 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(35,.lo 28),(11,.no 29),(11,.lo 30),(35,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window48 : Result 1 0 3 0 := by
  let r := fun i : Fin 5 => role 1 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [59,13,35,-11,35,-11,11,-35,35,-11,11,-35,11,-35,-13,-59,59,13,35,-11,35,-11,11,-35,35,-11,11,-35,11,-35,-13,-59]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(59,.yes 0),(13,.lo 1),(35,.yes 2),(11,.no 3),(35,.yes 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.yes 8),(11,.no 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(13,.hi 14),(59,.no 15),(59,.lo 16),(13,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(11,.lo 28),(35,.no 29),(13,.no 30),(59,.no 31),(151,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window55 : Result 1 1 1 0 := by
  let r := fun i : Fin 5 => role 1 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311394:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311394:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(41,.yes 0),(5,.no 1),(29,.yes 2),(17,.hi 3),(17,.yes 4),(29,.no 5),(5,.lo 6),(41,.hi 7),(41,.lo 8),(5,.no 9),(29,.lo 10),(17,.no 11),(17,.lo 12),(29,.no 13),(5,.lo 14),(41,.no 15),(41,.lo 16),(5,.no 17),(29,.lo 18),(17,.no 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(41,.no 23),(41,.lo 24),(5,.no 25),(29,.lo 26),(17,.no 27),(17,.lo 28),(29,.no 29),(5,.lo 30),(41,.no 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window62 : Result 2 0 0 1 := by
  let r := fun i : Fin 5 => role 2 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(57,.yes 0),(11,.lo 1),(11,.lo 2),(35,.no 3),(35,.yes 4),(11,.no 5),(11,.no 6),(57,.no 7),(57,.lo 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.no 14),(57,.no 15),(57,.lo 16),(11,.lo 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(57,.lo 24),(11,.lo 25),(11,.lo 26),(35,.no 27),(35,.lo 28),(11,.no 29),(11,.no 30),(57,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window69 : Result 2 0 2 1 := by
  let r := fun i : Fin 5 => role 2 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [81,35,35,-11,57,11,11,-35,57,11,11,-35,33,-13,-13,-59,59,13,13,-33,35,-11,-11,-57,35,-11,-11,-57,11,-35,-35,-81]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(81,.yes 0),(35,.lo 1),(35,.lo 2),(11,.no 3),(57,.yes 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(33,.lo 12),(13,.no 13),(13,.no 14),(59,.no 15),(59,.yes 16),(13,.lo 17),(13,.lo 18),(33,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(11,.lo 28),(35,.no 29),(35,.no 30),(81,.no 31),(254,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window76 : Result 2 1 2 0 := by
  let r := fun i : Fin 5 => role 2 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [76,30,30,-16,64,18,18,-28,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64,16,-30,-30,-76]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65905:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65905:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(76,.yes 0),(30,.lo 1),(30,.lo 2),(16,.no 3),(64,.yes 4),(18,.yes 5),(18,.yes 6),(28,.hi 7),(52,.yes 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(34,.lo 12),(6,.meet 14 13 12),(52,.hi 15),(52,.yes 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(34,.lo 20),(6,.meet 22 21 20),(52,.hi 23),(28,.lo 24),(18,.no 25),(18,.no 26),(64,.no 27),(16,.lo 28),(30,.hi 29),(30,.hi 30),(76,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window83 : Result 3 1 0 0 := by
  let r := fun i : Fin 5 => role 3 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75,75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5889:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5889:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907518696:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907518696:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(75,.yes 0),(29,.lo 1),(29,.lo 2),(17,.no 3),(29,.lo 4),(17,.no 5),(17,.no 6),(63,.no 7),(63,.yes 8),(17,.yes 9),(17,.yes 10),(29,.hi 11),(17,.yes 12),(29,.hi 13),(29,.hi 14),(75,.hi 15),(75,.lo 16),(29,.lo 17),(29,.lo 18),(17,.no 19),(29,.lo 20),(17,.no 21),(17,.no 22),(63,.no 23),(63,.lo 24),(17,.lo 25),(17,.lo 26),(29,.no 27),(17,.lo 28),(29,.no 29),(29,.no 30),(75,.no 31),(27,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

theorem window90 : Result 5 0 0 0 := by
  let r := fun i : Fin 5 => role 5 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [115,69,69,23,69,23,23,-23,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,23,-23,-23,-69,-23,-69,-69,-115]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(115,.yes 0),(69,.lo 1),(69,.lo 2),(23,.lo 3),(69,.lo 4),(23,.lo 5),(23,.lo 6),(23,.no 7),(69,.lo 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(23,.lo 24),(23,.no 25),(23,.no 26),(69,.no 27),(23,.no 28),(69,.no 29),(69,.no 30),(115,.no 31),(115,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.Star

namespace OMA.Star
theorem all_windows (s c l h : ℕ) (center : c≤1) (size : s+c+l+h≤5) : Result s c l h := by
  have hs : s≤5 := by omega
  interval_cases s
  · interval_cases c
    · have hl : l≤5 := by omega
      interval_cases l
      · have hh : h≤5 := by omega
        interval_cases h
        · exact window0
        · exact window1
        · exact window2
        · exact window3
        · exact window4
        · exact window5
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window6
        · exact window7
        · exact window8
        · exact window9
        · exact window10
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window11
        · exact window12
        · exact window13
        · exact window14
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window15
        · exact window16
        · exact window17
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window18
        · exact window19
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window20
    · have hl : l≤4 := by omega
      interval_cases l
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window21
        · exact window22
        · exact window23
        · exact window24
        · exact window25
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window26
        · exact window27
        · exact window28
        · exact window29
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window30
        · exact window31
        · exact window32
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window33
        · exact window34
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window35
  · interval_cases c
    · have hl : l≤4 := by omega
      interval_cases l
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window36
        · exact window37
        · exact window38
        · exact window39
        · exact window40
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window41
        · exact window42
        · exact window43
        · exact window44
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window45
        · exact window46
        · exact window47
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window48
        · exact window49
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window50
    · have hl : l≤3 := by omega
      interval_cases l
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window51
        · exact window52
        · exact window53
        · exact window54
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window55
        · exact window56
        · exact window57
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window58
        · exact window59
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window60
  · interval_cases c
    · have hl : l≤3 := by omega
      interval_cases l
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window61
        · exact window62
        · exact window63
        · exact window64
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window65
        · exact window66
        · exact window67
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window68
        · exact window69
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window70
    · have hl : l≤2 := by omega
      interval_cases l
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window71
        · exact window72
        · exact window73
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window74
        · exact window75
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window76
  · interval_cases c
    · have hl : l≤2 := by omega
      interval_cases l
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window77
        · exact window78
        · exact window79
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window80
        · exact window81
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window82
    · have hl : l≤1 := by omega
      interval_cases l
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window83
        · exact window84
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window85
  · interval_cases c
    · have hl : l≤1 := by omega
      interval_cases l
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window86
        · exact window87
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window88
    · have hl : l≤0 := by omega
      interval_cases l
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window89
  · interval_cases c
    · have hl : l≤0 := by omega
      interval_cases l
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window90
    · omega
end OMA.Star
#print axioms OMA.Star.all_windows
