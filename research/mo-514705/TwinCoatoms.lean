import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Two missing coatoms with identical columns in Phan's codimension-five problem

The final theorems `OMA.PhanSupport.twin_pair_weights` and
`OMA.PhanSupport.twin_pair_coordinate` apply to an arbitrary finite carrier.
Every local linear inequality is proved by Lean kernel arithmetic.
-/

namespace OMA.FivePartner
open Finset

def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
def v (D : Finset (Finset (Fin 5))) (s : ℕ) : ℤ := if mask s∈D then 1 else 0
def coef (a b : Option (Fin 5)) (s : ℕ) : ℤ :=
  ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*(if i∈mask s then -1 else 1)
theorem expand (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5)) :
    (∑ T∈D, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
          (if i∈T then -1 else 1)) = ∑ s∈range 32, coef a b s*v D s := by
  have bij : ∀ s∈range 32, ∀ t∈range 32, mask s=mask t → s=t := by decide +kernel
  have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
  let f (T : Finset (Fin 5)) := ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*
          (if i∈T then -1 else 1)
  change (∑ T∈D, f T) = _
  calc _ = ∑ T : Finset (Fin 5), if T∈D then f T else 0 := by rw [← sum_filter];simp
       _ = ∑ s∈range 32, if mask s∈D then f (mask s) else 0 := by
          rw [←total,sum_image (fun s hs t ht he => bij s hs t ht he)]
       _ = _ := sum_congr rfl fun s _ => by by_cases h : mask s∈D <;> simp [h,v,f,coef]

theorem vlo (D : Finset (Finset (Fin 5))) (s : ℕ) : 0 ≤ v D s := by unfold v; split <;> decide
theorem vhi (D : Finset (Finset (Fin 5))) (s : ℕ) : v D s ≤ 1 := by unfold v; split <;> decide
theorem vbot (D : Finset (Finset (Fin 5))) (bot : ∅∈D) : 1 ≤ v D 0 := by
  simp [v,show mask 0=∅ by decide,bot]
theorem vsing (D : Finset (Finset (Fin 5))) (a : Option (Fin 5))
    (sing : ∀ i, a≠some i → {i}∈D) (i : Fin 5) (hi : a≠some i) : 1≤v D (2^i.val) := by
  have eq : ∀ j : Fin 5, mask (2^j.val)={j} := by decide +kernel
  simp [v,eq,sing i hi]
theorem vzero (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5))
    (forces : ∀ X∈D,∀ i, a=some i → i∈X → ∃ j∈X,b=some j) (s : ℕ)
    (absent : ∃ i, a=some i ∧ i∈mask s ∧ ∀ j∈mask s, b≠some j) : v D s ≤ 0 := by
  obtain ⟨i,hi,hm,hn⟩ := absent
  have h : mask s∉D := by
    intro hc
    obtain ⟨j,hj,e⟩ := forces _ hc i hi hm
    exact hn j hj e
  simp [v,h]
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

namespace OMA.FiveTwin
open Finset OMA.FivePartner
theorem vsing2 (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5))
    (sing : ∀ i, a≠some i → b≠some i → {i}∈D) (i : Fin 5) (hi : a≠some i) (hj : b≠some i) :
    1 ≤ v D (2^i.val) := by
  have eq : ∀ j : Fin 5, mask (2^j.val)={j} := by decide +kernel
  simp [v,eq,sing i hi hj]
end OMA.FiveTwin

namespace OMA.FiveTwin
open Finset OMA.FivePartner
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
private theorem case01 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → (some (1:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (1:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 9, 5, 7, 3, 3, -1, 7, 3, 3, -1, 1, -3, -3, -7, 7, 3, 3, -1, 1, -3, -3, -7, 1, -3, -3, -7, -5, -9, -9, -13]
  have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (5:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (0:Fin 5)) (some (1:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (0:Fin 5)) (some (1:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have hi12 : v D 12 ≤ 1 := vhi D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) reverseForces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (0:Fin 5)) (some (1:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have hi20 : v D 20 ≤ 1 := vhi D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) reverseForces 22 (by decide +kernel)
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) reverseForces 26 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) reverseForces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  linarith only [yes0, lo1, lo2, hi3, yes4, lo5, lo6, yes8, lo9, lo10, hi11, hi12, no13, no14, yes16, lo17, lo18, hi19, hi20, no21, no22, no25, no26, no29, no30, hi31, cl23_15, cl27_7, cl28_15, cl28_23, cl28_27]

private theorem case02 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → (some (2:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (2:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 9, 5, 3, -1, 7, 3, 1, -3, 3, -1, -3, -7, 7, 3, 1, -3, 3, -1, -3, -7, 1, -3, -5, -9, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (5:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (0:Fin 5)) (some (2:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (0:Fin 5)) (some (2:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi10 : v D 10 ≤ 1 := vhi D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) reverseForces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (0:Fin 5)) (some (2:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have hi18 : v D 18 ≤ 1 := vhi D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) reverseForces 22 (by decide +kernel)
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) reverseForces 28 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) reverseForces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
  linarith only [yes0, lo1, yes2, lo3, lo4, hi5, lo6, yes8, lo9, hi10, no11, lo12, hi13, no14, yes16, lo17, hi18, no19, lo20, hi21, no22, no25, no27, no28, no30, hi31, cl23_15, cl26_15, cl26_23, cl29_7, cl29_26]

private theorem case03 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → (some (3:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (3:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 9, 5, 3, -1, 3, -1, -3, -7, 7, 3, 1, -3, 1, -3, -5, -9, 3, -1, -3, -7, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (5:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (0:Fin 5)) (some (3:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (0:Fin 5)) (some (3:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) reverseForces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (0:Fin 5)) (some (3:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) reverseForces 26 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) reverseForces 28 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) reverseForces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, hi6, no7, lo8, lo10, lo12, hi13, no14, yes16, lo17, no19, no21, no23, lo24, hi25, no26, hi27, no28, hi29, no30, hi31, cl22_15, cl27_15, cl27_22, cl29_11, cl29_22]

private theorem case04 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → (some (4:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) (some (4:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 7, 3, 1, -3, 1, -3, -5, -9, 9, 5, 3, -1, 3, -1, -3, -7, 3, -1, -3, -7, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (0:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (5:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (0:Fin 5)) (some (4:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (0:Fin 5)) (some (4:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (0:Fin 5)) (some (4:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi10 : v D 10 ≤ 1 := vhi D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have hi17 : v D 17 ≤ 1 := vhi D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) reverseForces 22 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) reverseForces 26 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) reverseForces 28 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) reverseForces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
  have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, hi6, no7, yes8, lo9, hi10, no11, no13, no15, lo16, hi17, lo18, lo20, hi21, no22, lo24, hi25, no26, no28, no30, hi31, cl23_14, cl27_14, cl27_23, cl29_14, cl29_19]

private theorem case05 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (0:Fin 5))≠some i → none≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (0:Fin 5)) none s*v D s := by
  let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
  have co : ∀ s∈range 32, coef (some (0:Fin 5)) none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (0:Fin 5)) none sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (0:Fin 5)) none sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) none forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (0:Fin 5)) none sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) none forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) none forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) none forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (0:Fin 5)) none sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) none forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) none forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) none forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) none forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) none forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) none forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no31 : v D 31 ≤ 0 := vzero D (some (0:Fin 5)) none forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, no13, hi14, no15, yes16, lo17, lo18, no19, lo20, no21, hi22, no23, lo24, no25, hi26, no27, hi28, no29, hi30, no31]

private theorem case10 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → (some (0:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (0:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 9, 5, 7, 3, 3, -1, 7, 3, 3, -1, 1, -3, -3, -7, 7, 3, 3, -1, 1, -3, -3, -7, 1, -3, -3, -7, -5, -9, -9, -13]
  have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (5:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (1:Fin 5)) (some (0:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (1:Fin 5)) (some (0:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have hi12 : v D 12 ≤ 1 := vhi D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) reverseForces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (1:Fin 5)) (some (0:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have hi20 : v D 20 ≤ 1 := vhi D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) reverseForces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) reverseForces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) (some (1:Fin 5)) reverseForces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  linarith only [yes0, lo1, lo2, hi3, yes4, lo5, lo6, yes8, lo9, lo10, hi11, hi12, no13, no14, yes16, lo17, lo18, hi19, hi20, no21, no22, no25, no26, no29, no30, hi31, cl23_15, cl27_7, cl28_15, cl28_23, cl28_27]

private theorem case12 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → (some (2:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (2:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 9, 3, 5, -1, 7, 1, 3, -3, 3, -3, -1, -7, 7, 1, 3, -3, 3, -3, -1, -7, 1, -5, -3, -9, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (1:Fin 5)) (some (2:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (1:Fin 5)) (some (2:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) reverseForces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (1:Fin 5)) (some (2:Fin 5)) sing 4 (by decide) (by decide)
  have hi17 : v D 17 ≤ 1 := vhi D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) reverseForces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) reverseForces 29 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
  linarith only [yes0, yes1, lo2, lo3, lo4, lo5, hi6, yes8, hi9, lo10, no11, lo12, no13, hi14, yes16, hi17, lo18, no19, lo20, no21, hi22, no26, no27, no28, no29, hi31, cl23_15, cl25_15, cl25_23, cl30_7, cl30_25]

private theorem case13 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → (some (3:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (3:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 9, 3, 5, -1, 3, -3, -1, -7, 7, 1, 3, -3, 1, -5, -3, -9, 3, -3, -1, -7, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (1:Fin 5)) (some (3:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (1:Fin 5)) (some (3:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) reverseForces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (1:Fin 5)) (some (3:Fin 5)) sing 4 (by decide) (by decide)
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) reverseForces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) reverseForces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
  linarith only [yes0, yes1, lo2, lo3, yes4, hi5, lo6, no7, lo8, lo9, lo12, no13, hi14, yes16, lo18, no19, no22, no23, lo24, no25, hi26, hi27, no28, no29, hi30, hi31, cl21_15, cl27_15, cl27_21, cl30_11, cl30_21]

private theorem case14 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → (some (4:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) (some (4:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 7, 1, 3, -3, 1, -5, -3, -9, 9, 3, 5, -1, 3, -3, -1, -7, 3, -3, -1, -7, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (1:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (1:Fin 5)) (some (4:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (1:Fin 5)) (some (4:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (1:Fin 5)) (some (4:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have hi18 : v D 18 ≤ 1 := vhi D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) reverseForces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) reverseForces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) reverseForces 29 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
  have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
  linarith only [yes0, yes1, lo2, lo3, yes4, hi5, lo6, no7, yes8, hi9, lo10, no11, no14, no15, lo16, lo17, hi18, lo20, no21, hi22, lo24, no25, hi26, no28, no29, hi31, cl23_13, cl27_13, cl27_23, cl30_13, cl30_19]

private theorem case15 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (1:Fin 5))≠some i → none≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (1:Fin 5)) none s*v D s := by
  let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
  have co : ∀ s∈range 32, coef (some (1:Fin 5)) none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (1:Fin 5)) none sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (1:Fin 5)) none sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) none forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (1:Fin 5)) none sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) none forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) none forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) none forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (1:Fin 5)) none sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) none forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) none forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) none forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) none forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) none forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) none forces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (1:Fin 5)) none forces 31 (by decide +kernel)
  linarith only [yes0, yes1, lo2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, hi13, no14, no15, yes16, lo17, lo18, no19, lo20, hi21, no22, no23, lo24, hi25, no26, no27, hi28, hi29, no30, no31]

private theorem case20 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → (some (0:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (0:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 9, 5, 3, -1, 7, 3, 1, -3, 3, -1, -3, -7, 7, 3, 1, -3, 3, -1, -3, -7, 1, -3, -5, -9, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (5:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (2:Fin 5)) (some (0:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (2:Fin 5)) (some (0:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi10 : v D 10 ≤ 1 := vhi D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (2:Fin 5)) (some (0:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have hi18 : v D 18 ≤ 1 := vhi D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) reverseForces 25 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) (some (2:Fin 5)) reverseForces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_26 : v D 29 + v D 26 ≤ 1 + v D 24 := vmeet D closed 29 26
  linarith only [yes0, lo1, yes2, lo3, lo4, hi5, lo6, yes8, lo9, hi10, no11, lo12, hi13, no14, yes16, lo17, hi18, no19, lo20, hi21, no22, no25, no27, no28, no30, hi31, cl23_15, cl26_15, cl26_23, cl29_7, cl29_26]

private theorem case21 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → (some (1:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (1:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 9, 3, 5, -1, 7, 1, 3, -3, 3, -3, -1, -7, 7, 1, 3, -3, 3, -3, -1, -7, 1, -5, -3, -9, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (2:Fin 5)) (some (1:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (2:Fin 5)) (some (1:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (2:Fin 5)) (some (1:Fin 5)) sing 4 (by decide) (by decide)
  have hi17 : v D 17 ≤ 1 := vhi D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) (some (2:Fin 5)) reverseForces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_15 : v D 25 + v D 15 ≤ 1 + v D 9 := vmeet D closed 25 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
  linarith only [yes0, yes1, lo2, lo3, lo4, lo5, hi6, yes8, hi9, lo10, no11, lo12, no13, hi14, yes16, hi17, lo18, no19, lo20, no21, hi22, no26, no27, no28, no29, hi31, cl23_15, cl25_15, cl25_23, cl30_7, cl30_25]

private theorem case23 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → (some (3:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (3:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 9, 3, 3, -3, 5, -1, -1, -7, 7, 1, 1, -5, 3, -3, -3, -9, 3, -3, -3, -9, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (2:Fin 5)) (some (3:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (2:Fin 5)) (some (3:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) reverseForces 11 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (2:Fin 5)) (some (3:Fin 5)) sing 4 (by decide) (by decide)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) reverseForces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) reverseForces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
  have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
  linarith only [yes0, yes1, yes2, hi3, lo4, lo5, lo6, no7, lo8, lo9, lo10, no11, hi14, yes16, lo20, no21, no22, no23, lo24, no25, no26, no27, hi28, hi29, hi30, hi31, cl19_15, cl29_15, cl29_19, cl30_13, cl30_19]

private theorem case24 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → (some (4:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) (some (4:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 7, 1, 1, -5, 3, -3, -3, -9, 9, 3, 3, -3, 5, -1, -1, -7, 3, -3, -3, -9, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (2:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (2:Fin 5)) (some (4:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (2:Fin 5)) (some (4:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (2:Fin 5)) (some (4:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) reverseForces 19 (by decide +kernel)
  have hi20 : v D 20 ≤ 1 := vhi D 20
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) reverseForces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) reverseForces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_23 : v D 29 + v D 23 ≤ 1 + v D 21 := vmeet D closed 29 23
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
  linarith only [yes0, yes1, yes2, hi3, lo4, lo5, lo6, no7, yes8, hi9, lo12, no13, no14, no15, lo16, lo17, lo18, no19, hi20, hi22, lo24, no25, no26, no27, hi28, hi31, cl23_11, cl29_11, cl29_23, cl30_11, cl30_21]

private theorem case25 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (2:Fin 5))≠some i → none≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (2:Fin 5)) none s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 10, 4, 4, -2, 8, 2, 2, -4, 4, -2, -2, -8, 8, 2, 2, -4, 4, -2, -2, -8, 2, -4, -4, -10, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef (some (2:Fin 5)) none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (4:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (2:Fin 5)) none sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (2:Fin 5)) none sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) none forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (2:Fin 5)) none sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) none forces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) none forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) none forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (2:Fin 5)) none sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) none forces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) none forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) none forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) none forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) none forces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) none forces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (2:Fin 5)) none forces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, lo4, lo5, lo6, no7, yes8, lo9, lo10, hi11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, no21, no22, no23, lo24, hi25, hi26, hi27, no28, no29, no30, no31]

private theorem case30 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → (some (0:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (0:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 9, 5, 3, -1, 3, -1, -3, -7, 7, 3, 1, -3, 1, -3, -5, -9, 3, -1, -3, -7, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (5:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (3:Fin 5)) (some (0:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (3:Fin 5)) (some (0:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) reverseForces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (3:Fin 5)) (some (0:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) reverseForces 19 (by decide +kernel)
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) reverseForces 21 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) (some (3:Fin 5)) reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, hi6, no7, lo8, lo10, lo12, hi13, no14, yes16, lo17, no19, no21, no23, lo24, hi25, no26, hi27, no28, hi29, no30, hi31, cl22_15, cl27_15, cl27_22, cl29_11, cl29_22]

private theorem case31 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → (some (1:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (1:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 9, 3, 5, -1, 3, -3, -1, -7, 7, 1, 3, -3, 1, -5, -3, -9, 3, -3, -1, -7, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (3:Fin 5)) (some (1:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (3:Fin 5)) (some (1:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) reverseForces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (3:Fin 5)) (some (1:Fin 5)) sing 4 (by decide) (by decide)
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) reverseForces 19 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) (some (3:Fin 5)) reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
  linarith only [yes0, yes1, lo2, lo3, yes4, hi5, lo6, no7, lo8, lo9, lo12, no13, hi14, yes16, lo18, no19, no22, no23, lo24, no25, hi26, hi27, no28, no29, hi30, hi31, cl21_15, cl27_15, cl27_21, cl30_11, cl30_21]

private theorem case32 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → (some (2:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (2:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 9, 3, 3, -3, 5, -1, -1, -7, 7, 1, 1, -5, 3, -3, -3, -9, 3, -3, -3, -9, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (3:Fin 5)) (some (2:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (3:Fin 5)) (some (2:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) reverseForces 7 (by decide +kernel)
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 11 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (3:Fin 5)) (some (2:Fin 5)) sing 4 (by decide) (by decide)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) reverseForces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) (some (3:Fin 5)) reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
  have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
  linarith only [yes0, yes1, yes2, hi3, lo4, lo5, lo6, no7, lo8, lo9, lo10, no11, hi14, yes16, lo20, no21, no22, no23, lo24, no25, no26, no27, hi28, hi29, hi30, hi31, cl19_15, cl29_15, cl29_19, cl30_13, cl30_19]

private theorem case34 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → (some (4:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) (some (4:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 7, 1, 1, -5, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 5, -1, -1, -7, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (3:Fin 5)) (some (4:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (3:Fin 5)) (some (4:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (3:Fin 5)) (some (4:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (3:Fin 5)) (some (4:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) forces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) reverseForces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) reverseForces 23 (by decide +kernel)
  have hi24 : v D 24 ≤ 1 := vhi D 24
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_27 : v D 29 + v D 27 ≤ 1 + v D 25 := vmeet D closed 29 27
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
  linarith only [yes0, yes1, yes2, hi3, yes4, hi5, lo8, lo9, lo10, no11, lo12, no13, no14, no15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, hi24, hi26, hi28, hi31, cl27_7, cl29_7, cl29_27, cl30_7, cl30_25]

private theorem case35 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (3:Fin 5))≠some i → none≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (3:Fin 5)) none s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 10, 4, 4, -2, 4, -2, -2, -8, 8, 2, 2, -4, 2, -4, -4, -10, 4, -2, -2, -8, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef (some (3:Fin 5)) none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (4:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (3:Fin 5)) none sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (3:Fin 5)) none sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (3:Fin 5)) none sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have hi7 : v D 7 ≤ 1 := vhi D 7
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) none forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) none forces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) none forces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) none forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D (some (3:Fin 5)) none sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) none forces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) none forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) none forces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) none forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) none forces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) none forces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (3:Fin 5)) none forces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, lo8, lo9, lo10, no11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, hi21, hi22, hi23, lo24, no25, no26, no27, no28, no29, no30, no31]

private theorem case40 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → (some (0:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (0:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 9, 7, 3, 7, 3, 1, -3, 7, 3, 1, -3, 1, -3, -5, -9, 9, 5, 3, -1, 3, -1, -3, -7, 3, -1, -3, -7, -3, -7, -9, -13]
  have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (0:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (7:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (5:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (4:Fin 5)) (some (0:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (4:Fin 5)) (some (0:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have hi6 : v D 6 ≤ 1 := vhi D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (4:Fin 5)) (some (0:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi10 : v D 10 ≤ 1 := vhi D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) reverseForces 11 (by decide +kernel)
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) reverseForces 13 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) (some (4:Fin 5)) reverseForces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have hi17 : v D 17 ≤ 1 := vhi D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 22 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 26 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 28 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) (some (0:Fin 5)) forces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
  have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl29_19 : v D 29 + v D 19 ≤ 1 + v D 17 := vmeet D closed 29 19
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, hi6, no7, yes8, lo9, hi10, no11, no13, no15, lo16, hi17, lo18, lo20, hi21, no22, lo24, hi25, no26, no28, no30, hi31, cl23_14, cl27_14, cl27_23, cl29_14, cl29_19]

private theorem case41 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → (some (1:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (1:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 7, 1, 3, -3, 7, 1, 3, -3, 1, -5, -3, -9, 9, 3, 5, -1, 3, -3, -1, -7, 3, -3, -1, -7, -3, -9, -7, -13]
  have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (1:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (4:Fin 5)) (some (1:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (4:Fin 5)) (some (1:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (4:Fin 5)) (some (1:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) reverseForces 11 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) (some (4:Fin 5)) reverseForces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have hi18 : v D 18 ≤ 1 := vhi D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) (some (1:Fin 5)) forces 29 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
  have cl27_23 : v D 27 + v D 23 ≤ 1 + v D 19 := vmeet D closed 27 23
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  have cl30_19 : v D 30 + v D 19 ≤ 1 + v D 18 := vmeet D closed 30 19
  linarith only [yes0, yes1, lo2, lo3, yes4, hi5, lo6, no7, yes8, hi9, lo10, no11, no14, no15, lo16, lo17, hi18, lo20, no21, hi22, lo24, no25, hi26, no28, no29, hi31, cl23_13, cl27_13, cl27_23, cl30_13, cl30_19]

private theorem case42 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → (some (2:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (2:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 9, 3, 3, -3, 7, 1, 1, -5, 3, -3, -3, -9, 9, 3, 3, -3, 5, -1, -1, -7, 3, -3, -3, -9, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (2:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (4:Fin 5)) (some (2:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (4:Fin 5)) (some (2:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (4:Fin 5)) (some (2:Fin 5)) sing 3 (by decide) (by decide)
  have hi9 : v D 9 ≤ 1 := vhi D 9
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) reverseForces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) (some (4:Fin 5)) reverseForces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 19 (by decide +kernel)
  have hi20 : v D 20 ≤ 1 := vhi D 20
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) (some (2:Fin 5)) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_23 : v D 29 + v D 23 ≤ 1 + v D 21 := vmeet D closed 29 23
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  have cl30_21 : v D 30 + v D 21 ≤ 1 + v D 20 := vmeet D closed 30 21
  linarith only [yes0, yes1, yes2, hi3, lo4, lo5, lo6, no7, yes8, hi9, lo12, no13, no14, no15, lo16, lo17, lo18, no19, hi20, hi22, lo24, no25, no26, no27, hi28, hi31, cl23_11, cl29_11, cl29_23, cl30_11, cl30_21]

private theorem case43 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → (some (3:Fin 5))≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) (some (3:Fin 5)) s*v D s := by
  let W : List ℤ := [13, 7, 7, 1, 7, 1, 1, -5, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 5, -1, -1, -7, -1, -7, -7, -13]
  have co : ∀ s∈range 32, coef (some (4:Fin 5)) (some (3:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (7:ℤ)*v D 2 + (1:ℤ)*v D 3 + (7:ℤ)*v D 4 + (1:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-7:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (4:Fin 5)) (some (3:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (4:Fin 5)) (some (3:Fin 5)) sing 1 (by decide) (by decide)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (4:Fin 5)) (some (3:Fin 5)) sing 2 (by decide) (by decide)
  have hi5 : v D 5 ≤ 1 := vhi D 5
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) reverseForces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) (some (4:Fin 5)) reverseForces 15 (by decide +kernel)
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) (some (3:Fin 5)) forces 23 (by decide +kernel)
  have hi24 : v D 24 ≤ 1 := vhi D 24
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_27 : v D 29 + v D 27 ≤ 1 + v D 25 := vmeet D closed 29 27
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_25 : v D 30 + v D 25 ≤ 1 + v D 24 := vmeet D closed 30 25
  linarith only [yes0, yes1, yes2, hi3, yes4, hi5, lo8, lo9, lo10, no11, lo12, no13, no14, no15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, hi24, hi26, hi28, hi31, cl27_7, cl29_7, cl29_27, cl30_7, cl30_25]

private theorem case45 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, (some (4:Fin 5))≠some i → none≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j) :
    0 ≤ ∑ s∈range 32, coef (some (4:Fin 5)) none s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 8, 2, 2, -4, 2, -4, -4, -10, 10, 4, 4, -2, 4, -2, -2, -8, 4, -2, -2, -8, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef (some (4:Fin 5)) none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (4:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D (some (4:Fin 5)) none sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D (some (4:Fin 5)) none sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D (some (4:Fin 5)) none sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have hi7 : v D 7 ≤ 1 := vhi D 7
  have yes8 : 1 ≤ v D 8 := vsing2 D (some (4:Fin 5)) none sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) none forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) none forces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) none forces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) none forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) none forces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) none forces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) none forces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) none forces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) none forces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) none forces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (4:Fin 5)) none forces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, yes8, lo9, lo10, hi11, lo12, hi13, hi14, hi15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, lo24, no25, no26, no27, no28, no29, no30, no31]

private theorem case50 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → (some (0:Fin 5))≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (0:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (0:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none (some (0:Fin 5)) s*v D s := by
  let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
  have co : ∀ s∈range 32, coef none (some (0:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := vsing2 D none (some (0:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D none (some (0:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D none (some (0:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no15 : v D 15 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D none (some (0:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no23 : v D 23 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no27 : v D 27 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no29 : v D 29 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no31 : v D 31 ≤ 0 := vzero D (some (0:Fin 5)) none reverseForces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, no13, hi14, no15, yes16, lo17, lo18, no19, lo20, no21, hi22, no23, lo24, no25, hi26, no27, hi28, no29, hi30, no31]

private theorem case51 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → (some (1:Fin 5))≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (1:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (1:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none (some (1:Fin 5)) s*v D s := by
  let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
  have co : ∀ s∈range 32, coef none (some (1:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D none (some (1:Fin 5)) sing 0 (by decide) (by decide)
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D none (some (1:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D none (some (1:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no14 : v D 14 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D none (some (1:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no22 : v D 22 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have no26 : v D 26 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have no30 : v D 30 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (1:Fin 5)) none reverseForces 31 (by decide +kernel)
  linarith only [yes0, yes1, lo2, lo3, yes4, lo5, lo6, no7, yes8, lo9, lo10, no11, lo12, hi13, no14, no15, yes16, lo17, lo18, no19, lo20, hi21, no22, no23, lo24, hi25, no26, no27, hi28, hi29, no30, no31]

private theorem case52 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → (some (2:Fin 5))≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (2:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (2:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none (some (2:Fin 5)) s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 10, 4, 4, -2, 8, 2, 2, -4, 4, -2, -2, -8, 8, 2, 2, -4, 4, -2, -2, -8, 2, -4, -4, -10, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef none (some (2:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (4:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D none (some (2:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D none (some (2:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have lo4 : 0 ≤ v D 4 := vlo D 4
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no7 : v D 7 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := vsing2 D none (some (2:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D none (some (2:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have hi25 : v D 25 ≤ 1 := vhi D 25
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no28 : v D 28 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (2:Fin 5)) none reverseForces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, lo4, lo5, lo6, no7, yes8, lo9, lo10, hi11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, no21, no22, no23, lo24, hi25, hi26, hi27, no28, no29, no30, no31]

private theorem case53 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → (some (3:Fin 5))≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (3:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (3:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none (some (3:Fin 5)) s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 10, 4, 4, -2, 4, -2, -2, -8, 8, 2, 2, -4, 2, -4, -4, -10, 4, -2, -2, -8, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef none (some (3:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (4:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D none (some (3:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D none (some (3:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D none (some (3:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have hi7 : v D 7 ≤ 1 := vhi D 7
  have lo8 : 0 ≤ v D 8 := vlo D 8
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no11 : v D 11 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no13 : v D 13 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 13 (by decide +kernel)
  have no14 : v D 14 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 14 (by decide +kernel)
  have no15 : v D 15 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := vsing2 D none (some (3:Fin 5)) sing 4 (by decide) (by decide)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (3:Fin 5)) none reverseForces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, lo8, lo9, lo10, no11, lo12, no13, no14, no15, yes16, lo17, lo18, hi19, lo20, hi21, hi22, hi23, lo24, no25, no26, no27, no28, no29, no30, no31]

private theorem case54 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → (some (4:Fin 5))≠some i → {i}∈D)
    (_closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,(some (4:Fin 5))=some j)
    (reverseForces : ∀ X∈D,∀ i : Fin 5, (some (4:Fin 5))=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none (some (4:Fin 5)) s*v D s := by
  let W : List ℤ := [14, 8, 8, 2, 8, 2, 2, -4, 8, 2, 2, -4, 2, -4, -4, -10, 10, 4, 4, -2, 4, -2, -2, -8, 4, -2, -2, -8, -2, -8, -8, -14]
  have co : ∀ s∈range 32, coef none (some (4:Fin 5)) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (2:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (4:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D none (some (4:Fin 5)) sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D none (some (4:Fin 5)) sing 1 (by decide) (by decide)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := vsing2 D none (some (4:Fin 5)) sing 2 (by decide) (by decide)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have hi7 : v D 7 ≤ 1 := vhi D 7
  have yes8 : 1 ≤ v D 8 := vsing2 D none (some (4:Fin 5)) sing 3 (by decide) (by decide)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have lo16 : 0 ≤ v D 16 := vlo D 16
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no19 : v D 19 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no21 : v D 21 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 21 (by decide +kernel)
  have no22 : v D 22 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 22 (by decide +kernel)
  have no23 : v D 23 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no25 : v D 25 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 25 (by decide +kernel)
  have no26 : v D 26 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 26 (by decide +kernel)
  have no27 : v D 27 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 27 (by decide +kernel)
  have no28 : v D 28 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 28 (by decide +kernel)
  have no29 : v D 29 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 29 (by decide +kernel)
  have no30 : v D 30 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 30 (by decide +kernel)
  have no31 : v D 31 ≤ 0 := vzero D (some (4:Fin 5)) none reverseForces 31 (by decide +kernel)
  linarith only [yes0, yes1, yes2, lo3, yes4, lo5, lo6, hi7, yes8, lo9, lo10, hi11, lo12, hi13, hi14, hi15, lo16, lo17, lo18, no19, lo20, no21, no22, no23, lo24, no25, no26, no27, no28, no29, no30, no31]

private theorem case55 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀ i : Fin 5, none≠some i → none≠some i → {i}∈D)
    (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,none=some j)
    (_reverseForces : ∀ X∈D,∀ i : Fin 5, none=some i → i∈X → ∃ j∈X,none=some j) :
    0 ≤ ∑ s∈range 32, coef none none s*v D s := by
  let W : List ℤ := [15, 9, 9, 3, 9, 3, 3, -3, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 3, -3, -3, -9, -3, -9, -9, -15]
  have co : ∀ s∈range 32, coef none none s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := vsing2 D none none sing 0 (by decide) (by decide)
  have yes2 : 1 ≤ v D 2 := vsing2 D none none sing 1 (by decide) (by decide)
  have yes4 : 1 ≤ v D 4 := vsing2 D none none sing 2 (by decide) (by decide)
  have yes8 : 1 ≤ v D 8 := vsing2 D none none sing 3 (by decide) (by decide)
  have yes16 : 1 ≤ v D 16 := vsing2 D none none sing 4 (by decide) (by decide)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]
theorem twin_local_score (D : Finset (Finset (Fin 5))) (a b : Option (Fin 5))
    (hsep : ∀ k, a=some k → b≠some k) (bot : ∅∈D) (sing : ∀ i, a≠some i → b≠some i → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (forces : ∀ X∈D,∀ i, a=some i → i∈X → ∃ j∈X,b=some j) (reverseForces : ∀ X∈D,∀ i, b=some i → i∈X → ∃ j∈X,a=some j) :
    0 ≤ ∑ T∈D, ∑ i : Fin 5, (if a=some i ∨ b=some i then (2:ℤ) else 3)*(if i∈T then -1 else 1) := by
  rw [expand]
  cases a with
  | none =>
    cases b with
    | none => exact case55 D bot sing closed forces reverseForces
    | some j =>
      fin_cases j
      · exact case50 D bot sing closed forces reverseForces
      · exact case51 D bot sing closed forces reverseForces
      · exact case52 D bot sing closed forces reverseForces
      · exact case53 D bot sing closed forces reverseForces
      · exact case54 D bot sing closed forces reverseForces
  | some i =>
    cases b with
    | none =>
      fin_cases i
      · exact case05 D bot sing closed forces reverseForces
      · exact case15 D bot sing closed forces reverseForces
      · exact case25 D bot sing closed forces reverseForces
      · exact case35 D bot sing closed forces reverseForces
      · exact case45 D bot sing closed forces reverseForces
    | some j =>
      fin_cases i <;> fin_cases j
      · exact (hsep 0 rfl rfl).elim
      · exact case01 D bot sing closed forces reverseForces
      · exact case02 D bot sing closed forces reverseForces
      · exact case03 D bot sing closed forces reverseForces
      · exact case04 D bot sing closed forces reverseForces
      · exact case10 D bot sing closed forces reverseForces
      · exact (hsep 1 rfl rfl).elim
      · exact case12 D bot sing closed forces reverseForces
      · exact case13 D bot sing closed forces reverseForces
      · exact case14 D bot sing closed forces reverseForces
      · exact case20 D bot sing closed forces reverseForces
      · exact case21 D bot sing closed forces reverseForces
      · exact (hsep 2 rfl rfl).elim
      · exact case23 D bot sing closed forces reverseForces
      · exact case24 D bot sing closed forces reverseForces
      · exact case30 D bot sing closed forces reverseForces
      · exact case31 D bot sing closed forces reverseForces
      · exact case32 D bot sing closed forces reverseForces
      · exact (hsep 3 rfl rfl).elim
      · exact case34 D bot sing closed forces reverseForces
      · exact case40 D bot sing closed forces reverseForces
      · exact case41 D bot sing closed forces reverseForces
      · exact case42 D bot sing closed forces reverseForces
      · exact case43 D bot sing closed forces reverseForces
      · exact (hsep 4 rfl rfl).elim
end OMA.FiveTwin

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

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]

/-- Give any k-vertex window coordinate labels while preserving each row of its trace. -/
theorem window_labels (D : Finset (Finset α)) (C : Finset α) {k : ℕ} (size : C.card=k) :
    ∃ (f : Fin k ↪ α) (L : Finset (Finset (Fin k))),
      (univ : Finset (Fin k)).map f=C ∧ L.map (mapEmbedding f).toEmbedding=trace D C ∧
      ∀ A, A∈L ↔ A.map f ∈ D := by
  classical
  let e : Fin k ≃ C := Fintype.equivOfCardEq (by simp [size])
  let f : Fin k ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have vals : (univ:Finset (Fin k)).map f = C := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro h
      obtain ⟨i,eq⟩ := e.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val eq⟩
  let L := (univ : Finset (Fin k)).powerset.filter (fun A => A.map f ∈ D)
  have lm (A : Finset (Fin k)) : A ∈ L ↔ A.map f ∈ D := by simp [L]
  refine ⟨f,L,vals,?_,lm⟩
  ext A
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(lm _).mp hX,(map_subset_map.mpr (subset_univ X)).trans_eq vals⟩
  · intro h
    obtain ⟨hD,hC⟩ := mem_filter.mp h
    let X := univ.filter (fun i => f i ∈ A)
    have eq : X.map f = A := by
      ext a
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro ha
        obtain ⟨i,_,rfl⟩ := mem_map.mp (vals ▸ hC ha)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact mem_map.mpr ⟨X,(lm _).mpr (eq ▸ hD),eq⟩

theorem score_as_sum (D : Finset (Finset α)) (i : α) :
  score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1) := by
  have signed (T : Finset α) : (if i∈T then (-1:ℤ) else 1) = 1 - 2*(if i∈T then 1 else 0) := by
    split <;> decide
  simp_rw [signed]
  rw [sum_sub_distrib,←mul_sum]
  simp [score,column]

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

end OMA.PhanSupport

namespace OMA.PhanSupport
open Finset OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

private noncomputable def twinMark {k : ℕ} (f : Fin k ↪ α) (a : α) : Option (Fin k) := by
  classical
  exact if h : ∃ i,f i=a then some h.choose else none

private theorem twinMark_some {k : ℕ} (f : Fin k ↪ α) (a : α) (i : Fin k) :
    twinMark f a = some i ↔ f i = a := by
  classical
  unfold twinMark
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · exact fun eq => eq ▸ h.choose_spec
    · intro eq
      exact f.injective (h.choose_spec.trans eq.symm)
  next h =>
    simp
    exact fun eq => h ⟨i,eq⟩

theorem five_twin_window
    (D : Finset (Finset α)) (U C : Finset α) (a b : α) (hab : a≠b)
    (sub : C⊆U) (size : C.card=5) (bot : ∅∈D)
    (sing : ∀ i∈U, i≠a → i≠b → {i}∈D) (closed : ∀ X∈D,∀ Y∈D,X∩Y∈D)
    (forces : ∀ X∈D, a∈X ↔ b∈X) :
    0 ≤ ∑ i∈C, (if i=a ∨ i=b then (2:ℤ) else 3)*score (trace D C) i := by
  classical
  obtain ⟨f,L,vals,same,lm⟩ := window_labels D C size
  have fIn (i) : f i ∈ C := vals ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have zero : ∅∈L := (lm _).mpr (by simpa using bot)
  have one (i) (hi : twinMark f a ≠ some i) (hj : twinMark f b ≠ some i) : {i}∈L := by
    apply (lm _).mpr
    rw [map_singleton]
    exact sing _ (sub (fIn _)) (fun eq => hi ((twinMark_some ..).mpr eq)) (fun eq => hj ((twinMark_some ..).mpr eq))
  have two (X) (hX : X∈L) (Y) (hY : Y∈L) : X∩Y∈L := by
    apply (lm _).mpr
    rw [map_inter]
    exact closed _ ((lm _).mp hX) _ ((lm _).mp hY)
  have imp (X) (hX : X∈L) (i) (ai : twinMark f a = some i) (ix : i∈X) :
      ∃ j∈X, twinMark f b=some j := by
    have inm : a ∈ X.map f := mem_map.mpr ⟨i,ix,(twinMark_some ..).mp ai⟩
    obtain ⟨j,jx,eq⟩ := mem_map.mp ((forces _ ((lm _).mp hX)).mp inm)
    exact ⟨j,jx,(twinMark_some ..).mpr eq⟩
  have reverseImp (X) (hX : X∈L) (i) (ai : twinMark f b = some i) (ix : i∈X) :
      ∃ j∈X, twinMark f a=some j := by
    have inm : b ∈ X.map f := mem_map.mpr ⟨i,ix,(twinMark_some ..).mp ai⟩
    obtain ⟨j,jx,eq⟩ := mem_map.mp ((forces _ ((lm _).mp hX)).mpr inm)
    exact ⟨j,jx,(twinMark_some ..).mpr eq⟩
  have sep (i) (ai : twinMark f a=some i) (bi : twinMark f b=some i) : False :=
    hab (((twinMark_some ..).mp ai).symm.trans ((twinMark_some ..).mp bi))
  have h := OMA.FiveTwin.twin_local_score L (twinMark f a) (twinMark f b) sep zero one two imp reverseImp
  simp only [twinMark_some] at h
  rw [sum_comm] at h
  rw [←same,←vals,sum_map]
  simp only [score_map]
  simpa only [score_as_sum,mul_sum] using h


/-- If all coatoms except those at a twin pair are present, the pair receives weight
two and every other coordinate receives weight three, simultaneously on all five-windows. -/
theorem twin_pair_weights (U : Finset α) (F : Finset (Finset α)) (hU : U∈F)
    (hsub : ∀ X∈F,X⊆U) (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5)
    (a b : α) (aU : a∈U) (bU : b∈U) (ab : a≠b)
    (twinned : ∀ X∈F, a∈X ↔ b∈X) (others : ∀ i∈U, i≠a → i≠b → U.erase i∈F) :
    ∀ B∈U.powersetCard m,
      0 ≤ ∑ i∈U \ B, (if i=a ∨ i=b then (2:ℤ) else 3)*balance F B i := by
  let D := complementFamily U F
  have sing (i) (hu : i∈U) (ha : i≠a) (hb : i≠b) : {i}∈D := by
    apply mem_image.mpr
    refine ⟨U.erase i,others _ hu ha hb,?_⟩
    ext x
    by_cases h : x=i
    · subst x; simp [hu]
    · simp [h]
  have twins' (X) (hx : X∈D) : a∈X ↔ b∈X := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    simp only [mem_sdiff,aU,bU,true_and]
    exact not_congr (twinned _ ha)
  intro B hB
  obtain ⟨bSub,bSize⟩ := mem_powersetCard.mp hB
  have five : (U \ B).card=5 := by rw [card_sdiff_of_subset bSub,size,bSize]; omega
  have hs := five_twin_window D U (U \ B) a b ab sdiff_subset five (complement_empty hU)
    sing (complement_closed union) twins'
  apply hs.trans_eq
  exact sum_congr rfl (fun i hi => congrArg (fun z : ℤ => (if i=a ∨ i=b then (2:ℤ) else 3)*z)
    (complement_score hsub bSub (mem_sdiff.mp hi).1))

theorem twin_pair_coordinate (U : Finset α) (F : Finset (Finset α)) (hU : U∈F)
    (hsub : ∀ X∈F,X⊆U) (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5)
    (a b : α) (aU : a∈U) (bU : b∈U) (ab : a≠b)
    (twinned : ∀ X∈F, a∈X ↔ b∈X) (others : ∀ i∈U, i≠a → i≠b → U.erase i∈F)
    (c : Finset α → ℝ) (hc : ∀ B, 0≤c B) :
    ∃ k∈U, (∑ A∈F.filter (k ∉ ·), ∑ B∈A.powersetCard m, c B) ≤
      ∑ A∈F.filter (k ∈ ·), ∑ B∈(A.erase k).powersetCard m, c B := by
  let w (i : α) : ℕ := if i=a ∨ i=b then 2 else 3
  have pos (i : α) (_ : i∈U) : 0<w i := by dsimp [w]; split <;> decide
  apply weighted_transfer ⟨a,aU⟩ F hsub m w pos _ c hc
  intro B hB
  simpa [w,apply_ite] using twin_pair_weights U F hU hsub union m size a b aU bU ab twinned others B hB

end OMA.PhanSupport
