import WeightedTransfer
import Mathlib.Tactic.NormNum

namespace OMA.PhanTransfer
open Finset

variable {α : Type*} [DecidableEq α]

def cubeWithTop (P Q : Finset α) : Finset (Finset α) := insert (P ∪ Q) P.powerset

theorem cubeWithTop_closed (P Q : Finset α) : ∀ A ∈ cubeWithTop P Q,
    ∀ B ∈ cubeWithTop P Q, A ∪ B ∈ cubeWithTop P Q := by
  intro A hA B hB
  simp only [cubeWithTop,mem_insert,mem_powerset] at *
  rcases hA with rfl|a <;> rcases hB with rfl|b
  · exact Or.inl (union_idempotent _)
  · exact Or.inl (union_eq_left.mpr (b.trans subset_union_left))
  · exact Or.inl (union_eq_right.mpr (a.trans subset_union_left))
  · exact Or.inr (union_subset a b)

private theorem not_inside (P Q : Finset α) (d : Disjoint P Q) (hq : Q.Nonempty) :
    P ∪ Q ∉ P.powerset := by
  intro h
  obtain ⟨i,hi⟩ := hq
  exact disjoint_left.mp d ((mem_powerset.mp h) (mem_union_right P hi)) hi

private theorem cube_balance {P Q : Finset α} (d : Disjoint P Q) (hq : Q.Nonempty)
    (i : α) (hi : i ∈ P ∪ Q) : balance (cubeWithTop P Q) ∅ i =
    if i∈P then 1 else 1-(2:ℤ)^P.card := by
  have cd : (cubeWithTop P Q).card = 2^P.card+1 := by
    rw [cubeWithTop,card_insert_of_notMem (not_inside P Q d hq),card_powerset]
  have e : ((cubeWithTop P Q).filter (fun A => ∅ ⊆ A ∧ i ∉ A)) = (P.erase i).powerset := by
    ext A
    simp only [mem_filter,empty_subset,true_and,cubeWithTop,mem_insert,mem_powerset,subset_erase]
    constructor
    · rintro ⟨h,ni⟩
      rcases h with rfl|h
      · exact (ni hi).elim
      · exact ⟨h,ni⟩
    · rintro ⟨h,ni⟩
      exact ⟨Or.inr h,ni⟩
  simp only [balance,e,filter_true_of_mem (fun _ _ => empty_subset _),cd,card_powerset]
  by_cases h : i∈P
  · rw [if_pos h,card_erase_of_mem h]
    have eq : P.card = (P.card-1)+1 := by have := card_pos.mpr ⟨i,h⟩; omega
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    conv_lhs => lhs; lhs; rw [eq,pow_succ]
    ring
  · rw [if_neg h,erase_eq_of_notMem h]
    push_cast
    ring

/-- There are k free coordinates P, while Q can occur only in the added top.
For a weighted fiber to be nonnegative, P must compensate the full deficit
on Q.  Here B=∅; positive-degree lifts preserve all the active balances. -/
theorem cube_distortion {P Q : Finset α} (d : Disjoint P Q) (hq : Q.Nonempty)
    (w : α → ℝ) (r : ℝ) (lo hi : ℝ) (positive : 0<lo) (R : hi≤r*lo)
    (loQ : ∀ i∈Q, lo≤w i) (hiP : ∀ i∈P, w i≤hi)
    (h : 0≤∑ i ∈ P ∪ Q, w i * (balance (cubeWithTop P Q) ∅ i:ℝ)) :
    (Q.card:ℝ)*((2:ℝ)^P.card-1) ≤ (P.card:ℝ)*r := by
  let N : ℝ := 2^P.card-1
  have Npos : 0≤N := by dsimp [N]; exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have mass : (∑ i ∈ Q, w i)*N ≤ ∑ i ∈ P, w i := by
    rw [sum_union d] at h
    have sp : (∑ i∈P, w i*(balance (cubeWithTop P Q) ∅ i:ℝ))=∑ i∈P,w i := by
      apply sum_congr rfl
      intro i h
      rw [cube_balance d hq i (mem_union_left Q h),if_pos h,Int.cast_one,mul_one]
    have sq : (∑ i∈Q, w i*(balance (cubeWithTop P Q) ∅ i:ℝ))= -(∑ i∈Q,w i)*N := by
      rw [neg_mul,sum_mul,← sum_neg_distrib]
      apply sum_congr rfl
      intro i h
      have e : i∉P := fun a => disjoint_left.mp d a h
      rw [cube_balance d hq i (mem_union_right P h),if_neg e]
      push_cast
      dsimp [N]
      ring
    rw [sp,sq] at h
    linarith
  have A : (Q.card:ℝ)*lo ≤ ∑ i∈Q,w i := by simpa using
      (sum_le_sum (s:=Q) (fun i h => loQ i h))
  have B : (∑ i∈P,w i) ≤ (P.card:ℝ)*hi := by simpa using
      (sum_le_sum (s:=P) (fun i h => hiP i h))
  have C := (((mul_le_mul_of_nonneg_right A Npos).trans mass).trans B).trans
    (mul_le_mul_of_nonneg_left R (Nat.cast_nonneg P.card))
  apply le_of_mul_le_mul_right _ positive
  dsimp [N] at C
  nlinarith only [C]

#print axioms cube_distortion
end OMA.PhanTransfer
