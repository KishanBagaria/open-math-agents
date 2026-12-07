import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact generalized diagonalization of the symmetrized Boolean zeta matrix. -/
namespace OMA.BooleanPencil
open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

def tensor (n : ℕ) (A : Two R) : Matrix (Bits n) (Bits n) R :=
  fun s t => ∏ i, A (s i) (t i)

theorem tensor_mul (n : ℕ) (A B : Two R) :
    tensor n (A * B) = tensor n A * tensor n B := by
  ext x y
  simp only [tensor, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem tensor_smul (n : ℕ) (a : R) (A : Two R) :
    tensor n (a • A) = a ^ n • tensor n A := by
  ext x y
  simp [tensor, Finset.prod_mul_distrib, smul_eq_mul]

theorem tensor_diagonal (n : ℕ) (v : Fin 2 → R) :
    tensor n (Matrix.diagonal v) = Matrix.diagonal (fun s => ∏ i, v (s i)) := by
  ext x y
  classical
  by_cases h : x = y
  · subst y
    simp [tensor]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

def U : Two R := !![1, 1; 0, 1]
def H : Two R := U + U.transpose
def frame (r : R) : Two R := !![1,1; r-2,1-r]
def dual (r : R) : Two R := !![1-r,-1; 2-r,1]
def first (r : R) : Fin 2 → R := ![r,3-r]
def second (r : R) : Fin 2 → R := ![3-r,r]

theorem frame_dual (r : R) (n : ℕ) :
    tensor n (dual r) * tensor n (frame r) =
      Matrix.diagonal (fun _ => (3 - 2*r)^n) := by
  have h : dual r * frame r = Matrix.diagonal (fun _ => 3-2*r) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dual, frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
  rw [← tensor_mul, h, tensor_diagonal]
  simp

private theorem two_id (r : R) (hr : r^2 = 3*r-3) :
    (3:R) • (U * frame r) = (H * frame r) * Matrix.diagonal (first r) ∧
    (3:R) • (U.transpose * frame r) = (H * frame r) * Matrix.diagonal (second r) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U,H,frame,first,second,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.transpose_apply,smul_eq_mul,Matrix.add_apply] <;>
    (ring_nf; rw [hr]; ring)

/-- The two terms of the generalized eigenvalue follow the bits in the column index. -/
def weight (r : R) {n : ℕ} (s : Bits n) : R :=
  (∏ i, first r (s i)) + ∏ i, second r (s i)

theorem pencil_diagonalization (n : ℕ) (r : R) (hr : r^2 = 3*r-3) :
    (3:R)^n • ((tensor n U + (tensor n U).transpose) * tensor n (frame r)) =
      tensor n H * tensor n (frame r) * Matrix.diagonal (weight r) := by
  have h₁ := congrArg (tensor n) (two_id r hr).1
  have h₂ := congrArg (tensor n) (two_id r hr).2
  simp only [tensor_mul, tensor_diagonal, tensor_smul] at h₁ h₂
  have ht : tensor n (U.transpose : Two R) = (tensor n U).transpose := rfl
  rw [ht] at h₂
  rw [add_mul, smul_add, h₁, h₂, ← mul_add]
  congr 1
  ext s t
  by_cases h : s = t
  · subst t; simp [weight]
  · simp [h]

/-- On bit vectors, the tensor power is exactly the Boolean inclusion matrix. -/
theorem zeta_entry (n : ℕ) (x y : Bits n) :
    tensor n (U : Two R) x y = if (∀ i, x i ≤ y i) then 1 else 0 := by
  classical
  have hu (i j : Fin 2) : (U : Two R) i j = if i ≤ j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [U]
  by_cases h : ∀ i, x i ≤ y i
  · simp [tensor, hu, h]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hu, hi])

end OMA.BooleanPencil
