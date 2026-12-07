import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Reflection

namespace OMA.MirrorSieve

/-- Two rational points with denominator product at most B can occupy the same
half-open interval of width 1/B only when the points coincide. -/
theorem farey_cell {a b c d B : ℕ} (hb : 0 < b) (hd : 0 < d) (H : b*d ≤ B)
    (cell : a*B/b = c*B/d) : a*d = c*b := by
  have sep {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (H : b*d ≤ B)
      (cell : a*B/b = c*B/d) : ¬ a*d<c*b := by
    intro lt
    let h := a*B/b
    have lo : h*b ≤ a*B := Nat.div_mul_le_self _ _
    have hi : c*B < (h+1)*d := by
      apply (Nat.div_lt_iff_lt_mul hd).mp
      change c*B/d < a*B/b+1
      omega
    have lo' := Nat.mul_le_mul_right d lo
    have hi' := Nat.mul_lt_mul_of_pos_right hi hb
    have sep' := Nat.mul_le_mul_right B (show a*d+1 ≤ c*b by omega)
    have A : h*(b*d) ≤ B*(a*d) := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using lo'
    have C : B*(c*b) < h*(b*d) + b*d := by
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hi'
    have E : B*(a*d)+B ≤ B*(c*b) := by
      simpa [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using sep'
    omega
  have s := sep hb hd H cell
  have t := sep hd hb (by simpa [Nat.mul_comm] using H) cell.symm
  omega

/-- Summing a multiplicative upper bound over all fixed-length decimal words. -/
theorem cylinder_sum (L : ℕ) (w : ℚ) :
    (∑ digits : Fin L → Fin 10, ∏ j, if (digits j).val = 0 ∨ (digits j).val = 9 then 1 else w) =
      (2+8*w)^L := by
  let f (d : Fin 10) : ℚ := if d.val = 0 ∨ d.val = 9 then 1 else w
  have mass : (∑ d : Fin 10, f d) = 2+8*w := by
    simp [Fin.sum_univ_succ, f]
    ring
  change (∑ digits : Fin L → Fin 10, ∏ j, f (digits j)) = _
  rw [← Fintype.prod_sum]
  simp [mass]

end OMA.MirrorSieve
