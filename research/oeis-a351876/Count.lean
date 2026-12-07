import Basin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.A351876Basin
open OMA.S_oeis_a351876 Finset

def digitValue (d : Fin 10) : ℕ := if d.val=0 then 1 else d.val

def weight (d : Fin 10) : ℕ := [8,8,4,8,2,16,4,8,1,8][d.val]!

private theorem value_pos (d : Fin 10) : 0<digitValue d := by unfold digitValue; split <;> omega

private theorem local_weight : ∀ d : Fin 10,
    weight d*2^((digitValue d).factorization 2)=8*2^((digitValue d).factorization 5) := by
  decide +kernel

private theorem equal_weight {L : ℕ} (w : Fin L → Fin 10)
    (h : nonzeroDigitCube ((∏ i, digitValue (w i))^3) = 1) :
    ∏ i, weight (w i) = 8^L := by
  have balance := balanced_root _ (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (value_pos (w i)).ne')) h
  rw [Nat.factorization_prod (fun i _ => (value_pos (w i)).ne')] at balance
  simp only [Finsupp.finsetSum_apply] at balance
  have eq := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => local_weight (w i))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, balance] at eq
  exact Nat.eq_of_mul_eq_mul_right (by positivity) eq

/-- The numerator 67 and denominator 8 give a strict exponential saving
compared with 10^L for all length-L padded decimal words. -/
theorem two_step_word_bound (L : ℕ) :
    ((Finset.univ : Finset (Fin L → Fin 10)).filter fun w =>
      nonzeroDigitCube ((∏ i, digitValue (w i))^3) = 1).card * 8^L ≤ 67^L := by
  let S := (Finset.univ : Finset (Fin L → Fin 10)).filter fun w =>
      nonzeroDigitCube ((∏ i, digitValue (w i))^3) = 1
  change S.card * 8^L ≤ _
  have block : ∑ d : Fin 10, weight d = 67 := by decide +kernel
  calc
    S.card*8^L = ∑ _w ∈ S, 8^L := by simp
    _ = ∑ w ∈ S, ∏ i, weight (w i) := Finset.sum_congr rfl (fun w hw =>
      (equal_weight w (Finset.mem_filter.mp hw).2).symm)
    _ ≤ ∑ w : Fin L → Fin 10, ∏ i, weight (w i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (by intros; omega)
    _ = 67^L := by rw [←Fintype.sum_pow,block]

end OMA.A351876Basin
