import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.SquarefreeInverse
open Finset

private lemma prime_power_estimate (p e : ℕ) (hp : p.Prime) :
    (e+1)^4 ≤ ((if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1))*p^e := by
  let L := (if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1)
  change (e+1)^4 ≤ L*p^e
  induction e with
  | zero => dsimp [L]; split <;> split <;> split <;> split <;> split <;> split <;> decide
  | succ e ih =>
    by_cases he : 5 ≤ e
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
      have ratio : (5+t+1+1)^4 ≤ 2*(5+t+1)^4 := by ring_nf; omega
      have h := Nat.mul_le_mul_left ((5+t+1)^4) hp.two_le
      rw [pow_succ p, ←Nat.mul_assoc]
      exact ratio.trans ((by simpa [Nat.mul_comm] using h : 2*(5+t+1)^4 ≤ (5+t+1)^4*p).trans (Nat.mul_le_mul_right p ih))
    · by_cases hbig : 16 ≤ p
      · have bound : e+1+1 ≤ 2*(e+1) := by omega
        have pow4 := Nat.pow_le_pow_left bound 4
        rw [Nat.mul_pow] at pow4
        rw [pow_succ p, ←Nat.mul_assoc]
        exact pow4.trans (by calc
          2^4*(e+1)^4 = (e+1)^4*16 := by ring
          _ ≤ (L*p^e)*p := Nat.mul_le_mul ih hbig)
      · have a := hp.two_le
        have ee : e ≤ 4 := by omega
        have pp : p ≤ 15 := by omega
        dsimp [L]
        interval_cases e <;> interval_cases p <;> first | decide | exfalso; revert hp; decide

/-- A uniform explicit divisor bound, including n = 1. -/
theorem divisor_fourth_bound (n : ℕ) (hn : 0<n) : n.divisors.card^4 ≤ 19680*n := by
  let L := fun p : ℕ => (if p=2 then 41 else 1)*(if p=3 then 10 else 1)*
      (if p=5 then 4 else 1)*(if p=7 then 3 else 1)*(if p=11 then 2 else 1)*
      (if p=13 then 2 else 1)
  have prodL : n.primeFactors.prod L ≤ 19680 := by
    dsimp [L]
    simp only [Finset.prod_mul_distrib,Finset.prod_ite_eq']
    split <;> split <;> split <;> split <;> split <;> split <;> decide
  rw [Nat.card_divisors hn.ne', ←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, L p*p^(n.factorization p) :=
      Finset.prod_le_prod' fun p h => prime_power_estimate _ _ (Nat.prime_of_mem_primeFactors h)
    _ = n.primeFactors.prod L * n := by rw [Finset.prod_mul_distrib]; exact congrArg (n.primeFactors.prod L * ·) (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    _ ≤ _ := Nat.mul_le_mul_right _ prodL

end OMA.SquarefreeInverse
