import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.PrimeSquareOrbits

/-- Adding a fixed positive cost can make a square into a square for at most
as many nonnegative starting bases as the positive cost has divisors. -/
theorem square_candidates (c : ℕ) (hc : 0 < c) (S : Finset ℕ)
    (hS : ∀ p ∈ S, IsSquare (p^2+c)) : S.card ≤ c.divisors.card := by
  classical
  let d (p : ℕ) := Nat.sqrt (p^2+c)-p
  have factor {p : ℕ} (hp : p ∈ S) : 0 < d p ∧ d p * (2*p+d p) = c := by
    obtain ⟨t, ht⟩ := hS p hp
    have eq : p^2+c = t^2 := by simpa only [pow_two] using ht
    have pt : p < t := by
      by_contra! h
      have hh := Nat.mul_le_mul h h
      nlinarith only [eq,hc,hh]
    have val : d p + p = t := by dsimp [d]; rw [eq,Nat.sqrt_eq']; omega
    constructor <;> nlinarith only [eq,pt,val]
  apply Finset.card_le_card_of_injOn d
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨_,(factor hp).2.symm⟩,hc.ne'⟩
  · intro p hp q hq heq
    have a := (factor hp).2
    have b := (factor hq).2
    change d p = d q at heq
    rw [← heq] at b
    have h := Nat.eq_of_mul_eq_mul_left (factor hp).1 (a.trans b.symm)
    omega

end OMA.PrimeSquareOrbits
