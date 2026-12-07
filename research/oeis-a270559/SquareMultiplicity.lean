import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.QuarticWitness

/-- Every prime factor of a square residual's discriminant splits in ℤ[√−2].
The identity (4q)² ≡ −2 is immediate when 8q² + 1 vanishes modulo p. -/
theorem square_split {q p : ℕ} (hp : p ∈ (8 * q ^ 2 + 1).primeFactors) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨prime⟩
  have odd : p ≠ 2 := by rintro rfl; omega
  apply (ZMod.exists_sq_eq_neg_two_iff odd).mp
  have val := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at val
  refine ⟨4 * (q : ZMod p), ?_⟩
  linear_combination -2 * val

/-- The multiplicity correction for positive squares is exactly compositeness. -/
theorem square_multiplicity {q : ℕ} (hq : 0 < q) :
    let N := 8 * q ^ 2 + 1
    (3 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3),
      (N.factorization p + 1)) ↔ ¬ N.Prime := by
  intro N
  have big : 1 < N := by
    dsimp [N]
    have sq : 0 < q ^ 2 := pow_pos hq _
    omega
  have split : N.primeFactors.filter (fun p => p % 8 = 1 ∨ p % 8 = 3) = N.primeFactors :=
    Finset.filter_true_of_mem (fun _ h => square_split h)
  rw [split, ← Nat.card_divisors (by omega : N ≠ 0)]
  constructor
  · intro count prime
    rw [prime.divisors] at count
    simp [Ne.symm prime.ne_one] at count
  · intro composite
    let p := N.minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have pnot : p ≠ N := fun he => composite (he ▸ prime)
    have pn : p ∣ N := Nat.minFac_dvd _
    have sub : ({1,p,N} : Finset ℕ) ⊆ N.divisors := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl|rfl|rfl <;> simp [Nat.mem_divisors,pn,show N ≠ 0 by omega]
    have count := Finset.card_le_card sub
    simpa [pnot, prime.ne_one, Ne.symm prime.ne_one, show (1 : ℕ) ≠ N by omega] using count

end OMA.QuarticWitness
