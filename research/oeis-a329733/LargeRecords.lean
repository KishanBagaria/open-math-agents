import Asymptotic
import Mathlib.Tactic.Linarith

namespace OMA.CubeConverse
open OMA.S_oeis_a329733

def potentialException (p q : ℕ) : Prop :=
  q = p+2 ∧ ((3*p+1)/2).Prime ∧ ((3*p+5)/2).Prime ∧
    (3*p+2).Prime ∧ (3*p+4).Prime

def closeComparisons : Prop := ∀ p q : ℕ, 2^20 ≤ p → p < q →
  p.Prime → q.Prime → 100*q ≤ 151*p → ¬potentialException p q → a p < a q

/-- The local inequality is the remaining combinatorial input of the manuscript. -/
theorem large_prime_beats_every_earlier_nonexception (localStep : closeComparisons)
    {q : ℕ} (hq : q.Prime) (large : 2^22 ≤ q) {k : ℕ} (before : k < q)
    (exception : ¬(k.Prime ∧ potentialException k q)) : a k < a q := by
  have count := CubeAsymptotic.prime_count_uniform 21 (3*q)
  have bound := Record329733CubePrime.prime_count q hq (by omega)
  let b := 100*q/151
  by_cases early : k ≤ b
  · have upper := CubeAsymptotic.prefix_bound (n := b) (k := k) (by dsimp [b];omega) early
    have smaller : 2*b < 2*q-1-2*Nat.primeCounting (3*q) := by dsimp [b];omega
    exact lt_of_le_of_lt upper ((Nat.pow_lt_pow_right (by decide) smaller).trans_le bound)
  · by_cases prime : k.Prime
    · apply localStep k q (by dsimp [b] at early;omega) before prime hq
      · dsimp [b] at early
        omega
      · exact fun h => exception ⟨prime,h⟩
    · have upper := Record329733CubeRecord.composite_count_all k (by dsimp [b] at early; omega) prime
      have smaller : k+7 < 2*q-1-2*Nat.primeCounting (3*q) := by omega
      exact lt_of_le_of_lt upper ((Nat.pow_lt_pow_right (by decide) smaller).trans_le bound)

theorem large_nonexception_is_record (localStep : closeComparisons)
    {q : ℕ} (hq : q.Prime) (large : 2^22 ≤ q)
    (except : ¬((q-2).Prime ∧ potentialException (q-2) q)) :
    CubeAsymptotic.IsRecord q := by
  intro k before
  apply large_prime_beats_every_earlier_nonexception localStep hq large before
  intro ⟨prime,bad⟩
  have kq := bad.1
  have eq : k = q-2 := by omega
  exact except (eq ▸ And.intro prime bad)

/-- A finite exact block, the ordinary local comparison, and the exceptional sign
suffice for the exact converse, without assuming the sieve/density corollary. -/
theorem exact_converse
    (finiteBlock : ∀ q : ℕ, q < 2^22 → (q=0 ∨ q.Prime ∧ q≠2) →
      ∀ k < q, a k < a q)
    (localStep : closeComparisons)
    (exceptionalSigns : ∀ p q : ℕ, 2^22 ≤ q → p.Prime → q.Prime →
      potentialException p q → a p < a q) :
    OMA.R_oeis_a329733_R1.H2 := by
  intro q primeOrZero
  by_cases small : q < 2^22
  · exact finiteBlock q small primeOrZero
  obtain eq | ⟨prime,_⟩ := primeOrZero
  · omega
  intro k earlier
  by_cases pair : k.Prime ∧ potentialException k q
  · exact exceptionalSigns k q (by omega) pair.1 prime pair.2
  · exact large_prime_beats_every_earlier_nonexception localStep prime (by omega) earlier pair

end OMA.CubeConverse
