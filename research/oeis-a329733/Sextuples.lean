import Mathlib.Data.Nat.Prime.Basic

namespace CubeRecordSextuple

/-- Balanced trial division, covering an interval of 2^depth consecutive divisors. -/
def clear (p : Nat) : Nat → Nat → Bool
  | 0,s => decide (p%s≠0)
  | d+1,s => clear p d s && clear p d (s+2^d)

theorem clear_sound (p d s : Nat) (ok : clear p d s = true) (m : Nat)
    (lo : s ≤ m) (hi : m < s+2^d) : ¬m ∣ p := by
  induction d generalizing s with
  | zero =>
    simp only [clear,decide_eq_true_eq] at ok
    have eq : m=s := by simp at hi;omega
    exact fun h => ok (Nat.mod_eq_zero_of_dvd (eq ▸ h))
  | succ d ih =>
    simp only [clear,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    by_cases left : m < s+2^d
    · exact ih s ok.1 lo left
    · exact ih (s+2^d) ok.2 (by omega) (by omega)

private theorem certify (p : Nat) (small : 2 ≤ p) (cut : p.sqrt < 8194)
    (ok : clear p 13 2 = true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨small,?_⟩
  intro m lo hi
  exact clear_sound p 13 2 ok m lo (by omega)

/-- An exceptional parameter beyond both thresholds in the structural theorem. -/
theorem beyond_prefix :
    (8819999 : ℕ).Prime ∧ (8820001 : ℕ).Prime ∧
    (13229999 : ℕ).Prime ∧ (13230001 : ℕ).Prime ∧
    (26459999 : ℕ).Prime ∧ (26460001 : ℕ).Prime := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply certify <;> decide +kernel

end CubeRecordSextuple
