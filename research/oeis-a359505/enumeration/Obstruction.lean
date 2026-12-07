import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

namespace OMA.SquarefreeInverse

/-- If 4a divides p+1, the only inverse of a below p must be a multiple of four. -/
theorem four_dvd_inverse {p a b : ℕ} (hp : 1 < p) (ha : 1 < a) (hb : b < p)
    (inv : a*b ≡ 1 [MOD p]) (d : 4*a ∣ p+1) : 4 ∣ b := by
  obtain ⟨k, hk⟩ := d
  have id : a*(4*k) = p+1 := by rw [hk]; ring
  have bg : 4*k < p := by
    by_contra! bad
    have big := Nat.mul_le_mul (show 2 ≤ a by omega) bad
    omega
  have candidate : a*(4*k) ≡ 1 [MOD p] := by
    rw [id, Nat.ModEq]
    simp
  have same : b ≡ 4*k [MOD p] := by
    calc
      b ≡ (a*(4*k))*b [MOD p] := by simpa using candidate.symm.mul_right b
      _ = (a*b)*(4*k) := by ring
      _ ≡ 4*k [MOD p] := by simpa using inv.mul_right (4*k)
  exact ⟨k,same.eq_of_lt_of_lt hb bg⟩

/-- A simultaneous obstruction on any chosen common multiple of 1,...,B. -/
theorem common_multiple_obstruction {B p M : ℕ} (hp : 1 < p)
    (multiple : ∀ a, 2 ≤ a → a ≤ B → a ∣ M) (h : 4*M ∣ p+1) :
    ∀ a b : ℕ, 2 ≤ a → a ≤ B → b < p → a*b ≡ 1 [MOD p] → ¬Squarefree b := by
  intro a b ha hB hb inv sq
  apply Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two
  exact four_dvd_inverse hp ha hb inv ((Nat.mul_dvd_mul_left 4 (multiple a ha hB)).trans h)

/-- Factorial-based specialization; no primality assumption on the modulus is necessary. -/
theorem factorial_obstruction {B p : ℕ} (hp : 1 < p) (h : 4*B.factorial ∣ p+1) :
    ∀ a b : ℕ, 2 ≤ a → a ≤ B → b < p → a*b ≡ 1 [MOD p] → ¬Squarefree b :=
  common_multiple_obstruction hp (fun _ ha hB => Nat.dvd_factorial (by omega) hB) h

end OMA.SquarefreeInverse
