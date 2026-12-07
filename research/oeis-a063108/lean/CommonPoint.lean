import Families

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108

/-- The two finite families suffice for the original infinite conjecture.
The finite trajectories in the premises were checked by both C++ replays. -/
theorem all_starts_of_bounded_families
    (single : ∀ u : ℕ, u < 10^19 → (10^20-1)/9 ≤ step u →
      ∃ n : ℕ, step^[n] (21111111111111111111 + (step u - (10^20-1)/9)) =
        40002000529377945765)
    (double : ∀ t u : ℕ, t ≤ 18 → u < 10^t → (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u →
      ∃ n : ℕ, step^[n] (21111111111111111111 +
        (u+2*prodNonzeroDigits u-(10^(t+1)-1)/9)) = 40002000529377945765) :
    ∀ s : ℕ, 0 < s → ∃ i n : ℕ, 1 ≤ n ∧ step^[i] s = a n := by
  obtain ⟨lower, upper⟩ := bounded_sync_from_families 40002000529377945765 (by decide) single double
  exact OMA.R_oeis_a063108_R1.main lower upper

end OMA.DigitBarrier
