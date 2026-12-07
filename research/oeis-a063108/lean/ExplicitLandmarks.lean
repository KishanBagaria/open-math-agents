import Families

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108 OMA.R_oeis_a063108_R1

/-- The decimal prefix with j ones, followed by twenty zeroes. -/
def shift : ℕ → ℕ
  | 0 => 0
  | j+1 => 10^(20+j) + shift j

set_option maxRecDepth 4096 in
/-- At arbitrarily large explicit common points, the distance from the common
point back to the last guaranteed starting value is constant. -/
theorem explicit_landmarks
    (common : ∀ s : ℕ, s < 21111111111111111111 →
      ∃ i : ℕ, step^[i] s = 40002000529377945765) (j : ℕ) :
    9^(20+j) ≤ shift j + 21111111111111111110 ∧
    shift j + 40002000529377945765 < 10^(20+j) ∧
    ∀ s ≤ shift j + 21111111111111111110,
      ∃ i : ℕ, step^[i] s = shift j + 40002000529377945765 := by
  induction j with
  | zero =>
    refine ⟨by decide, by decide, fun s hs => common s ?_⟩
    change s ≤ 21111111111111111110 at hs
    omega
  | succ j ih =>
    obtain ⟨size, bound, reach⟩ := ih
    have ratio := base_ratio j
    change 9^((20+j)+1) ≤ (10^(20+j)+shift j)+21111111111111111110 ∧
      (10^(20+j)+shift j)+40002000529377945765 < 10^((20+j)+1) ∧
      ∀ s ≤ (10^(20+j)+shift j)+21111111111111111110,
        ∃ i : ℕ, step^[i] s = (10^(20+j)+shift j)+40002000529377945765
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
    · intro s hs
      obtain ⟨i,r,hr,hi⟩ := first_entry (k:=20+j) size
        (show s ≤ 10^(20+j)+(shift j + 21111111111111111110) by simpa only [Nat.add_assoc] using hs)
      obtain ⟨l,hl⟩ := reach r hr
      refine ⟨l+i, ?_⟩
      rw [Function.iterate_add_apply, hi, iterate_shift (show step^[l] r < 10^(20+j) by rw [hl]; exact bound), hl]
      omega

end OMA.DigitBarrier
