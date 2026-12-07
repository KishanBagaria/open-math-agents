import AlmostNine
namespace OMA.DigitBarrier
open OMA.S_oeis_a063108

set_option maxRecDepth 16000 in
theorem exact_eighteen (r : ℕ) :
  (∃ u : ℕ, u < 10^19 ∧ (10^20-1)/9 ≤ step u ∧ r = step u-(10^20-1)/9) ↔
    r=239740606561880977 ∨ ∃ j : Fin 17, r+10^(j:ℕ) = 89645971264881856 := by
  constructor
  · rintro ⟨u,hu,hc,hr⟩
    rw [hr]
    exact single_offset_form hu hc
  · rintro (rfl | ⟨⟨j,hj⟩,he⟩)
    · exact ⟨9999999999999999999,by decide,by decide,by decide⟩
    · change r+10^j = 89645971264881856 at he
      refine ⟨9999999999999999999-10^j,lt_of_le_of_lt (Nat.sub_le _ _) (by decide),?_,?_⟩
      · interval_cases j <;> decide +kernel
      · have hr : r=89645971264881856-10^j := by omega
        rw [hr]
        interval_cases j <;> decide +kernel

theorem double_offset_max_attained :
    (10^18-1)+2*prodNonzeroDigits (10^18-1) - (10^19-1)/9 = 189078159482887130 := by decide +kernel

end OMA.DigitBarrier
