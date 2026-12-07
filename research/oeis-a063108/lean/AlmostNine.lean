import Families

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108

/-- A decimal word with maximal product is all nines. The second largest
product changes exactly one digit to eight. All other products have the stated gap. -/
theorem near_nines (h u : ℕ) (hu : u < 10^h) :
    (u+1 = 10^h ∧ prodNonzeroDigits u = 9^h) ∨
    (∃ j < h, u+1+10^j = 10^h ∧ 9*prodNonzeroDigits u = 8*9^h) ∨
    81*prodNonzeroDigits u ≤ 64*9^h := by
  induction h generalizing u with
  | zero =>
    have he : u=0 := by simpa using hu
    subst u
    decide
  | succ h ih =>
    let a := u/10
    let d := u%10
    have he : 10*a+d=u := by dsimp [a,d]; omega
    have hd : d<10 := Nat.mod_lt _ (by decide)
    have ha : a<10^h := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2 (by simpa [pow_succ] using hu)
    have hp := append_digit (p:=a) hd
    rw [he] at hp
    rw [pow_succ 10, pow_succ 9]
    rcases ih a ha with ⟨hA,hP⟩ | ⟨j,hj,hA,hP⟩ | hP
    · by_cases h9 : d=9
      · exact Or.inl ⟨by omega,by simpa [hP,h9] using hp⟩
      by_cases h8 : d=8
      · exact Or.inr (Or.inl ⟨0,by omega,by simp; omega,by rw [hp,h8,hP, show max 1 (8:ℕ) = 8 by decide]; omega⟩)
      have h7 : max 1 d ≤ 7 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h7
      exact Or.inr (Or.inr (by omega))
    · by_cases h9 : d=9
      · refine Or.inr (Or.inl ⟨j+1,by omega,?_,?_⟩)
        · rw [pow_succ]; omega
        · rw [hp,h9, show max 1 (9:ℕ) = 9 by decide]; omega
      have h8 : max 1 d ≤ 8 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h8
      exact Or.inr (Or.inr (by omega))
    · have h9 : max 1 d ≤ 9 := by omega
      have hh := Nat.mul_le_mul_left (prodNonzeroDigits a) h9
      exact Or.inr (Or.inr (by omega))

theorem single_offset_form {u : ℕ} (hu : u < 10^19) (hc : (10^20-1)/9 ≤ step u) :
    step u - (10^20-1)/9 = 239740606561880977 ∨
    ∃ j : Fin 17, step u - (10^20-1)/9 + 10^(j:ℕ) = 89645971264881856 := by
  simp only [step] at hc ⊢
  rcases near_nines 19 u hu with ⟨hA,hP⟩ | ⟨j,hj,hA,hP⟩ | hP
  · exact Or.inl (by omega)
  · have hj' : j < 17 := by
      by_contra! hj'
      have he : j = 17 ∨ j = 18 := by omega
      rcases he with rfl | rfl <;> omega
    exact Or.inr ⟨⟨j,hj'⟩,by simp; omega⟩
  · omega

end OMA.DigitBarrier
