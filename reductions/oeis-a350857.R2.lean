import OMAStatements.S_oeis_a350857

namespace OMA.R_oeis_a350857_R2

/-- The primitive level, including both exceptional inputs. -/
def H1 : Prop := ∀ n : ℕ, (∀ p : ℕ, p.Prime → ¬ p^8 ∣ n) →
  ((∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ n = 2*w^4+x^4+y^2+z^2) ↔ (n ≠ 95 ∧ n ≠ 255))

/-- First odd-prime lifts of the two holes in the primitive level. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2 < p →
  (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ p^8*95 = 2*w^4+x^4+y^2+z^2) ∧
  (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ p^8*255 = 2*w^4+x^4+y^2+z^2)

private lemma scale {m : ℕ} (q : ℕ) (hm : (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ m = 2*w^4+x^4+y^2+z^2)) :
    (∃ w x y z : ℕ, (IsSquare w ∨ IsSquare x) ∧ q^8*m = 2*w^4+x^4+y^2+z^2) := by
  obtain ⟨w,x,y,z,hs,he⟩ := hm
  refine ⟨q^2*w,q^2*x,q^4*y,q^4*z,?_,?_⟩
  · rcases hs with ⟨s,hs⟩ | ⟨s,hs⟩
    · exact Or.inl ⟨q*s, by rw [hs]; ring⟩
    · exact Or.inr ⟨q*s, by rw [hs]; ring⟩
  · rw [he]
    ring

private lemma small_free {n : ℕ} (hpos : 0 < n) (hsmall : n < 256) :
    ∀ p : ℕ, p.Prime → ¬ p^8 ∣ n := by
  intro p hp hd
  have hlow : (2:ℕ)^8 ≤ p^8 := Nat.pow_le_pow_left hp.two_le _
  have hbound := Nat.le_of_dvd hpos hd
  norm_num at hlow
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350857.main := by
  intro hfree hlift n
  constructor
  · intro hn
    constructor
    · rintro rfl
      exact ((hfree 95 (small_free (by decide) (by decide))).mp hn).1 rfl
    · rintro rfl
      exact ((hfree 255 (small_free (by decide) (by decide))).mp hn).2 rfl
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro ⟨h95,h255⟩
      by_cases hn : n = 0
      · subst n
        exact ⟨0,0,0,0,Or.inl ⟨0,rfl⟩,rfl⟩
      by_cases hprim : ∀ p : ℕ, p.Prime → ¬ p^8 ∣ n
      · exact (hfree n hprim).mpr ⟨h95,h255⟩
      push Not at hprim
      obtain ⟨p,hp,m,rfl⟩ := hprim
      have hp8 : 1 < p^8 := by
        have := Nat.pow_le_pow_left hp.two_le 8
        norm_num at this
        omega
      have hm : 0 < m := by by_contra! hz; have : m = 0 := by omega; simp [this] at hn
      have hlt : m < p^8*m := by simpa using Nat.mul_lt_mul_of_pos_right hp8 hm
      by_cases he95 : m = 95
      · subst m
        by_cases two : p = 2
        · subst p
          exact ⟨1,1,46,149,Or.inl ⟨1,rfl⟩,by norm_num⟩
        · exact (hlift p hp (by have := hp.two_le; omega)).1
      by_cases he255 : m = 255
      · subst m
        by_cases two : p = 2
        · subst p
          exact ⟨1,1,69,246,Or.inl ⟨1,rfl⟩,by norm_num⟩
        · exact (hlift p hp (by have := hp.two_le; omega)).2
      exact scale p (ih m hlt ⟨he95,he255⟩)

end OMA.R_oeis_a350857_R2
