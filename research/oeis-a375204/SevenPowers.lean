import SevenSwap

namespace OMA.SevenSwap
open Matrix
open scoped Matrix

/-- Arbitrary powers of seven admit a uniform integral frame for the eligible input lattice. -/
theorem denominator_seven_pow (t : ℕ) (W : Mat) (p : ℤ)
    (col : Wᵀ*W=((7:ℤ)^t*p)^2 • 1) (row : W*Wᵀ=((7:ℤ)^t*p)^2 • 1) :
    ∃ R : Mat, Rᵀ*R=p^2 • 1 ∧ R*Rᵀ=p^2 • 1 ∧
      ∀ e : Vec, (∀ i, (7:ℤ)^t ∣ (W *ᵥ e) i) →
      ∃ f : Vec, f ⬝ᵥ f=e ⬝ᵥ e ∧ (7:ℤ)^t • (R *ᵥ f)=W *ᵥ e := by
  induction t generalizing W with
  | zero =>
    refine ⟨W,by simpa using col,by simpa using row,?_⟩
    intro e _
    exact ⟨e,rfl,by simp⟩
  | succ k ih =>
    have scalar : ((7:ℤ)^(k+1)*p)^2=49*((7:ℤ)^k*p)^2 := by rw [pow_succ]; ring
    rw [scalar] at col row
    obtain ⟨R,rc,rr,first⟩ := denominator_seven W ((7:ℤ)^k*p) col row
    obtain ⟨S,sc,sr,remaining⟩ := ih R rc rr
    refine ⟨S,sc,sr,?_⟩
    intro e hi
    have h7 (i) : (7:ℤ) ∣ (W *ᵥ e) i := dvd_trans (by exact dvd_pow_self _ (by omega)) (hi i)
    obtain ⟨f,fn,fe⟩ := first e h7
    have hk (i) : (7:ℤ)^k ∣ (R *ᵥ f) i := by
      obtain ⟨a,ha⟩ := hi i
      refine ⟨a,?_⟩
      have h := congrFun fe i
      change 7*(R *ᵥ f) i=(W *ᵥ e) i at h
      rw [← h,pow_succ] at ha
      apply Int.eq_of_mul_eq_mul_left (by decide : (7:ℤ) ≠ 0)
      linear_combination ha
    obtain ⟨g,gn,ge⟩ := remaining f hk
    refine ⟨g,gn.trans fn,?_⟩
    rw [pow_succ',←smul_smul,ge,fe]
end OMA.SevenSwap
