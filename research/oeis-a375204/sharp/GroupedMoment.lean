import Moment

namespace OMA.ThreeSquareLegendre
open Finset

/-- The 26 aggregate three-axis estimates suffice. Cancellation between axes
is allowed. A single positive value among all 3(p+1) values gives the conclusion. -/
theorem short_of_even_three_axis_moments (p : ℕ) (large : 3489≤p)
    (t : Fin (p+1) → Fin 3 → ℝ) (unit : ∀ γ i, |t γ i|≤1)
    (L : Fin (p+1) → Fin 3 → ℕ → ℝ)
    (h0 : ∀ γ i, L γ i 0=1) (h1 : ∀ γ i, L γ i 1=t γ i)
    (rec : ∀ γ i (j : ℕ), j<51 → ((j:ℝ)+2)*L γ i (j+2)=
      (2*(j:ℝ)+3)*t γ i*L γ i (j+1)-((j:ℝ)+1)*L γ i j)
    (aggregate : ∀ j<52, (j+1)%2=0 → |∑ γ, ∑ i, L γ i (j+1)|≤6*Real.sqrt p) :
    ∃ γ i, 507*(t γ i)^2<25 := by
  let v (j : ℕ) : ℝ := if j%2=0 then (∑ γ, ∑ i, L γ i j)/3 else 0
  have mass : v 0=(p:ℝ)+1 := by simp [v,h0]
  have bounds (j : ℕ) (hj : j<52) : |v (j+1)|≤2*Real.sqrt p := by
    by_cases h : (j+1)%2=0
    · simp only [v,if_pos h,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
      linarith only [aggregate j hj h]
    · simp only [v,if_neg h,abs_zero]; positivity
  have pos := positive_moment p large v mass bounds
  let val (γ : Fin (p+1)) (i : Fin 3) := (25/507-(t γ i)^2)*(1-(t γ i)^2)^25
  have expand (γ : Fin (p+1)) :
      (∑ i, val γ i)= ∑ j ∈ range 53, (weight j:ℝ)*(∑ i, L γ i j) := by
    simp_rw [val,legendre_expansion (t γ _) (L γ _) (h0 γ _) (h1 γ _) (rec γ _)]
    rw [sum_comm]
    simp_rw [Finset.mul_sum]
  have identity : ((∑ γ, ∑ i, val γ i)/3)=∑ j ∈ range 53, (weight j:ℝ)*v j := by
    simp_rw [expand]
    rw [sum_comm]
    simp_rw [←Finset.mul_sum]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    by_cases h : j%2=0
    · dsimp [v];rw [if_pos h];ring
    · have odd : ∀ k : Fin 53, k.val%2≠0 → weight k.val=0 := by decide +kernel
      have zero := odd ⟨j,mem_range.mp hj⟩ h
      change weight j=0 at zero
      simp [v,h,zero]
  rw [←identity] at pos
  by_contra! bad
  have nonpos (γ i) : val γ i≤0 := by
    have ht : 0≤1-(t γ i)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (unit γ i))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [bad γ i]) (pow_nonneg ht _)
  have all : (∑ γ,∑ i,val γ i)≤0 :=
    sum_nonpos (fun γ _ => sum_nonpos (fun i _ => nonpos γ i))
  linarith only [pos,all]

end OMA.ThreeSquareLegendre
