import LegendreSharp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.ThreeSquareLegendre
open Finset

/-- The scalar consequence of the 52 normalized, nonconstant moment estimates. -/
theorem positive_moment (p : ℕ) (large : 3489≤p) (v : ℕ → ℝ) (constant : v 0=p+1)
    (moment : ∀ j<52, |v (j+1)|≤2*Real.sqrt p) :
    0 < ∑ j ∈ range 53, (weight j:ℝ)*v j := by
  let A : ℝ := weight 0
  let T : ℝ := ∑ j ∈ range 52, |(weight (j+1):ℝ)|
  have a : 0<A := by dsimp [A]; exact_mod_cast coefficient_bound_3489.1
  have t : 0≤T := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have pt : 4*T^2<3489*A^2 := by
    dsimp [T,A]
    have castsum : (((∑ j ∈ range 52, |weight (j+1)|):ℚ):ℝ) =
        ∑ j ∈ range 52, |(weight (j+1):ℝ)| := by
      simp_rw [←Rat.cast_abs]
      exact map_sum (Rat.castHom ℝ) (fun j => |weight (j+1)|) (range 52)
    rw [←castsum]
    exact_mod_cast coefficient_bound_3489.2
  have pge : (3489:ℝ)≤p := by exact_mod_cast large
  have ppos : (0:ℝ)<p := by linarith
  have sq := Real.sq_sqrt (show 0≤(p:ℝ) by linarith)
  have rt := Real.sqrt_nonneg (p:ℝ)
  have pa : 4*T^2<(p:ℝ)*A^2 := pt.trans_le (mul_le_mul_of_nonneg_right pge (sq_nonneg A))
  have err : 2*Real.sqrt p*T<(p:ℝ)*A := by
    have inequality := mul_lt_mul_of_pos_left pa ppos
    have hpA := mul_pos ppos a
    have cn : 0≤2*Real.sqrt p*T := by positivity
    by_contra! h
    have q := mul_self_le_mul_self hpA.le h
    nlinarith only [inequality,q,show (Real.sqrt p)^2*T^2=(p:ℝ)*T^2 by rw [sq]]
  have one (j : ℕ) (hj : j∈range 52) :
      -(2*Real.sqrt p*|(weight (j+1):ℝ)|)≤(weight (j+1):ℝ)*v (j+1) := by
    have h := mul_le_mul_of_nonneg_right (moment j (mem_range.mp hj)) (abs_nonneg (weight (j+1):ℝ))
    rw [mul_comm |v _| _,←abs_mul] at h
    linarith only [h,neg_le_abs ((weight (j+1):ℝ)*v (j+1))]
  have sum := sum_le_sum one
  rw [Finset.sum_neg_distrib,←Finset.mul_sum] at sum
  change -(2*Real.sqrt p*T)≤_ at sum
  rw [sum_range_succ',constant]
  change 0 < _ + A*((p:ℝ)+1)
  linarith only [sum,err,a]

/-- A family of p+1 points in the unit interval satisfying the Legendre moment
bounds contains a point with 507 t² < 25. -/
theorem short_of_legendre_moments (p : ℕ) (large : 3489≤p)
    (t : Fin (p+1) → ℝ) (unit : ∀ i, |t i|≤1)
    (L : Fin (p+1) → ℕ → ℝ) (h0 : ∀ i, L i 0=1) (h1 : ∀ i, L i 1=t i)
    (rec : ∀ i (j : ℕ), j<51 → ((j:ℝ)+2)*L i (j+2)=
      (2*(j:ℝ)+3)*t i*L i (j+1)-((j:ℝ)+1)*L i j)
    (estimate : ∀ j<52, |∑ i, L i (j+1)|≤2*Real.sqrt p) :
    ∃ i, 507*(t i)^2<25 := by
  have pos := positive_moment p large (fun j => ∑ i, L i j) (by simp [h0]) estimate
  have eq : (∑ i,(25/507-(t i)^2)*(1-(t i)^2)^25) =
      ∑ j ∈ range 53, (weight j:ℝ)*(∑ i, L i j) := by
    simp_rw [legendre_expansion (t _) (L _) (h0 _) (h1 _) (rec _)]
    rw [sum_comm]
    simp_rw [Finset.mul_sum]
  rw [←eq] at pos
  by_contra! bad
  have point (i) : (25/507-(t i)^2)*(1-(t i)^2)^25≤0 := by
    have ht : 0≤1-(t i)^2 := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (unit i))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [bad i]) (pow_nonneg ht _)
  exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => point i))) pos
end OMA.ThreeSquareLegendre
