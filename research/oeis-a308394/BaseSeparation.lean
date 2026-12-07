import PowerCollisionDensity

namespace OMA.PowerCollisions

/-- The exponent difference forces a multiplicative gap, uniformly across
    the bases whenever the normalized logarithmic upper bound is uniform. -/
theorem log_separation {a b x y : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hit : a^x+b=b^y+a) {K : ℝ} (hk : (x:ℝ) ≤ K * Real.log b) :
    (y:ℝ)-(x:ℝ) < K * Real.log ((a:ℝ)/b) := by
  have hbpos : (0:ℝ)<b := by exact_mod_cast (by omega : 0<b)
  have hab : (b:ℝ)<a := by exact_mod_cast hba
  have hapos := hbpos.trans hab
  have logb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1<b by omega))
  have lh := Real.log_lt_log hbpos hab
  have ce : (a:ℝ)^x+b=(b:ℝ)^y+a := by exact_mod_cast hit
  have hle := Real.log_lt_log (pow_pos hbpos y) (show (b:ℝ)^y<(a:ℝ)^x by linarith)
  rw [Real.log_pow, Real.log_pow] at hle
  rw [Real.log_div hapos.ne' hbpos.ne']
  apply (mul_lt_mul_iff_of_pos_right logb).mp
  nlinarith [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr lh.le)]

/-- Every common divisor raised to the smaller exponent divides the base gap. -/
theorem common_divisor_power {a b x y g : ℕ} (hit : a^x+b=b^y+a)
    (hxy : x ≤ y) (hga : g ∣ a) (hgb : g ∣ b) : g^x ∣ a-b := by
  have ha : g^x ∣ a^x := pow_dvd_pow_of_dvd hga _
  have hb : g^x ∣ b^y := (pow_dvd_pow_of_dvd hgb x).trans (pow_dvd_pow _ hxy)
  rw [show a-b=a^x-b^y by omega]
  exact Nat.dvd_sub ha hb

/-- A purely integral cubic obstruction on collisions with a common divisor
    g ≥ 2. In particular the larger base must exceed twice the smaller. -/
theorem noncoprime_separation {a b x y g : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hx : 2 ≤ x) (hit : a^x+b=b^y+a) (hg : 2 ≤ g) (hga : g ∣ a) (hgb : g ∣ b) :
    g^2*b^3 < a^2*(a-b) ∧ 2*b < a := by
  have hxy := ordered_exponents hba hb hx hit
  have hgpow := Nat.le_of_dvd (show 0<a-b by omega) (common_divisor_power hit hxy.le hga hgb)
  have hby : b^(x+1) < a^x := by
    have := Nat.pow_le_pow_right (by omega : 0<b) (show x+1 ≤ y by omega)
    omega
  have hgp : 0 < g^x := pow_pos (by omega) _
  have hraw : (g*b)^x*b < a^x*(a-b) := by
    calc
      (g*b)^x*b = g^x*b^(x+1) := by rw [mul_pow, pow_succ]; ring
      _ < g^x*a^x := Nat.mul_lt_mul_of_pos_left hby hgp
      _ ≤ a^x*(a-b) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hgpow
  have hdouble : 2*b < a := by
    by_contra! above
    have t₁ : a ≤ g*b := above.trans (Nat.mul_le_mul_right b hg)
    have t₂ : a-b ≤ b := by omega
    have := Nat.mul_le_mul (Nat.pow_le_pow_left t₁ x) t₂
    omega
  refine ⟨?_, hdouble⟩
  rcases le_total (g*b) a with h|h
  · have p := Nat.pow_le_pow_left h 2
    have t := Nat.mul_lt_mul_of_pos_left (show b<a-b by omega) (pow_pos (by omega : 0<a) 2)
    calc
      _ = (g*b)^2*b := by ring
      _ ≤ a^2*b := Nat.mul_le_mul_right b p
      _ < _ := t
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hx
    rw [hj, pow_add, pow_add] at hraw
    have t := Nat.pow_le_pow_left h j
    have comparison : (g^2*b^3)*a^j ≤ (g*b)^2*(g*b)^j*b := by
      calc
        _ ≤ (g^2*b^3)*(g*b)^j := Nat.mul_le_mul_left _ t
        _ = _ := by ring
    have bound : (g^2*b^3)*a^j < (a^2*(a-b))*a^j := by
      calc
        _ ≤ _ := comparison
        _ < _ := hraw
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right bound

/-- Along a fixed rational ray `(g*u,g*v)`, even its scale is restricted:
    `g^(x-1)` divides the difference of the primitive coordinates. -/
theorem ray_scales {u v g x y : ℕ} (hg : 0 < g) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hit : (g*u)^x+g*v=(g*v)^y+g*u) : g^(x-1) ∣ u-v ∧ g ∣ u-v := by
  have hd := common_divisor_power hit hxy (dvd_mul_right g u) (dvd_mul_right g v)
  have power : g^x=g*g^(x-1) := by rw [← pow_succ']; congr 1; omega
  rw [power, ← Nat.mul_sub] at hd
  have div := Nat.dvd_of_mul_dvd_mul_left hg hd
  refine ⟨div, dvd_trans ?_ div⟩
  simpa using (pow_dvd_pow g (show 1 ≤ x-1 by omega))

end OMA.PowerCollisions
#print axioms OMA.PowerCollisions.log_separation
#print axioms OMA.PowerCollisions.noncoprime_separation
