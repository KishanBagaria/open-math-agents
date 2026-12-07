import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.HurwitzRotation

/-- Bounds of the harmonic quartic on the bad cone, written in squared unit coordinates. -/
theorem quartic_gap {a b c : ℝ} (h : a+b+c=1)
    (ha : 1/6≤a) (hb : 1/6≤b) (hc : 1/6≤c) :
    -(4/15) ≤ a^2+b^2+c^2-3/5 ∧ a^2+b^2+c^2-3/5 ≤ -(1/10) := by
  constructor
  · nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (a-c),
      congrArg (fun x : ℝ => x^2) h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
      congrArg (fun x : ℝ => x^2) h]

/-- A hypothetical orbit of bad directions contradicts the Ramanujan bound for p≥29. -/
theorem neighbor_gap {p : ℕ} (hp : 29 ≤ p) (f : Fin (p+1) → ℝ)
    (allbad : ∀ i, f i ≤ -(1/10))
    {v lam : ℝ} (hv : |v| ≤ 4/15) (hlam : |lam| ≤ 2*Real.sqrt p)
    (he : ∑ i, f i = lam*v) : False := by
  have ps : (29:ℝ) ≤ p := by exact_mod_cast hp
  have hr := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
  have hs : 16/3 ≤ Real.sqrt p := by
    by_contra! neg
    nlinarith [mul_pos (sub_pos.mpr neg) (show 0 < 16/3+Real.sqrt p by positivity)]
  have hx := mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg (p:ℝ))
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin (p+1) => (-(1/10):ℝ))
    (fun i _ => allbad i)
  simp [he] at hsum
  have hmul := mul_le_mul hlam hv (abs_nonneg v) (show 0 ≤ 2*Real.sqrt (p:ℝ) by positivity)
  rw [←abs_mul] at hmul
  linarith [neg_le_abs (lam*v)]

end OMA.HurwitzRotation
