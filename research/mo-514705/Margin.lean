import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace OMA.PhanMargin
/-- A first-moment lower bound or concentration on one window gives a uniform margin. -/
theorem mixture_margin (B G M H : ℝ) (b0 : 0≤B) (g0 : 0≤G)
    (mean : 22*G-2*B≤31*H) (atom : 5*M-26*(B+G-M)≤H)
    (exchange : B*(B-M)≤G^2) : 2*(B+G)≤93*H := by
  by_cases small : B≤8*G
  · linarith only [mean,small]
  · have bp : 0<B := by linarith
    have quad := mul_nonneg (show 0≤B-8*G by linarith) (add_nonneg b0 g0)
    have m : 7*(B+G)≤8*M := by
      by_contra! bad
      have fail := mul_lt_mul_of_pos_left bad bp
      nlinarith only [fail,quad,exchange]
    linarith only [m,atom,b0,g0]
#print axioms mixture_margin
end OMA.PhanMargin
