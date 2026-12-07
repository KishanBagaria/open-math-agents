import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.ThreeSquareFinite

private theorem abs_square (x : ℤ) : (x.natAbs:ℤ)^2=x^2 := by
  rw [Int.natCast_natAbs]
  by_cases h : 0≤x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (by omega : x<0),neg_sq]

private theorem bounded_coordinates (x y z : ℤ) (eqn : x^2+y^2+z^2=507) : x.natAbs<23 := by
  by_contra! neg
  have ge : (23:ℤ)≤x.natAbs := by exact_mod_cast neg
  have sq := mul_self_le_mul_self (by decide : (0:ℤ)≤23) ge
  nlinarith only [sq,abs_square x,sq_nonneg y,sq_nonneg z,eqn]

/-- At p=13 the coefficient 21 already fails for arbitrary representations of 3p². -/
theorem sharp_thirteen (x y z : ℤ) (eqn : x^2+y^2+z^2=3*13^2) : 3*13^2 < 21*x^2 := by
  have hx := bounded_coordinates x y z eqn
  have hy := bounded_coordinates y z x (by linarith)
  have hz := bounded_coordinates z x y (by linarith)
  have finite : ∀ a b c : Fin 23, a.val^2+b.val^2+c.val^2=507 → 5≤a.val := by decide
  have cast : x.natAbs^2+y.natAbs^2+z.natAbs^2=507 := by
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2=507 by
      rw [abs_square,abs_square,abs_square]; linarith)
  have bound : (5:ℤ)≤x.natAbs := by exact_mod_cast finite ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ cast
  have sq := mul_self_le_mul_self (by decide : (0:ℤ)≤5) bound
  nlinarith only [sq,abs_square x]

end OMA.ThreeSquareFinite
