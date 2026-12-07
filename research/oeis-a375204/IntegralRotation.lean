import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.HurwitzRotation

/-- Four doubled Hurwitz coordinates have common parity. Every norm-p rotation of an integer
triple, after multiplication by p, gives an integer triple of p² times the squared norm. -/
theorem integral_image (a b c d t A B C D p x y z : ℤ)
    (ha : a=t+2*A) (hb : b=t+2*B) (hc : c=t+2*C) (hd : d=t+2*D)
    (hn : a^2+b^2+c^2+d^2 = 4*p) :
    ∃ X Y Z : ℤ,
      4*X = (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z ∧
      4*Y = 2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z ∧
      4*Z = 2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z ∧
      X^2+Y^2+Z^2 = p^2*(x^2+y^2+z^2) := by
  have hx : 4 ∣ (a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z := by
    rw [ha,hb,hc,hd]; ring_nf; omega
  have hy : 4 ∣ 2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z := by
    rw [ha,hb,hc,hd]; ring_nf; omega
  have hz : 4 ∣ 2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z := by
    rw [ha,hb,hc,hd]; ring_nf; omega
  obtain ⟨X,hX⟩ := hx
  obtain ⟨Y,hY⟩ := hy
  obtain ⟨Z,hZ⟩ := hz
  refine ⟨X,Y,Z,hX.symm,hY.symm,hZ.symm,?_⟩
  have he : (4*X)^2+(4*Y)^2+(4*Z)^2=(4*p)^2*(x^2+y^2+z^2) := by
    rw [←hX,←hY,←hZ,←hn]; ring
  linarith only [he]

end OMA.HurwitzRotation
