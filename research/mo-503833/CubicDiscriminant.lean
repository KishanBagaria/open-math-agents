import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.BooleCubic
def disc {R : Type*} [CommRing R] (a b c : R) : R :=
  a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c

/-- Discriminant expansion when the constant and quadratic coefficients are
divisible by three, and the linear coefficient by nine. -/
theorem divided_discriminant {R : Type*} [CommRing R] (v b u : R) :
    disc (3*v) (9*b) (3*u) =
      3^4*(-4*v^3*u+3*(3*v^2*b^2-12*b^3-u^2+6*v*b*u)) := by
  unfold disc
  ring

/-- The first nonzero discriminant digit in the Cayley parameter is a fourth power. -/
theorem leading_square {K : Type*} [Field K] [CharP K 3] (v u : K) (h : 2*v=u) :
    -4*v^3*u=u^4 := by
  rw [←h]
  have h3 : (3:K)=0 := CharP.cast_eq_zero K 3
  linear_combination (-8*v^4)*h3

#print axioms divided_discriminant
#print axioms leading_square
end OMA.BooleCubic
