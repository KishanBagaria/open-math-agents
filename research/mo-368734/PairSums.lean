import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.QuinticCycles

def pairSumPoly {K : Type*} [CommRing K] (s : K) : K :=
  s^10+8*s^6-33*s^5-9*s^2+18*s-9

def numerator {K : Type*} [CommRing K] (s : K) : K := 2*s^5+3*s-3

theorem cycle_pair {K : Type*} [Field K] (h2 : (2:K) ≠ 0)
    {x y : K} (distinct : x ≠ y) (forward : x^5+3=y) (back : y^5+3=x) :
    pairSumPoly (x+y) = 0 ∧ 5*(x+y)^3*(x*y)=numerator (x+y) := by
  let s := x+y
  let t := x*y
  have diff : (x-y)*(s^4-3*s^2*t+t^2+1)=0 := by
    dsimp [s,t]
    linear_combination forward - back
  have rel := (mul_eq_zero.mp diff).resolve_left (sub_ne_zero.mpr distinct)
  have sum : s^5-5*s^3*t+5*s*t^2+6-s=0 := by
    dsimp [s,t]
    linear_combination forward + back
  have doubled : 2*(5*s^3*t-numerator s)=0 := by
    unfold numerator
    linear_combination sum - 5*s*rel
  have hprod := sub_eq_zero.mp ((mul_eq_zero.mp doubled).resolve_left h2)
  refine ⟨?_,hprod⟩
  change pairSumPoly s = 0
  calc
    pairSumPoly s = -(5*s^3)^2*(s^4+1)+3*s^2*(5*s^3)*numerator s-(numerator s)^2 := by
      unfold pairSumPoly numerator
      ring
    _ = -(5*s^3)^2*(s^4-3*s^2*t+t^2+1) := by rw [← hprod]; ring
    _ = 0 := by rw [rel,mul_zero]

theorem pair_unique {K : Type*} [Field K] (h2 : (2:K) ≠ 0)
    (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) {x y u v : K}
    (xy : x≠y) (huv : u≠v) (hx : x^5+3=y) (hy : y^5+3=x)
    (hu : u^5+3=v) (hv : v^5+3=u) (eqsum : x+y=u+v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  obtain ⟨_,hp⟩ := cycle_pair h2 xy hx hy
  obtain ⟨_,hq⟩ := cycle_pair h2 huv hu hv
  have nez : x+y≠0 := by
    intro hz
    rw [hz] at hp
    simp [numerator] at hp
    exact h3 (by linear_combination hp)
  rw [← eqsum] at hq
  have same : x*y=u*v := mul_left_cancel₀ (mul_ne_zero h5 (pow_ne_zero _ nez)) (hp.trans hq.symm)
  have divided : (x-u)*(x-v)=0 := by linear_combination x*eqsum - same
  rcases mul_eq_zero.mp divided with e|e
  · have he := sub_eq_zero.mp e
    exact Or.inl ⟨he,by linear_combination eqsum - he⟩
  · have he := sub_eq_zero.mp e
    exact Or.inr ⟨he,by linear_combination eqsum - he⟩

end OMA.QuinticCycles
