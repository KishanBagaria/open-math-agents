import OMAStatements.S_oeis_a375204
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Square scaling of the least coordinate in a three-square representation.

The representability descent is the classical Aubry–Davenport–Cassels argument
specialized to the sum of three squares. See Pete L. Clark, *Euclidean quadratic
forms and ADC forms: I*, Theorem 1 (arXiv:1208.0974). The proof below works
directly with integer numerators and positive natural denominators. -/

namespace OMA.ThreeSquareAubry
open OMA.S_oeis_a375204

/-- Round x/d to an integer and retain the centered remainder. -/
private theorem nearest (x d : ℤ) (pos : 0<d) :
    ∃ a r : ℤ, x=d*a+r ∧ -d≤2*r ∧ 2*r≤d := by
  have rem := Int.emod_nonneg x pos.ne'
  have bound := Int.emod_lt_of_pos x pos
  have eq := Int.emod_add_mul_ediv x d
  by_cases h : 2*(x%d)≤d
  · exact ⟨x/d,x%d,by omega,by omega,h⟩
  · refine ⟨x/d+1,x%d-d,?_,by omega,by omega⟩
    rw [mul_add,mul_one];omega

/-- A rational three-square representation of an integer descends to an integral one. -/
theorem descend (n : ℤ) (d : ℕ) (pos : 0<d) (x y z : ℤ)
    (h : (d:ℤ)^2*n=x^2+y^2+z^2) : ∃ a b c : ℤ, n=a^2+b^2+c^2 := by
  induction d using Nat.strong_induction_on generalizing x y z with
  | h d ih =>
    have dp : 0<(d:ℤ) := by exact_mod_cast pos
    obtain ⟨u,r,xr,rl,rh⟩ := nearest x d dp
    obtain ⟨v,s,ys,sl,sh⟩ := nearest y d dp
    obtain ⟨w,t,zt,tl,th⟩ := nearest z d dp
    let U := u^2+v^2+w^2
    let C := u*r+v*s+w*t
    let R := r^2+s^2+t^2
    let e := (d:ℤ)*(n-U)-2*C
    have norm : (d:ℤ)*e=R := by
      rw [xr,ys,zt] at h
      dsimp [e,U,C,R]
      linarith only [h]
    have re : 0≤R := by dsimp [R];positivity
    by_cases rz : R=0
    · have r0 : r=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      have s0 : s=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      have t0 : t=0 := by dsimp [R] at rz;nlinarith only [rz,sq_nonneg s,sq_nonneg t,sq_nonneg r]
      rw [xr,ys,zt,r0,s0,t0] at h
      refine ⟨u,v,w,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 dp.ne')
      linear_combination h
    have ep : 0<e := by
      by_contra! zero
      have := mul_nonpos_of_nonneg_of_nonpos dp.le zero
      omega
    have lim (b : ℤ) (lo : -(d:ℤ)≤2*b) (hi : 2*b≤d) : 4*b^2≤(d:ℤ)^2 := by
      nlinarith only [mul_nonneg (show 0≤(d:ℤ)-2*b by omega) (show 0≤(d:ℤ)+2*b by omega)]
    have lim3 : 4*R≤3*(d:ℤ)^2 := by
      dsimp [R]
      linarith only [lim _ rl rh,lim _ sl sh,lim _ tl th]
    have ed : e<d := by
      by_contra! ge
      have lo := mul_le_mul_of_nonneg_left ge dp.le
      nlinarith only [lo,lim3,norm,sq_pos_of_pos dp]
    have ez : (e.toNat:ℤ)=e := Int.toNat_of_nonneg ep.le
    have epN : 0<e.toNat := by omega
    have edN : e.toNat<d := by omega
    apply ih e.toNat edN epN (e*u+(U-n)*r) (e*v+(U-n)*s) (e*w+(U-n)*t)
    rw [ez]
    have expand :
        (e*u+(U-n)*r)^2+(e*v+(U-n)*s)^2+(e*w+(U-n)*t)^2 =
        e^2*U+2*e*(U-n)*C+(U-n)^2*R := by dsimp [U,C,R];ring
    rw [expand,←norm]
    dsimp only [e]
    ring

/-- Multiplying by a positive square gives the scaled-coordinate upper bound.
This uses the OEIS convention of taking the natural part of the integer height. -/
theorem square_coordinate (n t : ℕ) (pos : 0<t) :
    (a (t^2*n)).toNat ≤ t*(a n).toNat := by
  classical
  by_cases ex : ∃ x : ℕ, ∃ y z : ℤ, ((t^2*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2
  · obtain ⟨i,j,k,ijk⟩ := ex
    obtain ⟨x,y,z,xyz⟩ := descend n t pos i j k (by exact_mod_cast ijk)
    have repr : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨x.natAbs,y,z,by simpa [Int.natCast_natAbs] using xyz⟩
    have amin : a n= Nat.find repr := by simp only [a,dif_pos repr]
    obtain ⟨v,w,e⟩ := Nat.find_spec repr
    have scaled : ((t^2*n:ℕ):ℤ)=((t*Nat.find repr:ℕ):ℤ)^2+(t*v)^2+(t*w)^2 := by
      push_cast
      linear_combination (t:ℤ)^2*e
    have ex' : ∃ x : ℕ, ∃ y z : ℤ, ((t^2*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨_,_,_,scaled⟩
    have cap : Nat.find ex' ≤ t*Nat.find repr := Nat.find_min' ex' ⟨_,_,scaled⟩
    rw [amin,show a (t^2*n) = _ from dif_pos ex']
    simpa only [Int.toNat_natCast] using cap
  · rw [a,dif_neg ex];simp

/-- Every proven short-coordinate inequality propagates to the entire square class. -/
theorem square_propagation (n t : ℕ) (pos : 0<t) (C : ℕ) (h : C*(a n).toNat^2≤n) :
    C*(a (t^2*n)).toNat^2≤t^2*n := by
  have le := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (square_coordinate n t pos) 2)
  have big := Nat.mul_le_mul_left (t^2) h
  rw [mul_pow] at le
  linarith only [le,big]

#print axioms descend
#print axioms square_coordinate
#print axioms square_propagation
end OMA.ThreeSquareAubry
