import OMAStatements.S_oeis_a375204
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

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

end OMA.ThreeSquareAubry

namespace OMA.ThreeSquareAubry
open OMA.S_oeis_a375204

-- Each small-prime numerator has three mutually orthogonal rows of squared
-- length p². Its first linear form lies strictly between -m and m on the
-- ordered window m ≤ p*x ≤ p*y ≤ p*z < 2*m.
private theorem small_turn (p : ℕ) (prime : p.Prime) (large : 2<p) (small : p≤61)
    (m x y z : ℤ) (lo : m≤p*x) (xy : x≤y) (yz : y≤z) (hi : p*z<2*m) :
    ∃ a b c : ℤ, (p:ℤ)^2*(x^2+y^2+z^2)=a^2+b^2+c^2 ∧ -m<a ∧ a<m := by
  have options : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 := by
    interval_cases p <;> norm_num at *
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  -- p = 3, numerator rows (-2, -1, 2), (-2, 2, -1), (-1, -2, -2).
  · refine ⟨(-2*x-y+2*z),(-2*x+2*y-z),(-x-2*y-2*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 5, numerator rows (-4, 0, 3), (-3, 0, -4), (0, -5, 0).
  · refine ⟨(-4*x+3*z),(-3*x-4*z),(-5*y),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 7, numerator rows (-6, 2, 3), (-2, 3, -6), (-3, -6, -2).
  · refine ⟨(-6*x+2*y+3*z),(-2*x+3*y-6*z),(-3*x-6*y-2*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 11, numerator rows (-2, 9, -6), (-9, 2, 6), (-6, -6, -7).
  · refine ⟨(-2*x+9*y-6*z),(-9*x+2*y+6*z),(-6*x-6*y-7*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 13, numerator rows (-12, 3, 4), (-4, -12, -3), (-3, 4, -12).
  · refine ⟨(-12*x+3*y+4*z),(-4*x-12*y-3*z),(-3*x+4*y-12*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 17, numerator rows (-12, 12, -1), (-9, -8, 12), (-8, -9, -12).
  · refine ⟨(-12*x+12*y-z),(-9*x-8*y+12*z),(-8*x-9*y-12*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 19, numerator rows (-10, 15, -6), (-6, -10, -15), (-15, -6, 10).
  · refine ⟨(-10*x+15*y-6*z),(-6*x-10*y-15*z),(-15*x-6*y+10*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 23, numerator rows (-13, 18, -6), (-18, -14, -3), (-6, 3, 22).
  · refine ⟨(-13*x+18*y-6*z),(-18*x-14*y-3*z),(-6*x+3*y+22*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 29, numerator rows (-11, 24, -12), (-24, -3, 16), (-12, -16, -21).
  · refine ⟨(-11*x+24*y-12*z),(-24*x-3*y+16*z),(-12*x-16*y-21*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 31, numerator rows (-21, 22, -6), (-14, -6, 27), (-18, -21, -14).
  · refine ⟨(-21*x+22*y-6*z),(-14*x-6*y+27*z),(-18*x-21*y-14*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 37, numerator rows (-28, 24, -3), (-3, -8, -36), (-24, -27, 8).
  · refine ⟨(-28*x+24*y-3*z),(-3*x-8*y-36*z),(-24*x-27*y+8*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 41, numerator rows (-24, 31, -12), (-33, -24, 4), (-4, 12, 39).
  · refine ⟨(-24*x+31*y-12*z),(-33*x-24*y+4*z),(-4*x+12*y+39*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 43, numerator rows (-30, 30, -7), (-25, -18, 30), (-18, -25, -30).
  · refine ⟨(-30*x+30*y-7*z),(-25*x-18*y+30*z),(-18*x-25*y-30*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 47, numerator rows (-21, 38, -18), (-42, -18, 11), (-2, -21, -42).
  · refine ⟨(-21*x+38*y-18*z),(-42*x-18*y+11*z),(-2*x-21*y-42*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 53, numerator rows (-12, 44, -27), (-37, 12, 36), (-36, -27, -28).
  · refine ⟨(-12*x+44*y-27*z),(-37*x+12*y+36*z),(-36*x-27*y-28*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 59, numerator rows (-39, 42, -14), (-42, -41, -6), (-14, 6, 57).
  · refine ⟨(-39*x+42*y-14*z),(-42*x-41*y-6*z),(-14*x+6*y+57*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega
  -- p = 61, numerator rows (-29, 48, -24), (-48, -11, 36), (-24, -36, -43).
  · refine ⟨(-29*x+48*y-24*z),(-48*x-11*y+36*z),(-24*x-36*y-43*z),by norm_num;ring,?_,?_⟩ <;> norm_num at lo hi ⊢ <;> omega

private theorem sorted_rep (n : ℤ) (rep : ∃ x y z : ℤ,n=x^2+y^2+z^2) :
    ∃ x y z : ℤ, 0≤x ∧ x≤y ∧ y≤z ∧ n=x^2+y^2+z^2 := by
  obtain ⟨i,j,k,e⟩ := rep
  have a := abs_nonneg i
  have b := abs_nonneg j
  have c := abs_nonneg k
  have eq : n=|i|^2+|j|^2+|k|^2 := by simpa using e
  by_cases ij : |i|≤|j|
  · by_cases jk : |j|≤|k|
    · exact ⟨_,_,_,a,ij,jk,eq⟩
    · by_cases ik : |i|≤|k|
      · exact ⟨_,_,_,a,ik,(le_of_not_ge jk),by linarith only [eq]⟩
      · exact ⟨_,_,_,c,(le_of_not_ge ik),ij,by linarith only [eq]⟩
  · by_cases ik : |i|≤|k|
    · exact ⟨_,_,_,b,(le_of_not_ge ij),ik,by linarith only [eq]⟩
    · by_cases jk : |j|≤|k|
      · exact ⟨_,_,_,b,jk,(le_of_not_ge ik),by linarith only [eq]⟩
      · exact ⟨_,_,_,c,(le_of_not_ge jk),(le_of_not_ge ij),by linarith only [eq]⟩

/-- Every multiple of the square of an odd prime through 61 has a short coordinate. -/
theorem small_prime_universal (n p : ℕ) (prime : p.Prime) (large : 2<p) (small : p≤61) :
    6*(a (p^2*n)).toNat^2≤p^2*n := by
  classical
  by_cases ex : ∃ x : ℕ, ∃ y z:ℤ, ((p^2*n:ℕ):ℤ)=(x:ℤ)^2+y^2+z^2
  · let m := Nat.find ex
    have val : (a (p^2*n)).toNat=m := by rw [a,dif_pos ex];rfl
    rw [val]
    by_contra! bad
    obtain ⟨j,k,eq⟩ := Nat.find_spec ex
    obtain ⟨x,y,z,xp,xy,yz,base⟩ := sorted_rep (n:ℤ)
      (descend (n:ℤ) p prime.pos (m:ℤ) j k (by exact_mod_cast eq))
    have least (u v w : ℤ) (eq : ((p^2*n:ℕ):ℤ)=u^2+v^2+w^2) : (m:ℤ)≤|u| := by
      have q : (m:ℕ)≤u.natAbs := Nat.find_min' ex ⟨v,w,by simpa [Int.natCast_natAbs] using eq⟩
      simpa [Int.natCast_natAbs] using (show (m:ℤ)≤(u.natAbs:ℤ) by exact_mod_cast q)
    have full : ((p^2*n:ℕ):ℤ)=(p*x)^2+(p*y)^2+(p*z)^2 := by
      push_cast;linear_combination (p:ℤ)^2 * base
    have nonneg := mul_nonneg (Int.natCast_nonneg p) xp
    have lo := least _ _ _ full
    rw [abs_of_nonneg nonneg] at lo
    have yl : (m:ℤ)≤p*y := lo.trans (mul_le_mul_of_nonneg_left xy (Int.natCast_nonneg p))
    have lim : ((p^2*n:ℕ):ℤ)<6*(m:ℤ)^2 := by exact_mod_cast bad
    have hi : (p:ℤ)*z<2*m := by
      by_contra! zz
      nlinarith only [full,lim,
        mul_nonneg (show 0≤(p:ℤ)*x-m by omega) (show 0≤(p:ℤ)*x+m by omega),
        mul_nonneg (show 0≤(p:ℤ)*y-m by omega) (show 0≤(p:ℤ)*y+m by omega),
        mul_nonneg (show 0≤(p:ℤ)*z-2*m by omega) (show 0≤(p:ℤ)*z+2*m by omega)]
    obtain ⟨u,v,w,e,un,up⟩ := small_turn p prime large small m x y z lo xy yz hi
    have e' : ((p^2*n:ℕ):ℤ)=u^2+v^2+w^2 := by push_cast;rw [base];exact e
    exact (abs_lt.mpr ⟨un,up⟩).not_ge (least _ _ _ e')
  · rw [a,dif_neg ex];simp

#print axioms small_prime_universal
end OMA.ThreeSquareAubry
