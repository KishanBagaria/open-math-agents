import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Interval
/-! Every positive integer occurs infinitely often as the exact least absolute
quartic witness for Zhi-Wei Sun's OEIS A270559. We give two residue classes for
the square and triangular coordinates and an explicit quadratic ray of values.
This is an unconditional partial result toward Sun's universality conjecture. -/

namespace OMA.QuarticWitness.LeastSupport

private theorem good_product (ps : List ℕ)
    (h : ∀ p∈ps, p%8=1 ∨ p%8=3) : ps.prod%8=1 ∨ ps.prod%8=3 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have tail := ih (fun q hq => h q (by simp [hq]))
    have head := h p (by simp)
    rw [List.prod_cons,Nat.mul_mod]
    rcases head with e|e <;> rcases tail with f|f <;> rw [e,f] <;> decide

/-- At least one prime congruent to five or seven modulo eight is coprime
to any prescribed positive modulus. -/
theorem fresh_prime (d : ℕ) (hd : 0<d) :
    ∃ p : ℕ, p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ ¬ p∣d := by
  let N := 8*d-1
  have v : N+1=8*d := by dsimp [N];omega
  have res : N%8=7 := by omega
  have nz : N≠0 := by omega
  have bad : ∃ p∈N.primeFactorsList, p%8=5 ∨ p%8=7 := by
    by_contra! none
    have ok (p : ℕ) (h : p∈N.primeFactorsList) : p%8=1 ∨ p%8=3 := by
      have dvd := Nat.dvd_of_mem_primeFactorsList h
      have odd : ¬2∣p := fun dp => by have hh := dp.trans dvd; omega
      have no := none p h
      omega
    have impossible := good_product _ ok
    rw [Nat.prod_primeFactorsList nz] at impossible
    omega
  obtain ⟨p,hp,residue⟩ := bad
  have prime := Nat.prime_of_mem_primeFactorsList hp
  refine ⟨p,prime,residue,?_⟩
  intro divides
  have a : p∣N := Nat.dvd_of_mem_primeFactorsList hp
  have b : p∣N+1 := v ▸ dvd_mul_of_dvd_right divides 8
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right a).mpr b)

end OMA.QuarticWitness.LeastSupport

namespace OMA.QuarticWitness.LeastSupport
open Polynomial FiniteField

private theorem two_nonzero {p : ℕ} [hp : Fact p.Prime] (h2 : p≠2) : (2:ZMod p)≠0 := by
  intro e
  have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp e
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp dvd)

theorem prime_norm {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (h : ZMod p) :
    ∃ a y : ZMod p, a^2+8*y^2=h := by
  have two := two_nonzero h2
  have eight : (8:ZMod p)≠0 := by
    convert pow_ne_zero 3 two using 1
    norm_num
  let f : (ZMod p)[X] := X^2
  let g : (ZMod p)[X] := C 8*X^2-C h
  have deg : (C (8:ZMod p)*X^2).degree=2 := degree_C_mul_X_pow 2 eight
  have dg : g.degree=2 := by dsimp only [g]; rw [degree_sub_C (by rw [deg];decide),deg]
  have odd : p%2=1 := (hp.out.eq_two_or_odd.resolve_left h2)
  obtain ⟨a,y,e⟩ := exists_root_sum_quadratic (f:=f) (g:=g) (degree_X_pow 2) dg
    (by rwa [ZMod.card])
  refine ⟨a,y,?_⟩
  simp [f,g] at e
  linear_combination e

private theorem solve_correction {p : ℕ} [Fact p.Prime] (h2 : p≠2) (a y q : ℤ)
    (nonsing : (a:ZMod p)≠0 ∨ (y:ZMod p)≠0) :
    ∃ s t : ℤ, (p:ℤ)∣q-2*a*s-16*y*t := by
  have two := two_nonzero h2
  have sixteen : (16:ZMod p)≠0 := by
    convert pow_ne_zero 4 two using 1
    norm_num
  suffices ∃ s t : ZMod p, 2*(a:ZMod p)*s+16*(y:ZMod p)*t=q by
    obtain ⟨s,t,st⟩ := this
    refine ⟨s.val,t.val,(CharP.intCast_eq_zero_iff (ZMod p) p _).mp ?_⟩
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination -st
  rcases nonsing with ha|hy
  · refine ⟨q/(2*a),0,?_⟩
    field_simp
    simp
  · refine ⟨0,q/(16*y),?_⟩
    field_simp
    simp

/-- A unit is a value of the binary norm at every power of an odd prime. -/
theorem odd_prime_power_norm {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h : ℤ)
    (unit : ¬ (p:ℤ)∣h) (e : ℕ) :
    ∃ a y : ℤ, (p:ℤ)^e ∣ h-(a^2+8*y^2) := by
  let : Fact p.Prime := ⟨hp⟩
  have base : ∃ a y : ℤ, (p:ℤ)∣h-(a^2+8*y^2) := by
    obtain ⟨a,y,H⟩ := prime_norm h2 (h:ZMod p)
    refine ⟨a.val,y.val,(CharP.intCast_eq_zero_iff (ZMod p) p _).mp ?_⟩
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination -H
  cases e with
  | zero => exact ⟨0,0,by simp⟩
  | succ e =>
    induction e with
    | zero => simpa using base
    | succ j ih =>
      obtain ⟨a,y,q,hq⟩ := ih
      let m : ℤ := (p:ℤ)^(j+1)
      change h-(a^2+8*y^2)=m*q at hq
      have pm : (p:ℤ)∣m := dvd_pow_self _ (by omega : j+1≠0)
      have atp : (p:ℤ)∣h-(a^2+8*y^2) := dvd_trans pm ⟨q,hq⟩
      have nons : (a:ZMod p)≠0 ∨ (y:ZMod p)≠0 := by
        by_contra! hzero
        apply unit
        apply (CharP.intCast_eq_zero_iff (ZMod p) p h).mp
        have src := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr atp
        push_cast at src
        simpa [hzero.1,hzero.2] using src
      obtain ⟨s,t,k,hk⟩ := solve_correction h2 a y q nons
      obtain ⟨d,hd⟩ := pm
      refine ⟨a+m*s,y+m*t,k-d*(s^2+8*t^2),?_⟩
      rw [pow_succ (p:ℤ) (j+1)]
      change h-((a+m*s)^2+8*(y+m*t)^2)=m*p*(k-d*(s^2+8*t^2))
      linear_combination hq + m*hk - m*(s^2+8*t^2)*hd

end OMA.QuarticWitness.LeastSupport

namespace OMA.QuarticWitness.Least
open OMA.QuarticWitness.LeastSupport
private theorem norm_divisibility {p A B : ℕ} (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (h : p∣A^2+2*B^2) : p^2∣A^2+2*B^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  have notSq : ¬IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have bz : (B : ZMod p)=0 := by
    by_contra b
    apply notSq
    refine ⟨(A:ZMod p)/(B:ZMod p),?_⟩
    field_simp
    linear_combination -eq
  have az : (A:ZMod p)=0 := by
    rw [bz] at eq
    simpa using eq
  have da := (ZMod.natCast_eq_zero_iff _ _).mp az
  have db := (ZMod.natCast_eq_zero_iff _ _).mp bz
  exact dvd_add (pow_dvd_pow_of_dvd da 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db 2) _)

def offset (p : ℕ) := (p^2-1)/8 + p

theorem offset_identity {p : ℕ} (hr : p%8=5 ∨ p%8=7) :
    8*offset p+1=p^2+8*p := by
  have sq : p^2%8=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases hr with e|e <;> rw [e]
  dsimp [offset]
  omega

theorem blocks_one {p n s y z : ℕ} (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (h : n≡s+offset p [MOD p^2]) : n≠s+y^2+z*(z+1)/2 := by
  intro en
  rw [en,Nat.add_assoc] at h
  have s1 := Nat.ModEq.add_left_cancel' s h
  have s8 := (s1.mul_left 8).add_right 1
  have tri := Nat.mul_div_cancel' (Nat.even_mul_succ_self z).two_dvd
  have eq : 8*(y^2+z*(z+1)/2)+1=(2*z+1)^2+2*(2*y)^2 := by nlinarith only [tri]
  rw [eq,offset_identity hr] at s8
  have dp : p∣p^2 := by exact dvd_pow_self _ (by decide : 2≠0)
  have da := (s8.dvd_iff dp).mpr (dvd_add dp (dvd_mul_left p 8))
  have strong := norm_divisibility hp hr da
  have cb := (s8.dvd_iff (dvd_refl _)).mp strong
  have one := (Nat.dvd_add_iff_right (dvd_refl (p^2))).mpr cb
  rw [pow_two,Nat.mul_comm 8 p] at one
  have e := Nat.dvd_of_mul_dvd_mul_left hp.pos one
  have p2 : p∣2 := (hp.dvd_of_dvd_pow (n:=3) (by exact e : p∣2^3))
  have := Nat.le_of_dvd (by decide : 0<2) p2
  omega

end OMA.QuarticWitness.Least

namespace OMA.QuarticWitness.Least
open OMA.QuarticWitness.LeastSupport

/-- A specified shift and unit target can be reached modulo the square
of an odd prime, using the polynomial T_(2w) = w(2w+1). -/
theorem fixed_target {p : ℕ} (hp : p.Prime) (odd : p≠2) (s a : ℕ)
    (unit : ¬(p:ℤ) ∣ 8*((a:ℤ)-s)+1) :
    ∃ y w : ℕ, s+y^2+w*(2*w+1) ≡ a [MOD p^2] := by
  have cop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr
    (fun d => odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d).symm)
  have u2 : IsUnit (2 : ZMod (p^2)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p^2)).mpr (cop.pow_right 2)
  have u4 : IsUnit (4 : ZMod (p^2)) := by convert u2.pow 2 using 1; norm_num
  have u8 : IsUnit (8 : ZMod (p^2)) := by convert u2.pow 3 using 1; norm_num
  obtain ⟨A,Y,h⟩ := odd_prime_power_norm hp odd _ unit 2
  have h' : ((p^2 : ℕ):ℤ) ∣ (8*((a:ℤ)-s)+1)-(A^2+8*Y^2) := by simpa using h
  have z := (CharP.intCast_eq_zero_iff (ZMod (p^2)) (p^2) _).mpr h'
  push_cast at z
  let w : ZMod (p^2) := (4:ZMod (p^2))⁻¹*((A:ZMod (p^2))-1)
  have we : 4*w+1=(A:ZMod (p^2)) := by
    dsimp only [w]
    rw [←mul_assoc,ZMod.mul_inv_of_unit _ u4,one_mul]
    ring
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨(Y:ZMod (p^2)).val,w.val,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  simp only [ZMod.natCast_zmod_val]
  apply u8.mul_left_cancel
  rw [←we] at z
  linear_combination -z

end OMA.QuarticWitness.Least

namespace OMA.QuarticWitness.Least
open OMA.QuarticWitness.LeastSupport

private theorem residue_unit {p s u : ℕ} (hp : p.Prime) (res : p%8=5 ∨ p%8=7)
    (diff : ¬(p:ℤ) ∣ (s:ℤ)-u) : ¬(p:ℤ) ∣ 8*(((s+offset p:ℕ):ℤ)-u)+1 := by
  intro h
  have ident : 8*(offset p:ℤ)+1 = (p:ℤ)^2+8*p := by exact_mod_cast offset_identity res
  have base : (p:ℤ) ∣ (p:ℤ)^2+8*p := ⟨p+8,by ring⟩
  have rem := Int.dvd_sub h base
  have small : (p:ℤ) ∣ 8*((s:ℤ)-u) := by
    convert rem using 1
    push_cast
    linear_combination -ident
  have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases pr.dvd_mul.mp small with eight|d
  · have eight' : p ∣ 8 := by exact_mod_cast eight
    have two := hp.dvd_of_dvd_pow (n:=3) (show p∣2^3 from eight')
    have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two
    omega
  · exact diff d

/-- Fix the represented shift u. Both witness coordinates have classes modulo one d
which guarantee that the value avoids every shift in a prescribed finite set. -/
theorem finite_shift_realization (u : ℕ) (S : Finset ℕ) (outside : u ∉ S) :
    ∃ a b d : ℕ, 0<d ∧ ∀ y w : ℕ, y≡a [MOD d] → w≡b [MOD d] →
      ∀ s∈S, ∀ Y Z : ℕ, u+y^2+w*(2*w+1) ≠ s+Y^2+Z*(Z+1)/2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,1,by decide,by simp⟩
  | @insert s S fresh ih =>
    have ne : s≠u := by rintro rfl; exact outside (Finset.mem_insert_self ..)
    have ne' : (s:ℤ)-u ≠ 0 := by omega
    obtain ⟨a,b,d,hd,old⟩ := ih (fun h => outside (Finset.mem_insert_of_mem h))
    let delta := ((s:ℤ)-u).natAbs
    have dn : 0<delta := Int.natAbs_pos.mpr ne'
    obtain ⟨p,hp,res,avoid⟩ := fresh_prime (d*delta) (Nat.mul_pos hd dn)
    have pd : ¬p∣d := fun h => avoid (dvd_mul_of_dvd_left h _)
    have pdel : ¬(p:ℤ)∣(s:ℤ)-u := fun h =>
      avoid (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)) _)
    obtain ⟨Y,W,localHit⟩ := fixed_target hp (by omega) u (s+offset p) (residue_unit hp res pdel)
    have co := (hp.coprime_iff_not_dvd.mpr pd).symm.pow_right 2
    obtain ⟨a',ad,ap⟩ := Nat.chineseRemainder co a Y
    obtain ⟨b',bd,bp⟩ := Nat.chineseRemainder co b W
    refine ⟨a',b',d*p^2,Nat.mul_pos hd (pow_pos hp.pos _),?_⟩
    intro y w hy hw t ht yy zz
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have ym := (hy.of_mul_left d).trans ap
      have wm := (hw.of_mul_left d).trans bp
      have eq : u+y^2+w*(2*w+1) ≡ u+Y^2+W*(2*W+1) [MOD p^2] :=
        ((ym.pow 2).add_left u).add (wm.mul ((wm.mul_left 2).add_right 1))
      exact blocks_one hp res (eq.trans localHit)
    · exact old y w ((hy.of_mul_right _).trans ad) ((hw.of_mul_right _).trans bd) t ht yy zz

/-- With a fixed positive triangular input, translation of the square input gives
arbitrarily large actual values still avoiding all other designated shifts. -/
theorem infinitely_often_fixed_shift (u : ℕ) (S : Finset ℕ) (outside : u∉S) :
    ∃ z : ℕ, 0<z ∧ ∀ K : ℕ, ∃ n y : ℕ,
      K<n ∧ n=u+y^2+z*(z+1)/2 ∧
      ∀ s∈S, ∀ Y Z : ℕ, n ≠ s+Y^2+Z*(Z+1)/2 := by
  obtain ⟨a,b,d,hd,all⟩ := finite_shift_realization u S outside
  let w := b+d
  have wp : 0<w := by dsimp [w];omega
  have wb : w≡b [MOD d] := by dsimp [w,Nat.ModEq];simp
  refine ⟨2*w,by omega,?_⟩
  intro K
  let y := a+(K+1)*d
  have ya : y≡a [MOD d] := by dsimp [y,Nat.ModEq];simp
  have ky : K<y := by
    have := Nat.mul_le_mul_left (K+1) hd
    dsimp [y]; omega
  refine ⟨u+y^2+w*(2*w+1),y,?_,?_,all y w ya wb⟩
  · have h : y ≤ y^2 := Nat.le_self_pow (by decide) y
    omega
  · rw [show 2*w*(2*w+1)=2*(w*(2*w+1)) by ring,Nat.mul_div_cancel_left _ (by decide)]

end OMA.QuarticWitness.Least

namespace OMA.QuarticWitness.Least
open OMA.QuarticWitness.LeastSupport

private theorem quartic_nonnegative (x : ℤ) : 0 ≤ x^4+x^3 := by
  rw [show x^4+x^3=x^2*(x*(x+1)) by ring]
  apply mul_nonneg (sq_nonneg _)
  by_cases pos : 0 ≤ x
  · exact mul_nonneg pos (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem quartic_less {x : ℤ} {B : ℕ} (h : x.natAbs < B) :
    (x^4+x^3).toNat < B^4+B^3 := by
  apply (Int.toNat_lt (quartic_nonnegative _)).mpr
  have up4 : (x.natAbs:ℤ)^4 < (B:ℤ)^4 := by
    exact_mod_cast Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
  have up3 : (x.natAbs:ℤ)^3 ≤ (B:ℤ)^3 := by
    exact_mod_cast Nat.pow_le_pow_left h.le 3
  push_cast
  obtain pos|neg := Int.natAbs_eq x
  · calc x^4+x^3 = (x.natAbs:ℤ)^4+(x.natAbs:ℤ)^3 := congrArg (fun t : ℤ => t^4+t^3) pos
         _ < _ := by omega
  · calc x^4+x^3 = (-(x.natAbs:ℤ))^4+(-(x.natAbs:ℤ))^3 := congrArg (fun t : ℤ => t^4+t^3) neg
         _ < _ := by nlinarith only [up4,up3,show 0 ≤ (x.natAbs:ℤ)^3 by positivity]

/-- For each positive B there are fixed a,d,z with d,z positive. Every value
of the displayed quadratic ray has exact least absolute quartic witness B.
The exclusion even allows competing triangular coordinates to be zero. -/
theorem exact_least_quartic_ray (B : ℕ) (hB : 0<B) :
    ∃ a d z : ℕ, 0<d ∧ 0<z ∧ ∀ j : ℕ, ∀ x : ℤ, ∀ Y Z : ℕ,
      ((B^4+B^3+(a+j*d)^2+z*(z+1)/2 : ℕ) : ℤ) =
        x^4+x^3+(Y:ℤ)^2+(Z*(Z+1)/2:ℕ) → B ≤ x.natAbs := by
  let X : Finset ℤ := Finset.Ioo (-(B:ℤ)) (B:ℤ)
  let S := X.image fun x : ℤ => (x^4+x^3).toNat
  have inside {x : ℤ} : x ∈ X ↔ x.natAbs < B := by
    change x ∈ Finset.Ioo _ _ ↔ _
    rw [Finset.mem_Ioo]
    rcases Int.natAbs_eq x with pos|neg <;> omega
  have outside : B^4+B^3 ∉ S := by
    intro mem
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp mem
    have := quartic_less (inside.mp hx)
    omega
  obtain ⟨a,b,d,hd,all⟩ := finite_shift_realization (B^4+B^3) S outside
  let w := b+d
  have wb : w≡b [MOD d] := by dsimp [w,Nat.ModEq];simp
  have wp : 0<w := by dsimp [w];omega
  refine ⟨a,d,2*w,hd,by omega,?_⟩
  intro j x Y Z eq
  by_contra! small
  have ya : a+j*d ≡ a [MOD d] := by dsimp [Nat.ModEq];simp
  have bad := all _ w ya wb _ (Finset.mem_image_of_mem _ (inside.mpr small)) Y Z
  apply bad
  have tri : 2*w*(2*w+1)/2=w*(2*w+1) := by
    rw [show 2*w*(2*w+1)=2*(w*(2*w+1)) by ring,Nat.mul_div_cancel_left _ (by decide)]
  rw [tri] at eq
  exact_mod_cast (by simpa only [Int.toNat_of_nonneg (quartic_nonnegative x)] using eq :
    ((B^4+B^3+(a+j*d)^2+w*(2*w+1):ℕ):ℤ) =
      ((x^4+x^3).toNat:ℤ)+(Y:ℤ)^2+(Z*(Z+1)/2:ℕ))

/-- Every positive B occurs as the exact minimum at arbitrarily large n.
The same positive triangular coordinate works along the whole ray. -/
theorem exact_least_quartic_often (B : ℕ) (hB : 0<B) :
    ∃ z : ℕ, 0<z ∧ ∀ K : ℕ, ∃ n y : ℕ, K<n ∧
      n=B^4+B^3+y^2+z*(z+1)/2 ∧ ∀ x : ℤ, ∀ Y Z : ℕ,
      (n:ℤ)=x^4+x^3+(Y:ℤ)^2+(Z*(Z+1)/2:ℕ) → B ≤ x.natAbs := by
  obtain ⟨a,d,z,hd,hz,all⟩ := exact_least_quartic_ray B hB
  refine ⟨z,hz,?_⟩
  intro K
  let y := a+(K+1)*d
  have ky : K < y := by
    have := Nat.mul_le_mul_left (K+1) hd
    dsimp [y]; omega
  have sq : y ≤ y^2 := Nat.le_self_pow (by decide) y
  exact ⟨_,y,by omega,rfl,all (K+1)⟩

/-- The least absolute value among witnesses satisfying the OEIS sign conventions
is exactly B for arbitrarily large represented integers. -/
theorem every_minimum_occurs (B : ℕ) (hB : 0 < B) :
    ∀ K : ℕ, ∃ n : ℕ, K < n ∧ IsLeast
      {r : ℕ | ∃ x : ℤ, x ≠ 0 ∧ x.natAbs = r ∧ ∃ Y Z : ℕ, 0 < Z ∧
        (n:ℤ) = x^4+x^3+(Y:ℤ)^2+(Z*(Z+1)/2:ℕ)} B := by
  obtain ⟨z,hz,atLarge⟩ := exact_least_quartic_often B hB
  intro K
  obtain ⟨n,y,large,eq,minimum⟩ := atLarge K
  refine ⟨n,large,⟨?_,?_⟩⟩
  · refine ⟨B,by exact_mod_cast (Nat.ne_of_gt hB),rfl,y,z,hz,?_⟩
    exact_mod_cast eq
  · intro r mem
    obtain ⟨x,_,rfl,Y,Z,_,h⟩ := mem
    exact minimum x Y Z h

end OMA.QuarticWitness.Least
