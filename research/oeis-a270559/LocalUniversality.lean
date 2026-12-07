import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith

/-!
# Local universality for Zhi-Wei Sun’s quartic representation conjecture (OEIS A270559)

Every residue class contains a value of the exact quartic, square, and positive
triangular expression. The chosen positive quartic parameter is simultaneously
a square root of unity modulo the prescribed modulus.
-/

namespace OMA.QuarticWitness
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

end OMA.QuarticWitness

namespace OMA.QuarticWitness

/-- An odd square realizes 8n+1 at every dyadic precision. -/
theorem dyadic_norm (n : ℤ) (e : ℕ) :
    ∃ z : ℤ, (2:ℤ)^e*8 ∣ 8*n+1-(2*z+1)^2 := by
  induction e with
  | zero => exact ⟨0,n,by ring⟩
  | succ j ih =>
    obtain ⟨z,q,hq⟩ := ih
    let m : ℤ := 2^j
    change 8*n+1-(2*z+1)^2=m*8*q at hq
    refine ⟨z+2*m*q, -q*z-m*q^2,?_⟩
    rw [pow_succ (2:ℤ) j]
    change 8*n+1-(2*(z+2*m*q)+1)^2=m*2*8*(-q*z-m*q^2)
    linear_combination hq

private theorem norm_cast {m : ℕ} {a y h : ℤ} (div : (m:ℤ)∣h-(a^2+8*y^2)) :
    (a:ZMod m)^2+8*(y:ZMod m)^2=(h:ZMod m) := by
  have eq := (CharP.intCast_eq_zero_iff (ZMod m) m _).mpr div
  push_cast at eq
  linear_combination -eq

private theorem polynomial_at_prime (p e : ℕ) (hp : p.Prime) (n : ℤ) :
    ∃ x y a : ZMod (p^e), x^2=1 ∧ 8*(x^4+x^3+y^2)+a^2=8*(n:ZMod (p^e))+1 := by
  by_cases two : p=2
  · subst p
    obtain ⟨z,q,hq⟩ := dyadic_norm n e
    have d : ((2^e:ℕ):ℤ) ∣ (8*n+1)-((2*z+1)^2+8*0^2) := by
      refine ⟨8*q,?_⟩
      push_cast
      linear_combination hq
    have eq := norm_cast d
    push_cast at eq
    refine ⟨-1,0,2*(z:ZMod (2^e))+1,by ring,?_⟩
    linear_combination eq
  · have choose (v h : ℤ) (hv : v^2=1) (eq : h=8*(n-(v^4+v^3))+1)
        (unit : ¬ (p:ℤ)∣h) :
        ∃ x y a : ZMod (p^e), x^2=1 ∧ 8*(x^4+x^3+y^2)+a^2=8*(n:ZMod (p^e))+1 := by
      obtain ⟨a,y,d⟩ := odd_prime_power_norm hp two h unit e
      have d' : ((p^e:ℕ):ℤ)∣h-(a^2+8*y^2) := by simpa using d
      have he := norm_cast d'
      rw [eq] at he
      push_cast at he
      refine ⟨v,y,a,?_,?_⟩
      · exact_mod_cast congrArg (fun z : ℤ => (z:ZMod (p^e))) hv
      · linear_combination he
    by_cases unit : ¬(p:ℤ)∣8*n+1
    · exact choose (-1) (8*n+1) (by norm_num) (by ring) unit
    · apply choose 1 (8*n-15) (by norm_num) (by ring)
      intro bad
      have diff := Int.dvd_sub (not_not.mp unit) bad
      have d : (p:ℤ)∣16 := by
        convert diff using 1
        ring
      have dn : p∣16 := by exact_mod_cast d
      have d2 := hp.dvd_of_dvd_pow (n:=4) (show p∣2^4 from dn)
      exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)

/-- All finite rings of residues carry a solution to the cleared equation,
and the quartic coordinate can simultaneously be a square root of unity. -/
theorem polynomial_all_moduli (m : ℕ) (hm : 0<m) (n : ℤ) :
    ∃ x y a : ZMod m, x^2=1 ∧ 8*(x^4+x^3+y^2)+a^2=8*(n:ZMod m)+1 := by
  revert hm
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => exact fun _ => polynomial_at_prime p e hp n
  | coprime l r hl hr co il ir =>
    intro _
    obtain ⟨x,y,a,xsq,eq⟩ := il (by omega)
    obtain ⟨x',y',a',xsq',eq'⟩ := ir (by omega)
    let E := ZMod.chineseRemainder co
    refine ⟨E.symm (x,x'),E.symm (y,y'),E.symm (a,a'),?_,?_⟩ <;> apply E.injective
    · simp only [map_pow,map_one,RingEquiv.apply_symm_apply]
      exact Prod.ext xsq xsq'
    · simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast,map_one,RingEquiv.apply_symm_apply]
      exact Prod.ext eq eq'

end OMA.QuarticWitness

namespace OMA.QuarticWitness

/-- For every positive modulus and every integer target, the precise
quartic-plus-square-plus-positive-triangular expression has a solution. Its
quartic parameter can even be chosen positive and a square root of unity. -/
theorem every_residue (m : ℕ) (hm : 0<m) (n : ℤ) :
    ∃ x : ℤ, ∃ y z : ℕ, 0<x ∧ 0<z ∧ x^2≡1 [ZMOD (m:ℤ)] ∧
      n≡x^4+x^3+(y:ℤ)^2+(z*(z+1)/2:ℕ) [ZMOD (m:ℤ)] := by
  let N := 8*m
  have pos : 0<N := by dsimp [N];omega
  let : NeZero N := ⟨pos.ne'⟩
  obtain ⟨x,y,a,hx,eq⟩ := polynomial_all_moduli N pos n
  let X := x.val+N
  let A := a.val+N
  let Y := y.val
  have cx : ((X:ℤ):ZMod N)=x := by dsimp [X];push_cast;simp
  have ca : ((A:ℤ):ZMod N)=a := by dsimp [A];push_cast;simp
  have cy : ((Y:ℤ):ZMod N)=y := by dsimp [Y];simp
  have sq : (N:ℤ)∣(X:ℤ)^2-1 := by
    apply (CharP.intCast_eq_zero_iff (ZMod N) N _).mp
    push_cast
    rw [show (X:ZMod N)=x by simpa using cx,hx,sub_self]
  have d : (N:ℤ)∣8*n+1-(8*((X:ℤ)^4+X^3+Y^2)+A^2) := by
    apply (CharP.intCast_eq_zero_iff (ZMod N) N _).mp
    push_cast
    rw [show (X:ZMod N)=x by simpa using cx,show (Y:ZMod N)=y by simpa using cy,
      show (A:ZMod N)=a by simpa using ca,eq,sub_self]
  obtain ⟨k,hk⟩ := d
  dsimp [N] at hk
  have ident : (A:ℤ)^2=8*(n-(X:ℤ)^4-X^3-Y^2-(m:ℤ)*k)+1 := by linear_combination -hk
  have par : A%2=1 := by
    by_contra e
    have zero : A%2=0 := by omega
    have e2 : ((A:ℤ)^2)%2=0 := by
      rw [pow_two,Int.mul_emod]
      have c : (A:ℤ)%2=0 := by exact_mod_cast zero
      simp [c]
    have parity := congrArg (fun t : ℤ => t%2) ident
    omega
  let z := A/2
  have he : 2*z+1=A := by dsimp [z];omega
  have htri := Nat.mul_div_cancel' (Nat.even_mul_succ_self z).two_dvd
  have ht : 8*((z*(z+1)/2:ℕ):ℤ)+1=(A:ℤ)^2 := by
    have h1 : 2*((z*(z+1)/2:ℕ):ℤ)=(z:ℤ)*(z+1) := by exact_mod_cast htri
    have h2 : 2*(z:ℤ)+1=(A:ℤ) := by exact_mod_cast he
    rw [←h2]
    linear_combination 4*h1
  have mN : (m:ℤ)∣(N:ℤ) := by dsimp [N];exact dvd_mul_left _ _
  refine ⟨X,Y,z,by dsimp [X];exact_mod_cast (by omega : 0<x.val+N),
    by dsimp [z,A,N];omega, (Int.modEq_iff_dvd.mpr (mN.trans sq)).symm,?_⟩
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k,?_⟩
  linarith only [ht,ident]

end OMA.QuarticWitness
