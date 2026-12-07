import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Group.Even
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Ring.Units
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# A precision-nine criterion for irreducibility of Boole period polynomials

This standalone file proves the rational irreducibility criterion using only
Mathlib, including both residue-field and integral lifting arguments. The
definitions of iter and g are copied from the formalized MathOverflow statement
by @max-otc. The characteristic-three conjugacy was previously used by
@zhoubobby in the project desk. The precision-nine argument appears in the
linked companion. The final theorem is OMA.BooleNine.irreducible_criterion.

Source: https://mathoverflow.net/questions/503833

Manuscript: https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md
-/

namespace OMA.S_mo_503833

open Polynomial

/-- The pair (numerator, denominator) of the n-th iterate of f(x) = x - 1/x = (x^2-1)/x. -/
noncomputable def iter (n : ℕ) : ℚ[X] × ℚ[X] :=
  (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (X, 1)

/-- g_n, the numerator of f^n(x) - x. -/
noncomputable def g (n : ℕ) : ℚ[X] := (iter n).1 - X * (iter n).2

end OMA.S_mo_503833

namespace OMA.BooleLift
open Polynomial

private theorem diagonal_step {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (a b : K[X]) :
    (a^2-b^2) + C i*(a*b) = (a-C i*b)^2 ∧
    (a^2-b^2) - C i*(a*b) = (a+C i*b)^2 := by
  have hI : (C i)^2 = (-1 : K[X]) := by rw [← map_pow,hi,map_neg,map_one]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  constructor
  · calc
      _ = a^2 + (C i)^2*b^2+C i*(a*b)-3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring
  · calc
      _ = a^2 + (C i)^2*b^2-C i*(a*b)+3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring

theorem cayley_cube {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (k W : ℕ) (he : 2^(2*k+1)+1=3*W) :
    let q := (fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    C (2*i)*(q.1-X*q.2) = ((X+C i)^W-(X-C i)^W)^3 := by
  let T := fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun t : ℕ => T^[t] (X,1)
  have step (n : ℕ) : Q (n+1) = T (Q n) := Function.iterate_succ_apply' T n _
  have plus (n : ℕ) : (Q (n+1)).1+C i*(Q (n+1)).2=((Q n).1-C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).1
  have minus (n : ℕ) : (Q (n+1)).1-C i*(Q (n+1)).2=((Q n).1+C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).2
  have odd (t : ℕ) :
      (Q (2*t+1)).1+C i*(Q (2*t+1)).2=(X-C i)^(2^(2*t+1)) ∧
      (Q (2*t+1)).1-C i*(Q (2*t+1)).2=(X+C i)^(2^(2*t+1)) := by
    induction t with
    | zero =>
      change (Q (0+1)).1+C i*(Q (0+1)).2=_ ∧ (Q (0+1)).1-C i*(Q (0+1)).2=_
      rw [plus,minus]
      simp [Q]
    | succ t ih =>
      rw [show 2*(t+1)+1=(2*t+1)+1+1 by omega,plus (2*t+1+1),minus (2*t+1),
        minus (2*t+1+1),plus (2*t+1),ih.1,ih.2]
      simp only [pow_succ (2:ℕ) (2*t+1+1),pow_succ (2:ℕ) (2*t+1),pow_mul, and_self]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  change C (2*i)*((Q (2*k+1)).1-X*(Q (2*k+1)).2)=_
  have c2 : C (2*i) = (2:K[X])*C i := by rw [map_mul,show (2:K)=1+1 by ring,map_add,map_one]; ring
  calc
    _ = (X+C i)*((Q (2*k+1)).1-C i*(Q (2*k+1)).2) -
        (X-C i)*((Q (2*k+1)).1+C i*(Q (2*k+1)).2) := by rw [c2]; ring
    _ = (X+C i)^(2^(2*k+1)+1)-(X-C i)^(2^(2*k+1)+1) := by rw [(odd k).1,(odd k).2]; ring
    _ = ((X+C i)^W)^3-((X-C i)^W)^3 := by rw [he,Nat.mul_comm 3 W]; simp only [pow_mul]
    _ = _ := by
      let a := (X+C i)^W
      let b := (X-C i)^W
      change a^3-b^3=(a-b)^3
      calc
        _ = a^3-b^3-3*a*b*(a-b) := by rw [h3]; ring
        _ = _ := by ring
end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial

theorem original_base_change {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    let qr := (fun q : R[X] × R[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    let qs := (fun q : S[X] × S[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    qr.1.map f = qs.1 ∧ qr.2.map f = qs.2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply',Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, ih.1,ih.2,and_self]

theorem period_original (n : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
    (q.1-X*q.2).map (Int.castRingHom ℚ) = OMA.S_mo_503833.g n := by
  obtain ⟨h,j⟩ := original_base_change (Int.castRingHom ℚ) n
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_X,h,j,OMA.S_mo_503833.g,
    OMA.S_mo_503833.iter]

theorem period_primitive (k : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[k+2] (X,1)
    (q.1-X*q.2).IsPrimitive := by
  let T := fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun j : ℕ => T^[j] (X,1)
  have step (j : ℕ) : Q (j+1) = T (Q j) := Function.iterate_succ_apply' T j _
  have val (j : ℕ) : (Q (j+2)).1.eval 0=1 ∧ (Q (j+2)).2.eval 0=0 := by
    induction j with
    | zero => norm_num [Q, T, Function.iterate_succ_apply']
    | succ j ih => rw [step (j+2)]; simp [T,ih.1,ih.2]
  change ((Q (k+2)).1-X*(Q (k+2)).2).IsPrimitive
  intro a ha
  obtain ⟨b,h⟩ := ha
  change (Q (k+2)).1-X*(Q (k+2)).2 = C a*b at h
  have e := congrArg (fun f : ℤ[X] => f.eval 0) h
  simp [(val k).1] at e
  exact isUnit_of_dvd_one ⟨_,e⟩

theorem period_leading_data (t : ℕ) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[t+1] (X,1)
    q.1.Monic ∧ q.2.Monic ∧ q.1.natDegree=2^(t+1) ∧ q.2.natDegree=2^(t+1)-1 ∧
      (q.1-X*q.2).natDegree=2^(t+1)-2 ∧ (q.1-X*q.2).leadingCoeff=-(t+1:ℤ) := by
  let T := fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun j : ℕ => T^[j] (X,1)
  have step (j : ℕ) : Q (j+1) = T (Q j) := Function.iterate_succ_apply' T j _
  change (Q (t+1)).1.Monic ∧ (Q (t+1)).2.Monic ∧ (Q (t+1)).1.natDegree=_ ∧
    (Q (t+1)).2.natDegree=_ ∧ ((Q (t+1)).1-X*(Q (t+1)).2).natDegree=_ ∧
    ((Q (t+1)).1-X*(Q (t+1)).2).leadingCoeff=_
  induction t with
  | zero =>
    have e : (X^2-1-X*X : ℤ[X]) = -1 := by ring
    have h : ((X:ℤ[X])^2-1).Monic := monic_X_pow_sub_C 1 (by decide : 2≠0)
    have hd : ((X:ℤ[X])^2-1).natDegree=2 := natDegree_X_pow_sub_C (r:=1)
    simp [Q,T,Function.iterate_succ_apply',e,h,hd]
  | succ t ih =>
    rw [step (t+1)]
    let a := (Q (t+1)).1
    let b := (Q (t+1)).2
    change a.Monic ∧ b.Monic ∧ a.natDegree=_ ∧ b.natDegree=_ ∧ (a-X*b).natDegree=_ ∧
      (a-X*b).leadingCoeff=_ at ih
    obtain ⟨ma,mb,da,db,dg,lg⟩ := ih
    change (a^2-b^2).Monic ∧ (a*b).Monic ∧ (a^2-b^2).natDegree=_ ∧ (a*b).natDegree=_ ∧
      (a^2-b^2-X*(a*b)).natDegree=_ ∧ (a^2-b^2-X*(a*b)).leadingCoeff=_
    have gne : a-X*b≠0 := by intro h; rw [h,leadingCoeff_zero] at lg; omega
    have hp : 2≤2^(t+1) := by have := Nat.two_pow_pos t; rw [pow_succ]; omega
    have lt : (b^2).degree < (a^2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero _ mb.ne_zero),degree_eq_natDegree (pow_ne_zero _ ma.ne_zero)]
      simp only [Nat.cast_lt, natDegree_pow, da, db]
      omega
    have d : (a*(a-X*b)).natDegree=(b^2).natDegree := by
      rw [natDegree_mul ma.ne_zero gne,natDegree_pow,da,db,dg]; omega
    have de : (a*(a-X*b)).degree=(b^2).degree := by
      rw [degree_eq_natDegree (mul_ne_zero ma.ne_zero gne),degree_eq_natDegree (pow_ne_zero _ mb.ne_zero),d]
    have l : (a*(a-X*b)).leadingCoeff-(b^2).leadingCoeff= -((t+1:ℕ)+1:ℤ) := by
      rw [leadingCoeff_mul,leadingCoeff_pow,ma.leadingCoeff,mb.leadingCoeff,lg]; push_cast; ring
    have ne : (a*(a-X*b)).leadingCoeff≠(b^2).leadingCoeff := by rw [←sub_ne_zero,l]; omega
    have e : a^2-b^2-X*(a*b)=a*(a-X*b)-b^2 := by ring
    refine ⟨(ma.pow _).sub_of_left lt,ma.mul mb,?_,?_,?_,?_⟩
    · rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt lt),natDegree_pow,da,pow_succ]; omega
    · rw [natDegree_mul ma.ne_zero mb.ne_zero,da,db,pow_succ]; omega
    · rw [e]
      have hn : (a*(a-X*b)).leadingCoeff + (-(b^2)).leadingCoeff ≠ 0 := by
        simpa [sub_eq_add_neg] using sub_ne_zero.mpr ne
      have eq : (a*(a-X*b)-b^2).degree = (b^2).degree := by
        rw [sub_eq_add_neg,degree_add_eq_of_leadingCoeff_add_ne_zero hn,degree_neg,de,max_self]
      rw [natDegree_eq_of_degree_eq eq,natDegree_pow,db,pow_succ]; omega
    · rw [e,leadingCoeff_sub_of_degree_eq de ne,l]
end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial

/-- The square of the residue prime detects nontrivial integral factorizations. -/
theorem irreducible_outside_square {K : Type*} [Field K]
    (reduce : ℤ →+* K)
    (F : ℤ[X]) (hF : F.IsPrimitive) (deg : 0<F.natDegree) (lead : reduce F.leadingCoeff≠0)
    (G : K[X]) (prime : Irreducible G) (s : ℕ) (primary : F.map reduce ∣ G^s)
    (once : F ∉ (Ideal.comap (Polynomial.mapRingHom reduce) (Ideal.span {G}))^2) : Irreducible (F.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hF).mp
  refine ⟨not_isUnit_of_natDegree_pos _ deg,?_⟩
  intro A B eq
  by_contra! forbidden
  have hne : reduce A.leadingCoeff * reduce B.leadingCoeff ≠ 0 := by
    rwa [eq,leadingCoeff_mul,map_mul] at lead
  have forFactor (U : ℤ[X]) (hd : U∣F) (hu : ¬IsUnit U) (hl : reduce U.leadingCoeff≠0) : G ∣ U.map reduce := by
    have hpos : 0<U.natDegree := by
      by_contra! hd0
      have ee := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd0)
      have hcu : IsUnit (U.coeff 0) := hF _ (ee ▸ hd)
      exact hu (ee ▸ hcu.map C)
    have hdu : U.map reduce ∣ G^s := (map_dvd reduce hd).trans primary
    obtain ⟨i,_,assoc⟩ := (dvd_prime_pow prime.prime s).mp hdu
    cases i with
    | zero =>
      have hunit : IsUnit (U.map reduce) := assoc.isUnit_iff.mpr (by simp)
      have nz := natDegree_eq_zero_of_isUnit hunit
      rw [natDegree_map_of_leadingCoeff_ne_zero reduce hl] at nz
      omega
    | succ i => exact (dvd_pow_self G (Nat.succ_ne_zero _)).trans assoc.symm.dvd
  have a := forFactor A (eq ▸ dvd_mul_right A B) forbidden.1 (left_ne_zero_of_mul hne)
  have b := forFactor B (eq ▸ dvd_mul_left B A) forbidden.2 (right_ne_zero_of_mul hne)
  apply once
  rw [eq,pow_two]
  apply Ideal.mul_mem_mul
  · exact (Ideal.mem_span_singleton.mpr a : A.map reduce ∈ Ideal.span {G})
  · exact (Ideal.mem_span_singleton.mpr b : B.map reduce ∈ Ideal.span {G})

end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial

private theorem base_dvd {K : Type*} [Field K] (f : ZMod 3 →+* K) (F : ℤ[X]) (G : (ZMod 3)[X])
    (h : F.map (Int.castRingHom K) = -(G.map f)^3) : F.map (Int.castRingHom (ZMod 3)) ∣ G^3 := by
  refine ⟨-1,?_⟩
  apply Polynomial.map_injective f f.injective
  rw [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_neg,Polynomial.map_one]
  have fs : f.comp (Int.castRingHom (ZMod 3)) = Int.castRingHom K := Subsingleton.elim _ _
  rw [fs,h]; ring

set_option maxHeartbeats 700000 in
theorem cayley_primary {K : Type*} [Field K] [CharP K 3] (f : ZMod 3 →+* K)
    (k W : ℕ) (he : 2^(2*k+1)+1=3*W) (i : K) (hi : i^2=-1) (G : (ZMod 3)[X])
    (hg : C (2*i)*G.map f=(X+C i)^W-(X-C i)^W) :
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    (q.1-X*q.2).map (Int.castRingHom (ZMod 3)) ∣ G^3 := by
  let n := 2*k+1
  let qi := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  let qe := (fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  have hc := cayley_cube i hi k W he
  change C (2*i)*(qe.1-X*qe.2)=_ at hc
  rw [←hg] at hc
  have ii : i≠0 := by intro e; simp [e] at hi
  have tw : (2:K)≠0 := fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have cn : (C (2*i) : K[X])≠0 := C_ne_zero.mpr (mul_ne_zero tw ii)
  have sq : (C (2*i):K[X])^2=-1 := by
    have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
    have h4 : (2:K)^2=1 := by calc
      (2:K)^2 = (3:K)+1 := by ring
      _ = 1 := by rw [h3]; simp
    rw [←map_pow,mul_pow,h4,hi,one_mul,map_neg,map_one]
  have L : qe.1-X*qe.2= -(G.map f)^3 := by
    apply mul_left_cancel₀ cn
    rw [hc,mul_pow,show (C (2*i):K[X])^3=C (2*i)*(C (2*i):K[X])^2 by ring,sq]; ring
  obtain ⟨h,j⟩ := original_base_change (Int.castRingHom K) n
  change qi.1.map (Int.castRingHom K)=qe.1 at h
  change qi.2.map (Int.castRingHom K)=qe.2 at j
  refine base_dvd f (qi.1-X*qi.2) G ?_
  calc
    _ = qi.1.map (Int.castRingHom K) - X*qi.2.map (Int.castRingHom K) := by
      rw [Polynomial.map_sub,Polynomial.map_mul,map_X]
    _ = qe.1-X*qe.2 := congrArg₂ (fun a b : K[X] => a-X*b) h j
    _ = _ := L
end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial

/-- The imaginary-coordinate recurrence descends the normalized Cayley polynomial to F3. -/
theorem cayley_over_prime_field {K : Type*} [Field K] (f : ZMod 3 →+* K) (i : K) (hi : i^2=-1)
    (W : ℕ) : ∃ G : (ZMod 3)[X], C (2*i)*G.map f=(X+C i)^W-(X-C i)^W := by
  let T := fun q : (ZMod 3)[X] × (ZMod 3)[X] => (X*q.1-q.2, q.1+X*q.2)
  let Q := fun n : ℕ => T^[n] (1,0)
  have step (n : ℕ) : Q (n+1)=T (Q n) := Function.iterate_succ_apply' T n _
  have sq : (C i)^2=(-1:K[X]) := by rw [←map_pow,hi,map_neg,map_one]
  have P (n : ℕ) :
      (X+C i)^n=(Q n).1.map f + C i*(Q n).2.map f ∧
      (X-C i)^n=(Q n).1.map f - C i*(Q n).2.map f := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [pow_succ,pow_succ,ih.1,ih.2,step]
      simp only [T,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,map_X]
      generalize (Q n).1.map f=a
      generalize (Q n).2.map f=b
      constructor <;> linear_combination (b * sq)
  refine ⟨(Q W).2,?_⟩
  rw [(P W).1,(P W).2,map_mul,show C (2:K)=(2:K[X]) by rw [show (2:K)=1+1 by ring,map_add,map_one];ring]
  ring
end OMA.BooleLift

namespace OMA.BooleLift
/-- A finite-field return of the Cayley point forces a return of the signed Frobenius exponent. -/
theorem signed_return {K : Type*} [Field K] [CharP K 3] (i a : K) (hi : i^2=-1)
    (z : Kˣ) {W : ℕ} (hz : IsPrimitiveRoot z W) (label : (a+i)/(a-i)=z)
    (n : ℕ) (back : a^(3^n)=a) :
    orderOf (-3:ZMod W) ∣ n := by
  let L := fun b : K => (b+i)/(b-i)
  have ip : i^3=-i := by rw [show (3:ℕ)=2+1 by decide,pow_succ,hi]; ring
  have step (b : K) : L (b^3)=(L b)^(-3:ℤ) := by
    have h1 : (b+i)^3=b^3-i := by rw [add_pow_char,ip];ring
    have h2 : (b-i)^3=b^3+i := by rw [sub_pow_char,ip];ring
    dsimp [L]
    rw [←h1,←h2]
    simp [div_pow]
  have run (t : ℕ) : L (a^(3^t)) = (z^((-3:ℤ)^t):Kˣ) := by
    induction t with
    | zero => simpa [L] using label
    | succ t ih =>
      rw [pow_succ,pow_mul,step,ih,pow_succ,zpow_mul]
      simp only [Units.val_zpow_eq_zpow_val]
  have ret := run n
  rw [back,show L a=(z:K) from label] at ret
  have uu : z^((-3:ℤ)^n)=z^(1:ℤ) := by simpa using (Units.ext ret.symm)
  have dd := (orderOf_dvd_sub_iff_zpow_eq_zpow).mpr uu
  rw [←hz.eq_orderOf] at dd
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have congr : (((-3:ℤ)^n : ℤ) : ZMod W)=((1:ℤ):ZMod W) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr dd).symm
  push_cast at congr
  exact congr
end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial
theorem finite_return {K : Type*} [Field K] [Algebra (ZMod 3) K] (a : K) (hi : IsIntegral (ZMod 3) a) :
    a^(3^(minpoly (ZMod 3) a).natDegree)=a := by
  let M := IntermediateField.adjoin (ZMod 3) ({a} : Set K)
  let : FiniteDimensional (ZMod 3) M := IntermediateField.adjoin.finiteDimensional hi
  let : Finite M := Module.finite_of_finite (ZMod 3)
  let : Fintype M := Fintype.ofFinite M
  let b : M := ⟨a,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have bc := FiniteField.pow_card b
  rw [Module.card_eq_pow_finrank (K:=ZMod 3),ZMod.card] at bc
  change b^ (3^Module.finrank (ZMod 3) M)=b at bc
  rw [show Module.finrank (ZMod 3) M=(minpoly (ZMod 3) a).natDegree from
    IntermediateField.adjoin.finrank hi] at bc
  exact congrArg Subtype.val bc

theorem degree_bound {K : Type*} [Field K] (f : ZMod 3 →+* K) (i : K) (hu : 2*i≠0)
    (G : (ZMod 3)[X]) (W : ℕ) (hw : W≠0) (rel : C (2*i)*G.map f=(X+C i)^W-(X-C i)^W) :
    G.natDegree<W := by
  by_cases gn : G=0
  · simpa [gn] using Nat.pos_of_ne_zero hw
  have m1 := (monic_X_add_C i).pow W
  have m2 := (monic_X_sub_C i).pow W
  have deg (H : K[X]) (h : H.Monic) (d : H.natDegree=1) : (H^W).degree=W := by
    rw [degree_eq_natDegree (pow_ne_zero _ h.ne_zero),natDegree_pow,d,mul_one]
  have d1 := deg (X+C i) (monic_X_add_C i) (natDegree_X_add_C i)
  have d2 := deg (X-C i) (monic_X_sub_C i) (natDegree_X_sub_C i)
  have h := degree_sub_lt_left (d1.trans d2.symm) m1.ne_zero (m1.leadingCoeff.trans m2.leadingCoeff.symm)
  rw [←rel,d1,degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hu) (Polynomial.map_ne_zero gn)),
    natDegree_C_mul hu,natDegree_map] at h
  exact_mod_cast h
end OMA.BooleLift

namespace OMA.BooleLift
open Polynomial

theorem orbit_irreducible (W : ℕ) (hw : 1<W) (modW : ¬3∣W) (ord : orderOf (-3:ZMod W)=W-1) :
    ∃ (i : AlgebraicClosure (ZMod 3)) (G : (ZMod 3)[X]), i^2=-1 ∧ Irreducible G ∧
      C (2*i)*G.map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) =
        (X+C i)^W-(X-C i)^W := by
  let K := AlgebraicClosure (ZMod 3)
  let f := algebraMap (ZMod 3) K
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide : 0<2)
  have iz : i≠0 := by intro e; simp [e] at hi
  have tw : (2:K)≠0 := fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have ui := mul_ne_zero tw iz
  obtain ⟨G,rel⟩ := cayley_over_prime_field f i hi W
  refine ⟨i,G,hi,?_,rel⟩
  let : NeZero (W:K) := ⟨fun h => modW ((CharP.cast_eq_zero_iff K 3 W).mp h)⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (cyclotomic W K)
    (degree_cyclotomic_pos W K (by omega)).ne'
  have pr : IsPrimitiveRoot z W := isRoot_cyclotomic_iff.mp hz
  have zz : z≠1 := pr.ne_one hw
  have zn : z-1≠0 := sub_ne_zero.mpr zz
  let a := i*(z+1)/(z-1)
  have denom : a-i≠0 := by
    have e : a-i=(2*i)/(z-1) := by change i*(z+1)/(z-1)-i=(2*i)/(z-1);rw [div_sub' zn]; congr 1; ring
    rw [e];exact div_ne_zero ui zn
  have label : (a+i)/(a-i)=z := by
    apply (div_eq_iff denom).mpr
    change i*(z+1)/(z-1)+i=z*(i*(z+1)/(z-1)-i)
    rw [div_add' _ _ _ zn,div_sub' zn,←mul_div_assoc];congr 1;ring
  have roots : (a+i)^W=(a-i)^W := by
    have e := congrArg (fun u : K => u^W) label
    rw [div_pow,pr.pow_eq_one,div_eq_one_iff_eq (pow_ne_zero _ denom)] at e
    exact e
  have eva (b : K) : (2*i)*(G.map f).eval b=(b+i)^W-(b-i)^W := by
    simpa using congrArg (fun u : K[X] => u.eval b) rel
  have rt : aeval a G=0 := by
    have e := eva a
    rw [roots,sub_self] at e
    exact (eval_map_algebraMap G a) ▸ (mul_eq_zero.mp e).resolve_left ui
  have gn : G≠0 := by
    intro zero
    have e := eva i
    simp only [zero,Polynomial.map_zero,eval_zero,mul_zero,sub_self,zero_pow (by omega : W≠0), sub_zero] at e
    apply pow_ne_zero W (show i+i≠0 by rwa [←two_mul])
    exact e.symm
  have ai : IsIntegral (ZMod 3) a := Algebra.IsIntegral.isIntegral a
  have ret := signed_return i a hi (pr.isUnit (by omega)).unit (pr.isUnit_unit (by omega)) (by simpa using label)
    (minpoly (ZMod 3) a).natDegree (finite_return a ai)
  rw [ord] at ret
  have ge := Nat.le_of_dvd (minpoly.natDegree_pos ai) ret
  have upper := degree_bound f i ui G W (by omega) rel
  have assoc := associated_of_dvd_of_natDegree_le (minpoly.dvd _ a rt) gn (by omega)
  exact assoc.irreducible_iff.mp (minpoly.irreducible ai)

end OMA.BooleLift

namespace OMA.BooleNine

open Polynomial

/-- The two orbits of exponents defining the period defect do not intersect. -/
theorem disjoint_orbit {K : Type*} [Field K] [NeZero (2:K)] (a : K) (p : ℕ) (odd : Odd p)
    (one : a^p=1) (j k : ℕ) : a^j≠ -a^k := by
  intro eq
  have r := congrArg (fun b : K => b^p) eq
  rw [odd.neg_pow] at r
  have h (i : ℕ) : (a^i)^p=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,one,one_pow]
  rw [h,h] at r
  have two : (2:K)=0 := by calc
    (2:K)=1+1 := by ring
    _ = (-1)+1 := congrArg (fun c : K => c+1) r
    _ = 0 := by ring
  exact NeZero.ne (2:K) two

/-- Exponent labels in the subgroup of order p occur exactly once in one period. -/
theorem labels_injective {K : Type*} [Field K] (a : Kˣ) (p : ℕ) (order : orderOf a = p)
    (j k : Fin p) (eq : a^(j:ℕ)=a^(k:ℕ)) : j=k := by
  have h := (pow_eq_pow_iff_modEq).mp eq
  rw [order] at h
  change (j:ℕ)%p=(k:ℕ)%p at h
  apply Fin.ext
  exact (Nat.mod_eq_of_lt j.isLt).symm.trans (h.trans (Nat.mod_eq_of_lt k.isLt))
/-- The signed doubling exponents have exact prime order in the Wagstaff modulus. -/
theorem negative_two_order (p W : ℕ) (prime : p.Prime) (odd : Odd p) (wide : 3<W)
    (prod : 2^p+1=3*W) : orderOf (-2:ZMod W)=p := by
  have annih : ((2^p+1:ℕ):ZMod W)=0 := by rw [prod,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  push_cast at annih
  have per : (-2:ZMod W)^p=1 := by rw [odd.neg_pow];exact neg_eq_of_add_eq_zero_left (by simpa [add_comm] using annih)
  have ne : (-2:ZMod W)≠1 := by
    intro h
    have zero : (3:ZMod W)=0 := by
      calc
        (3:ZMod W)=1-(-2) := by ring
        _=0 := by rw [h,sub_self]
    have dd := (CharP.cast_eq_zero_iff (ZMod W) W 3).mp zero
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) wide) dd
  exact (prime.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr per)).resolve_left
    (fun h => ne (orderOf_eq_one_iff.mp h))

/-- The antisymmetric coefficient sum stays nonzero modulo the prime cyclotomic polynomial. -/
theorem return_polynomial {K : Type*} [Field K] (W : ℕ) (prime : W.Prime) (A B : Finset ℕ)
    (sep : Disjoint A B) (existsA : A.Nonempty) (small : ∀ k∈A∪B, 0<k ∧ k<W) :
    ¬ cyclotomic W K ∣ ((∑ k∈A, (X:K[X])^k)-(∑ k∈B, (X:K[X])^k)) := by
  classical
  let sum := fun (V : Finset ℕ) => ∑ k∈V, (X:K[X])^k
  have co (V : Finset ℕ) (k : ℕ) : (sum V).coeff k = if k∈V then 1 else 0 := by
    simp [sum,finsetSum_coeff,coeff_X_pow]
  have ca (k : ℕ) (mem : k∈A) : 0<k ∧ k<W := small k (Finset.mem_union_left _ mem)
  have cb (k : ℕ) (mem : k∈B) : 0<k ∧ k<W := small k (Finset.mem_union_right _ mem)
  let E := sum A - sum B
  have c0 : E.coeff 0=0 := by
    have na : 0∉A := fun m => (Nat.lt_irrefl _) (ca _ m).1
    have nb : 0∉B := fun m => (Nat.lt_irrefl _) (cb _ m).1
    simp [E,coeff_sub,co,na,nb]
  have pos : E≠0 := by
    obtain ⟨k,mem⟩ := existsA
    have nb : k∉B := Finset.disjoint_left.mp sep mem
    intro z
    have e := congrArg (fun q : K[X] => q.coeff k) z
    simp [E,coeff_sub,co,mem,nb] at e
  have deg : E.natDegree≤W-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k big
    have na : k∉A := fun m => by have := (ca _ m).2;omega
    have nb : k∉B := fun m => by have := (cb _ m).2;omega
    simp [E,coeff_sub,co,na,nb]
  intro dvd
  change cyclotomic W K∣E at dvd
  obtain ⟨U,eq⟩ := dvd
  have un : U≠0 := by intro h; simp [h] at eq; exact pos eq
  have d : U.natDegree=0 := by
    rw [eq,natDegree_mul (cyclotomic_ne_zero _ _) un,natDegree_cyclotomic,Nat.totient_prime prime] at deg
    omega
  have ce := congrArg (fun q : K[X] => q.coeff 0) eq
  rw [c0,mul_coeff_zero,cyclotomic_coeff_zero _ prime.one_lt] at ce
  have u0 : U.coeff 0=0 := by simpa using ce.symm
  exact un ((eq_C_of_natDegree_eq_zero d).trans (by rw [u0,map_zero]))

/-- Over a monic Z/9 polynomial, multiplication by three detects the mod-three residue. -/
theorem monic_thickening (P E : (ZMod 9)[X]) (hm : P.Monic) :
    let f := ZMod.castHom (by decide : 3∣9) (ZMod 3)
    ¬ P.map f ∣ E.map f → 3*AdjoinRoot.mk P E≠0 := by
  let f := ZMod.castHom (by decide : 3∣9) (ZMod 3)
  change (¬ P.map f ∣ E.map f) → 3*AdjoinRoot.mk P E≠0
  intro residue h
  have scalar : (3:ZMod 9) • AdjoinRoot.mk P E=0 := by
    rw [Algebra.smul_def,show (algebraMap (ZMod 9) (AdjoinRoot P)) 3=3 from map_ofNat _ 3]; exact h
  have coord := congrArg (AdjoinRoot.modByMonicHom hm) scalar
  rw [map_smul,map_zero,AdjoinRoot.modByMonicHom_mk] at coord
  have first (j : ℕ) : (3:ZMod 9)*(E%ₘP).coeff j=0 := by
    have h := congrArg (fun A : (ZMod 9)[X] => A.coeff j) coord
    simpa [coeff_smul,smul_eq_mul] using h
  have detect : ∀ c : ZMod 9, 3*c=0 → f c=0 := by decide +kernel
  apply residue
  apply (modByMonic_eq_zero_iff_dvd (hm.map f)).mp
  rw [←map_modByMonic f hm]
  ext j;rw [coeff_map,coeff_zero];exact detect _ (first j)

/-- The projective return map is computed correctly to precision nine. -/
theorem step {R : Type*} [CommRing R] (nine : (9:R)=0) (u : Rˣ) (e : R) :
    let x := (u:R)*(1+3*e)
    let v := ((u⁻¹:Rˣ):R)^2*(1+3*(-2*e+(u:R)^2-((u⁻¹:Rˣ):R)^2))
    3*x^2+1=v*(x^2+3) := by
  let z := (u:R)
  let w := ((u⁻¹:Rˣ):R)
  have zw : z*w=1 := u.mul_inv
  have zz : z^2*w^2=1 := by rw [←mul_pow,zw,one_pow]
  have nil (a b : R) : (1+3*a)*(1+3*b)=1+3*(a+b) := by
    calc
      _ = 1+3*(a+b)+(9:R)*a*b := by ring
      _ = _ := by rw [nine]; ring
  have sm (a b : R) : 3*a*(1+3*b)=3*a := by
    calc
      _ = 3*a+(9:R)*a*b := by ring
      _ = _ := by rw [nine];ring
  have sq : (1+3*e)^2=1+3*(2*e) := by rw [pow_two,nil];ring
  have den : (z*(1+3*e))^2+3=z^2*(1+3*(2*e+w^2)) := by
    rw [mul_pow,sq]
    calc
      _ = z^2*(1+3*(2*e))+3*(z^2*w^2) := by rw [zz];ring
      _ = _ := by ring
  change 3*(z*(1+3*e))^2 + 1 = (w^2*(1+3*(-2*e+z^2-w^2)))*((z*(1+3*e))^2+3)
  rw [den,mul_pow,sq]
  calc
    _ = 1+3*z^2 := by rw [←mul_assoc,sm];ring
    _ = (z^2*w^2)*((1+3*(-2*e+z^2-w^2))*(1+3*(2*e+w^2))) := by rw [zz,nil];ring
    _ = _ := by ring

/-- One nonzero evaluation in a square-zero thickening excludes the ideal square. -/
theorem outside_square {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (J : Ideal R) (I : Ideal S) (sq : I^2=⊥) (images : ∀ a∈J, f a∈I)
    (g : R) (nonzero : f g≠0) : g∉J^2 := by
  intro hg
  have mem := Ideal.mem_map_of_mem f hg
  have le : J.map f ≤ I := Ideal.map_le_iff_le_comap.mpr images
  rw [Ideal.map_pow] at mem
  have m : f g ∈ I^2 := (pow_le_pow_left' le 2) mem
  rw [sq,Ideal.mem_bot] at m
  exact nonzero m

/-- Multiplying by 3 telescopes the additive precision-nine recurrence. -/
theorem accumulated_defect {R : Type*} [CommRing R] (nine : (9:R)=0) (e d : ℕ→R)
    (start : e 0=0) (step : ∀j,e (j+1)= -2*e j+d j) (p : ℕ) :
    3*e p=3*∑j∈Finset.range p,d j := by
  induction p with
  | zero => simp [start]
  | succ j ih =>
    rw [step,Finset.sum_range_succ]
    linear_combination ih - (e j) * nine

private theorem denominator_unit {R : Type*} [CommRing R] (nine : (9:R)=0) (z : Rˣ) (e : R) :
    IsUnit (((z:R)*(1+3*e))^2+3) := by
  let t := 2*e+3*e^2+((z⁻¹:Rˣ):R)^2
  have eq : ((z:R)*(1+3*e))^2+3=(z:R)^2*(1+3*t) := by
    have zz : (z:R)^2*((z⁻¹:Rˣ):R)^2=1 := by rw [←mul_pow,z.mul_inv,one_pow]
    dsimp [t]; linear_combination -3*zz
  rw [eq]
  refine (z.isUnit.pow _).mul (isUnit_iff_exists_inv.mpr ⟨1-3*t,?_⟩)
  linear_combination -(t^2)*nine

/-- The complete projective period is nontrivial if its computed first-order defect is nonzero. -/
theorem projective_return {R : Type*} [CommRing R] (nine : (9:R)=0)
    (z : ℕ → Rˣ) (e N D : ℕ → R) (initE : e 0=0) (initN : N 0=z 0) (initD : D 0=1)
    (zs : ∀ j, z (j+1)=(z j)⁻¹^2)
    (es : ∀ j, e (j+1)= -2*e j+(z j:R)^2-(((z j)⁻¹:Rˣ):R)^2)
    (ns : ∀ j, N (j+1)=3*(N j)^2+(D j)^2)
    (ds : ∀ j, D (j+1)=(N j)^2+3*(D j)^2)
    (p : ℕ) (period : z p=z 0) (defect : 3*e p≠0) : N p-(z 0:R)*D p≠0 := by
  let x := fun j : ℕ => (z j : R)*(1+3*e j)
  have inv (j : ℕ) : N j=x j*D j ∧ IsUnit (D j) := by
    induction j with
    | zero => simp [x,initE,initD,initN]
    | succ j ih =>
      have cross : 3*(x j)^2+1=x (j+1)*((x j)^2+3) := by
        simpa only [x,zs,es,Units.val_pow_eq_pow_val] using step nine (z j) (e j)
      have d : D (j+1)=((x j)^2+3)*(D j)^2 := by rw [ds,ih.1];ring
      refine ⟨?_,d ▸ (denominator_unit nine (z j) (e j)).mul (ih.2.pow 2)⟩
      rw [d,ns,ih.1]
      calc
        _ = (3*(x j)^2+1)*(D j)^2 := by ring
        _ = _ := by rw [cross];ring
  have ide := inv p
  rw [ide.1]
  dsimp [x]
  rw [period]
  have ex : (z 0:R)*(1+3*e p)*D p-(z 0:R)*D p=((z 0:R)*D p)*(3*e p) := by ring
  rw [ex]
  intro zero
  exact defect (((z 0).isUnit.mul ide.2).mul_right_eq_zero.mp zero)

/-- The actual signed-doubling orbit has nonzero defect in the cyclotomic thickening,
for every prime Wagstaff quotient greater than three. -/
theorem orbit_polynomial_nonzero (p W : ℕ) (pp : p.Prime) (odd : Odd p) (wp : W.Prime)
    (wide : 3<W) (prod : 2^p+1=3*W) :
    let a := (-2:ZMod W)
    let E := ∑ j∈Finset.range p, ((X:(ZMod 9)[X])^(-(a^j)).val - X^(a^j).val)
    3*AdjoinRoot.mk (cyclotomic W (ZMod 9)) E≠0 := by
  classical
  let : Fact W.Prime := ⟨wp⟩
  have wn : W≠0 := by omega
  let : NeZero W := ⟨wn⟩
  have two : (2:ZMod W)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<W))
    ((CharP.cast_eq_zero_iff (ZMod W) W 2).mp h)
  let : NeZero (2:ZMod W) := ⟨two⟩
  let a := (-2:ZMod W)
  let pos := fun j : ℕ => (a^j).val
  let neg := fun j : ℕ => (-(a^j)).val
  let A := (Finset.range p).image neg
  let B := (Finset.range p).image pos
  let f := ZMod.castHom (by decide : 3∣9) (ZMod 3)
  have ord : orderOf a=p := negative_two_order p W pp odd wide prod
  have per : a^p=1 := orderOf_dvd_iff_pow_eq_one.mp (ord ▸ dvd_refl _)
  have inj : Set.InjOn (fun j : ℕ => a^j) ↑(Finset.range p) := by
    intro j jm k km eq
    rw [Finset.coe_range,Set.mem_Iio] at jm km
    change a^j=a^k at eq
    have ofo : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,pp.pos,per⟩
    have e := ofo.pow_eq_pow_iff_modEq.mp eq
    rw [ord] at e
    change j%p=k%p at e
    simpa [Nat.mod_eq_of_lt jm,Nat.mod_eq_of_lt km] using e
  have ni : Set.InjOn neg ↑(Finset.range p) := by
    intro j jm k km e
    exact inj jm km (neg_inj.mp (ZMod.val_injective W e))
  have pi' : Set.InjOn pos ↑(Finset.range p) := by
    intro j jm k km e
    exact inj jm km (ZMod.val_injective W e)
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro t ta tb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ta
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp tb
    exact disjoint_orbit a p odd per k j (ZMod.val_injective W e)
  have ne : A.Nonempty := Finset.Nonempty.image (Finset.nonempty_range_iff.mpr pp.ne_zero) neg
  have small : ∀ t∈A∪B, 0<t ∧ t<W := by
    have an : a≠0 := neg_ne_zero.mpr two
    intro t mem
    rcases Finset.mem_union.mp mem with left | right
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp left
      exact ⟨(ZMod.val_pos.mpr (neg_ne_zero.mpr (pow_ne_zero _ an))),ZMod.val_lt _⟩
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp right
      exact ⟨ZMod.val_pos.mpr (pow_ne_zero _ an),ZMod.val_lt _⟩
  let E := ∑ j∈Finset.range p, ((X:(ZMod 9)[X])^(neg j)-X^(pos j))
  change 3*AdjoinRoot.mk (cyclotomic W (ZMod 9)) E≠0
  apply monic_thickening _ E (cyclotomic.monic W (ZMod 9))
  change ¬(cyclotomic W (ZMod 9)).map f ∣ E.map f
  rw [map_cyclotomic]
  have notdiv := return_polynomial (K:=ZMod 3) W wp A B sep ne small
  dsimp only [A,B] at notdiv
  rw [Finset.sum_image ni,Finset.sum_image pi'] at notdiv
  simpa only [E,Polynomial.map_sum,Polynomial.map_sub,Polynomial.map_pow,map_X,Finset.sum_sub_distrib] using notdiv

private theorem char_add {G : Type*} [CommGroup G] {W : ℕ} [NeZero W] (z : G) (power : z^W=1)
    (a b : ZMod W) : z^(a+b).val=z^a.val*z^b.val := by
  rw [←pow_add]
  apply pow_eq_pow_of_modEq _ power
  exact (ZMod.natCast_eq_natCast_iff _ _ W).mp (by simp)

private theorem char_neg {G : Type*} [CommGroup G] {W : ℕ} [NeZero W] (z : G) (power : z^W=1)
    (a : ZMod W) : z^(-a).val=(z^a.val)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one).mpr
  rw [←char_add z power,neg_add_cancel,ZMod.val_zero,pow_zero]

/-- At the universal cyclotomic root, the full period-p Cayley return is nonzero
modulo nine, for the actual projective numerator and denominator recurrence. -/
theorem cyclotomic_projective_return (p W : ℕ) (pp : p.Prime) (odd : Odd p) (wp : W.Prime)
    (wide : 3<W) (prod : 2^p+1=3*W) :
    let P := cyclotomic W (ZMod 9)
    let w := AdjoinRoot.root P
    ∀ (N D : ℕ→AdjoinRoot P), N 0=w → D 0=1 →
      (∀ j, N (j+1)=3*(N j)^2+(D j)^2) → (∀ j, D (j+1)=(N j)^2+3*(D j)^2) →
      N p-w*D p≠0 := by
  let P := cyclotomic W (ZMod 9)
  let R := AdjoinRoot P
  let w := AdjoinRoot.root P
  change ∀ (N D : ℕ→R), N 0=w → D 0=1 → _ → _ → _
  intro N D n0 d0 ns ds
  let : NeZero W := ⟨by omega⟩
  have wW : w^W=1 := by
    have eq := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one W (ZMod 9))
    simpa only [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] using eq
  have ofo : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨W,wp.pos,wW⟩
  let u := ofo.unit
  have uw : (u:R)=w := rfl
  have uW : u^W=1 := Units.ext (by simpa [uw] using wW)
  let a := (-2:ZMod W)
  let Z := fun j : ℕ => u^(a^j).val
  have z0 : Z 0=u := by
    have ov : (1:ZMod W).val=1 := ZMod.val_one_eq_one_mod W |>.trans (Nat.mod_eq_of_lt (by omega))
    simp [Z,ov]
  have zp : Z p=u := by
    have order : orderOf a=p := negative_two_order p W pp odd wide prod
    have ap : a^p=1 := orderOf_dvd_iff_pow_eq_one.mp (order ▸ dvd_refl _)
    dsimp [Z];rw [ap];simpa only [Z,pow_zero] using z0
  have zs (j : ℕ) : Z (j+1)=(Z j)⁻¹^2 := by
    dsimp only [Z]
    rw [pow_succ,show a^j*a= -(a^j+a^j) by dsimp [a];ring,char_neg u uW,char_add u uW,pow_two,mul_inv_rev]
  let e : ℕ→R := Nat.rec 0 (fun j v => -2*v+(Z j:R)^2-(((Z j)⁻¹:Rˣ):R)^2)
  let d := fun j : ℕ => (Z j:R)^2-(((Z j)⁻¹:Rˣ):R)^2
  let T := fun j : ℕ => (((Z j)⁻¹:Rˣ):R) - (Z j:R)
  have zt (j : ℕ) : d j=T (j+1) := by simp [d,T,zs j,Units.val_pow_eq_pow_val]
  have telesc (j : ℕ) : ∑ i∈Finset.range j,T (i+1) + T 0=(∑ i∈Finset.range j,T i)+T j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linear_combination ih
  have nine : (9:R)=0 := by
    have h := congrArg (AdjoinRoot.of P) (show (9:ZMod 9)=0 by decide)
    simpa only [map_ofNat,map_zero] using h
  have acc := accumulated_defect nine e d rfl (fun j => by dsimp [e,d];ring) p
  have same : (∑ j∈Finset.range p, d j)=∑ j∈Finset.range p,T j := by
    simp_rw [zt]
    apply add_right_cancel (b:=T 0)
    simpa only [T,z0,zp] using telesc p
  rw [same] at acc
  have pos := orbit_polynomial_nonzero p W pp odd wp wide prod
  change 3*AdjoinRoot.mk P (∑ j∈Finset.range p, ((X:(ZMod 9)[X])^(-(a^j)).val-X^(a^j).val))≠0 at pos
  simp only [map_sum,map_sub,map_pow,AdjoinRoot.mk_X] at pos
  have sums (j : ℕ) : w^(-(a^j)).val-w^(a^j).val=T j := by
    have neg := congrArg (fun h : Rˣ => (h:R)) (char_neg u uW (a^j))
    simp only [Units.val_pow_eq_pow_val,uw] at neg
    simp only [T,Z,Units.val_pow_eq_pow_val,uw,neg]
  change 3*(∑j∈Finset.range p,(w^(-(a^j)).val-w^(a^j).val))≠0 at pos
  simp_rw [sums] at pos
  rw [←acc] at pos
  have run := projective_return nine Z e N D rfl (by rw [z0,uw,n0]) d0 zs (fun j => rfl) ns ds p
    (zp.trans z0.symm) pos
  simpa only [z0,uw] using run

end OMA.BooleNine

namespace OMA.BooleNine

/-- Transfer a nonzero projective Cayley return to the original period polynomial. -/
theorem back_to_original {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (inj : Function.Injective f) (w : R) (x i : S) (ii : i^2=-1) (four : IsUnit (4:S))
    (den : IsUnit (x-i)) (init : x+i=f w*(x-i)) (p : ℕ)
    (N D : ℕ→R) (N0 : N 0=w) (D0 : D 0=1)
    (ns : ∀ j, N (j+1)=3*(N j)^2+(D j)^2) (ds : ∀ j, D (j+1)=(N j)^2+3*(D j)^2)
    (P Q : ℕ→S) (P0 : P 0=x) (Q0 : Q 0=1)
    (ps : ∀ j, P (j+1)=(P j)^2-(Q j)^2) (qs : ∀ j, Q (j+1)=P j*Q j)
    (res : N p-w*D p≠0) : P p-x*Q p≠0 := by
  let s : ℕ→Sˣ := Nat.rec den.unit (fun _ c => four.unit⁻¹*c^2)
  have ir (a b : S) :
      4*(a^2-b^2+i*(a*b))=3*(a+i*b)^2+(a-i*b)^2 ∧
      4*(a^2-b^2-i*(a*b))=(a+i*b)^2+3*(a-i*b)^2 := by
    constructor <;> linear_combination -4*(b^2)*ii
  have scale (j : ℕ) : (4:S)*(s (j+1)).val=(s j).val^2 := by
    change (4:S)*(four.unit⁻¹*(s j)^2:Sˣ).val=_
    rw [Units.val_mul,←mul_assoc,show (4:S)*four.unit⁻¹.val=1 from (congrArg (fun q : S => q*four.unit⁻¹.val) four.unit_spec.symm).trans four.unit.mul_inv,one_mul,Units.val_pow_eq_pow_val]
  have states (j : ℕ) : P j+i*Q j=(s j).val*f (N j) ∧ P j-i*Q j=(s j).val*f (D j) := by
    induction j with
    | zero =>
      change _=den.unit.val*f (N 0) ∧ _=den.unit.val*f (D 0)
      rw [P0,Q0,N0,D0,map_one,den.unit_spec,mul_one,mul_one,init,mul_comm];exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [ps,qs,ns,ds,map_add,map_add,map_mul,map_mul,map_pow,map_pow,map_ofNat]
      constructor
      · apply four.mul_right_inj.mp
        calc
          _ = 3*(P j+i*Q j)^2+(P j-i*Q j)^2 := (ir _ _).1
          _ = (s j).val^2*(3*(f (N j))^2+(f (D j))^2) := by rw [ih.1,ih.2];ring
          _ = _ := by rw [←scale];ring
      · apply four.mul_right_inj.mp
        calc
          _ = (P j+i*Q j)^2+3*(P j-i*Q j)^2 := (ir _ _).2
          _ = (s j).val^2*((f (N j))^2+3*(f (D j))^2) := by rw [ih.1,ih.2];ring
          _ = _ := by rw [←scale];ring
  intro eq
  have pe := sub_eq_zero.mp eq
  have cross : P p+i*Q p=f w*(P p-i*Q p) := by
    rw [pe]
    linear_combination Q p * init
  rw [(states p).1,(states p).2] at cross
  have canc : f (N p)=f w*f (D p) := (s p).isUnit.mul_right_inj.mp (by linear_combination cross)
  apply res
  apply inj
  rw [map_sub,map_mul,map_zero,canc,sub_self]
end OMA.BooleNine

namespace OMA.BooleNine
open Polynomial

private theorem root_sub_one_unit (W : ℕ) (wp : W.Prime) (wide : 3<W) :
    IsUnit (AdjoinRoot.root (cyclotomic W (ZMod 9))-1) := by
  let : Fact W.Prime := ⟨wp⟩
  let P := cyclotomic W (ZMod 9)
  have div := X_sub_C_dvd_sub_C_eval (p:=P) (a:=1)
  have m := map_dvd (AdjoinRoot.mk P) div
  rw [map_sub,map_sub,AdjoinRoot.mk_X,map_one,AdjoinRoot.mk_self] at m
  have pe : P.eval 1=(W:ZMod 9) := eval_one_cyclotomic_prime
  have nd : ¬3∣W := fun hd => (by omega : 3≠W) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three wp).mp hd)
  have cp : W.Coprime 9 := by
    change W.Coprime (3^2)
    exact (Nat.Coprime.pow_right 2 ((Nat.prime_three.coprime_iff_not_dvd.mpr nd).symm))
  have unit := (ZMod.isUnit_iff_coprime W 9).mpr cp
  rw [pe,AdjoinRoot.mk_C,zero_sub] at m
  exact isUnit_of_dvd_unit m ((unit.map (AdjoinRoot.of P)).neg)

/-- A simultaneous mod-nine evaluation witness in the original X coordinate.
The defining norm-pair recurrence has nonzero return at the chosen lifted point. -/
theorem original_evaluation_witness (p W : ℕ) (pp : p.Prime) (odd : Odd p) (wp : W.Prime)
    (wide : 3<W) (prod : 2^p+1=3*W) :
    let R := AdjoinRoot (cyclotomic W (ZMod 9))
    let S := QuadraticAlgebra R (-1) 0
    ∃ (x i w : S), (9:S)=0 ∧ i^2=-1 ∧ IsUnit (2*i) ∧
      x+i=w*(x-i) ∧ w^W=1 ∧
      let ORB := (fun q : ℤ[X]×ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[p] (X,1)
      (ORB.1-X*ORB.2).eval₂ (Int.castRingHom S) x≠0 := by
  let P := cyclotomic W (ZMod 9)
  let R := AdjoinRoot P
  let S := QuadraticAlgebra R (-1) 0
  let f := algebraMap R S
  let w := AdjoinRoot.root P
  let i : S := QuadraticAlgebra.omega
  have ii : i^2=-1 := by
    simpa only [i,pow_two,map_neg,map_one,map_zero,zero_mul,add_zero] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (R:=R) (a:=(-1:R)) (b:=(0:R)))
  have unitI : IsUnit i := isUnit_iff_exists_inv.mpr ⟨-i,by rw [mul_neg,←pow_two,ii,neg_neg]⟩
  let h := f.comp (AdjoinRoot.of P)
  have nine : (9:S)=0 := by
    have e := congrArg h (show (9:ZMod 9)=0 by decide)
    simpa only [map_ofNat,map_zero] using e
  have tw : IsUnit (2:S) := by simpa only [Nat.cast_ofNat,map_ofNat] using
    ((ZMod.isUnit_iff_coprime 2 9).mpr (by decide)).map h
  have four : IsUnit (4:S) := by simpa only [Nat.cast_ofNat,map_ofNat] using
    ((ZMod.isUnit_iff_coprime 4 9).mpr (by decide)).map h
  have denW : IsUnit (f w-1) := by simpa only [map_sub,map_one] using (root_sub_one_unit W wp wide).map f
  let inv := denW.unit⁻¹.val
  have cancel : (f w-1)*inv=1 := (congrArg (fun t : S => t*inv) denW.unit_spec.symm).trans denW.unit.mul_inv
  let x := i*(f w+1)*inv
  have xval : x*(f w-1)=i*(f w+1) := by
    dsimp only [x];linear_combination (i*(f w+1))*cancel
  have e : x+i=f w*(x-i) := by linear_combination -xval
  have u : IsUnit (x-i) := by
    have mul : (x-i)*(f w-1)=2*i := by linear_combination xval
    exact isUnit_of_dvd_unit (show x-i ∣ 2*i from ⟨_,mul.symm⟩) (tw.mul unitI)
  have rootW : w^W=1 := by
    have eq := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one W (ZMod 9))
    simpa only [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] using eq
  have fW : (f w)^W=1 := by rw [←map_pow,rootW,map_one]
  refine ⟨x,i,f w,nine,ii,tw.mul unitI,e,fW,?_⟩
  let cay := fun q : R×R => (3*q.1^2+q.2^2,q.1^2+3*q.2^2)
  let U := fun n : ℕ => cay^[n] (w,1)
  let orb := fun q : ℤ[X]×ℤ[X] => (q.1^2-q.2^2,q.1*q.2)
  let V := fun n : ℕ => orb^[n] (X,1)
  let value := eval₂RingHom (Int.castRingHom S) x
  have vs (n : ℕ) : V (n+1)=orb (V n) := Function.iterate_succ_apply' _ _ _
  have us (n : ℕ) : U (n+1)=cay (U n) := Function.iterate_succ_apply' _ _ _
  have ns (j : ℕ) : (U (j+1)).1=3*(U j).1^2+(U j).2^2 := congrArg Prod.fst (us j)
  have ds (j : ℕ) : (U (j+1)).2=(U j).1^2+3*(U j).2^2 := congrArg Prod.snd (us j)
  have s₁ (j : ℕ) : value (V (j+1)).1=(value (V j).1)^2-(value (V j).2)^2 := by rw [vs];simp [orb]
  have s₂ (j : ℕ) : value (V (j+1)).2=value (V j).1*value (V j).2 := by rw [vs];simp [orb]
  have valX : value X=x := by simp [value]
  have val1 : value 1=1 := map_one _
  have m := cyclotomic_projective_return p W pp odd wp wide prod (fun j => (U j).1) (fun j => (U j).2)
    rfl rfl ns ds
  have final := back_to_original f QuadraticAlgebra.algebraMap_injective w x i ii four u e p
    (fun j => (U j).1) (fun j => (U j).2) rfl rfl ns ds
    (fun j => value (V j).1) (fun j => value (V j).2) valX val1 s₁ s₂ m
  change value ((V p).1-X*(V p).2)≠0
  simpa only [map_sub,map_mul,valX] using final
end OMA.BooleNine

namespace OMA.BooleNine
open Polynomial

noncomputable def imaginary (W : ℕ) : ℤ[X] :=
  ((fun q : ℤ[X]×ℤ[X] => (X*q.1-q.2,q.1+X*q.2))^[W] (1,0)).2

theorem imaginary_identity {S : Type*} [CommRing S] (i : S) (hi : i^2=-1) (W : ℕ) :
    C (2*i)*(imaginary W).map (Int.castRingHom S)=(X+C i)^W-(X-C i)^W := by
  let f := Int.castRingHom S
  let T := fun q : ℤ[X]×ℤ[X] => (X*q.1-q.2,q.1+X*q.2)
  let Q := fun n : ℕ => T^[n] (1,0)
  have step (n : ℕ) : Q (n+1)=T (Q n) := Function.iterate_succ_apply' T n _
  have sq : (C i)^2=(-1:S[X]) := by rw [←map_pow,hi,map_neg,map_one]
  have P (n : ℕ) :
      (X+C i)^n=(Q n).1.map f + C i*(Q n).2.map f ∧
      (X-C i)^n=(Q n).1.map f - C i*(Q n).2.map f := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [pow_succ,pow_succ,ih.1,ih.2,step]
      simp only [T,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,map_X]
      generalize (Q n).1.map f=a
      generalize (Q n).2.map f=b
      constructor <;> linear_combination b*sq
  change C (2*i)*(Q W).2.map f=_
  rw [(P W).1,(P W).2,map_mul,show C (2:S)=(2:S[X]) by rw [show (2:S)=1+1 by ring,map_add,map_one];ring]
  ring

theorem imaginary_vanish {S : Type*} [CommRing S] (x i w : S) (ii : i^2=-1)
    (unit : IsUnit (2*i)) (cross : x+i=w*(x-i)) (W : ℕ) (pw : w^W=1) :
    (imaginary W).eval₂ (Int.castRingHom S) x=0 := by
  have h := congrArg (fun t : S[X] => t.eval x) (imaginary_identity i ii W)
  simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_add,eval_X,eval_map,cross,mul_pow,pw,one_mul,sub_self] at h
  exact unit.mul_right_eq_zero.mp h

theorem integral_cube (k W : ℕ) (he : 2^(2*k+1)+1=3*W) :
    let q := (fun q : ℤ[X]×ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    let red := Int.castRingHom (ZMod 3)
    (q.1-X*q.2).map red = -((imaginary W).map red)^3 := by
  let K := AlgebraicClosure (ZMod 3)
  let f := algebraMap (ZMod 3) K
  obtain ⟨i,ii⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (by decide : 0<2)
  let n := 2*k+1
  let qi := (fun q : ℤ[X]×ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  let qe := (fun q : K[X]×K[X] => (q.1^2-q.2^2,q.1*q.2))^[n] (X,1)
  let red := Int.castRingHom (ZMod 3)
  have hc := OMA.BooleLift.cayley_cube i ii k W he
  change C (2*i)*(qe.1-X*qe.2)=_ at hc
  rw [←imaginary_identity i ii W] at hc
  have iz : i≠0 := by intro e; simp [e] at ii
  have tw : (2:K)≠0 := fun h => (by decide : ¬3∣2) ((CharP.cast_eq_zero_iff K 3 2).mp h)
  have cn : (C (2*i) : K[X])≠0 := C_ne_zero.mpr (mul_ne_zero tw iz)
  have sq : (C (2*i):K[X])^2=-1 := by
    have h3 : (3:K)=0 := CharP.cast_eq_zero _ 3
    have h4 : (2:K)^2=1 := by calc
      (2:K)^2 = (3:K)+1 := by ring
      _ = 1 := by rw [h3]; simp
    rw [←map_pow,mul_pow,h4,ii,one_mul,map_neg,map_one]
  have L : qe.1-X*qe.2= -((imaginary W).map (Int.castRingHom K))^3 := by
    apply mul_left_cancel₀ cn
    rw [hc,mul_pow,show (C (2*i):K[X])^3=C (2*i)*(C (2*i):K[X])^2 by ring,sq];ring
  obtain ⟨h,j⟩ := OMA.BooleLift.original_base_change (Int.castRingHom K) n
  change qi.1.map (Int.castRingHom K)=qe.1 at h
  change qi.2.map (Int.castRingHom K)=qe.2 at j
  change (qi.1-X*qi.2).map red = -((imaginary W).map red)^3
  apply Polynomial.map_injective f f.injective
  have fs : f.comp red=Int.castRingHom K := Subsingleton.elim _ _
  rw [Polynomial.map_neg,Polynomial.map_pow,Polynomial.map_map,Polynomial.map_map,fs,
    Polynomial.map_sub,Polynomial.map_mul,map_X,h,j,L]

end OMA.BooleNine

namespace OMA.BooleNine
open Polynomial

theorem divisible_at_lift {S : Type*} [CommRing S] (x : S) (A B : ℤ[X])
    (vanish : B.eval₂ (Int.castRingHom S) x=0)
    (div : B.map (Int.castRingHom (ZMod 3)) ∣ A.map (Int.castRingHom (ZMod 3))) :
    (3:S) ∣ A.eval₂ (Int.castRingHom S) x := by
  let red := Int.castRingHom (ZMod 3)
  have onto : Function.Surjective red := by
    intro z
    refine ⟨(z.val:ℤ),?_⟩
    change (((z.val:ℕ):ℤ):ZMod 3)=z
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨v,eq⟩ := div
  obtain ⟨V,ev⟩ := Polynomial.map_surjective red onto v
  have zero : (A-B*V).map red=0 := by rw [Polynomial.map_sub,Polynomial.map_mul,ev];exact sub_eq_zero.mpr eq
  have divides : C (3:ℤ)∣A-B*V := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    have e := congrArg (fun P : (ZMod 3)[X] => P.coeff j) zero
    simp only [coeff_map,coeff_zero] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp e
  let val := eval₂RingHom (Int.castRingHom S) x
  have atX := map_dvd val divides
  change val (C 3) ∣ val (A-B*V) at atX
  rw [map_sub,map_mul,show val B=0 from vanish,zero_mul,sub_zero] at atX
  have c : val (C 3)=3 := by simp [val]
  exact c ▸ atX

theorem original_outside_square {S : Type*} [CommRing S] (nine : (9:S)=0)
    (x : S) (B F : ℤ[X]) (G : (ZMod 3)[X])
    (bn : B.eval₂ (Int.castRingHom S) x=0) (fn : F.eval₂ (Int.castRingHom S) x≠0)
    (bg : B.map (Int.castRingHom (ZMod 3))∣G) :
    F∉(Ideal.comap (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) (Ideal.span {G}))^2 := by
  let I : Ideal S := Ideal.span {3}
  have sq : I^2=⊥ := by
    dsimp only [I];rw [Ideal.span_singleton_pow,show (3:S)^2=9 by ring,nine,Ideal.span_singleton_zero]
  apply outside_square (eval₂RingHom (Int.castRingHom S) x) _ I sq _ F fn
  intro A mem
  apply Ideal.mem_span_singleton.mpr
  exact divisible_at_lift x A B bn (bg.trans (Ideal.mem_span_singleton.mp mem))
end OMA.BooleNine

namespace OMA.BooleNine
open Polynomial

/-- For prime W the residual nonmembership holds without the primitive -3 hypothesis. -/
theorem residue_prime_regular (p : ℕ) (pp : p.Prime) (gt : 3<p) :
    let W := (2^p+1)/3
    W.Prime →
    let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[p] (X,1)
    let F := q.1-X*q.2
    ∀ G : (ZMod 3)[X], F.map (Int.castRingHom (ZMod 3)) ∣ G^3 →
      F ∉ (Ideal.comap (Polynomial.mapRingHom (Int.castRingHom (ZMod 3))) (Ideal.span {G}))^2 := by
  intro W wp q F G primary
  have odd := pp.odd_of_ne_two (by omega)
  obtain ⟨k,pk⟩ := odd
  have pe : p=2*k+1 := by omega
  have rem (j : ℕ) : 4^j%3=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  have div3 : (2^p+1)%3=0 := by
    rw [pe,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_mod,Nat.mul_mod,rem]
  have he : 2^p+1=3*W := by dsimp [W];omega
  have high : 16≤2^p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤p)
  have wide : 3<W := by omega
  obtain ⟨x,i,w,nine,ii,unit,cross,per,fn⟩ := original_evaluation_witness p W pp
    (pp.odd_of_ne_two (by omega)) wp wide he
  have bn := imaginary_vanish x i w ii unit cross W per
  have cube : F.map (Int.castRingHom (ZMod 3))= -((imaginary W).map (Int.castRingHom (ZMod 3)))^3 := by
    dsimp only [F,q];rw [pe]
    exact integral_cube k W (pe ▸ he)
  have cp : ((imaginary W).map (Int.castRingHom (ZMod 3)))^3∣G^3 := by
    rwa [cube,neg_dvd] at primary
  exact original_outside_square nine x (imaginary W) F G bn fn
    ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3≠0)).mp cp)

end OMA.BooleNine

namespace OMA.BooleNine
open Polynomial

/-- Rational irreducibility of the actual prime-period polynomial in the Wagstaff case. -/
theorem irreducible_criterion (p : ℕ) (prime : p.Prime) (gt : 3<p) :
    let W := (2^p+1)/3
    W.Prime → orderOf (-3:ZMod W)=W-1 → Irreducible (OMA.S_mo_503833.g p) := by
  intro W wp order
  have high : 16≤2^p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤p)
  have wide : 3<W := by dsimp [W];omega
  have ndiv : ¬3∣W := fun hd => (by omega : 3≠W) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three wp).mp hd)
  obtain ⟨i,G,ii,ir,rel⟩ := OMA.BooleLift.orbit_irreducible W (by omega) ndiv order
  obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
  have pe : p=2*k+1 := by omega
  have rem (j : ℕ) : 4^j%3=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  have div3 : (2^p+1)%3=0 := by
    rw [pe,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide,Nat.add_mod,Nat.mul_mod,rem]
  have he : 2^(2*k+1)+1=3*W := by rw [←pe];dsimp [W];omega
  let q := (fun q : ℤ[X] × ℤ[X] => (q.1^2-q.2^2,q.1*q.2))^[p] (X,1)
  let F := q.1-X*q.2
  let red := Int.castRingHom (ZMod 3)
  have primary : F.map red ∣ G^3 := by
    dsimp only [F,q,red];rw [pe]
    exact OMA.BooleLift.cayley_primary _ k W he i ii G rel
  have once := residue_prime_regular p prime gt wp G primary
  have prim : F.IsPrimitive := by
    simpa only [show p-2+2=p by omega] using OMA.BooleLift.period_primitive (p-2)
  have ld := OMA.BooleLift.period_leading_data (p-1)
  have ep : p-1+1=p := by omega
  simp only [ep,←Nat.cast_add_one] at ld
  change _ ∧ _ ∧ _ ∧ _ ∧ F.natDegree=2^p-2 ∧ F.leadingCoeff= -(p:ℤ) at ld
  have dp : 0<F.natDegree := by rw [ld.2.2.2.2.1];omega
  have lead : red F.leadingCoeff≠0 := by
    rw [ld.2.2.2.2.2,map_neg,neg_ne_zero]
    exact fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
        ((CharP.cast_eq_zero_iff (ZMod 3) 3 p).mp h))
  rw [←OMA.BooleLift.period_original p]
  exact OMA.BooleLift.irreducible_outside_square red F prim dp lead G ir 3 primary once

end OMA.BooleNine
