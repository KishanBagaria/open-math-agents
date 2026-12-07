import OMAReductions.R_mo_503833_R2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Even
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Ring.Units
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The precision-nine obstruction for prime-period polynomials of the Boole map

This file proves the exact second hypothesis of reduction R2. Its stronger
theorem removes both the hypothesis that -3 is primitive and the irreducibility
assumption on the possible residue factor G. The original integer period
polynomial is evaluated in a quadratic algebra over the ring obtained by
adjoining a cyclotomic root to Z/9. Its projective Cayley return has nonzero
first-order defect. The lifted integral Cayley polynomial vanishes at the
same point, showing that the square of the residue ideal evaluates to zero.

Uses: #876194 (the characteristic-three conjugacy, @zhoubobby), #1678036.
Source: https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md
-/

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

end OMA.BooleLift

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

theorem OMA.solution : OMA.R_mo_503833_R2.H2 := by
  intro p pp gt W wp _ q F G _ primary
  exact OMA.BooleNine.residue_prime_regular p pp gt wp G primary
