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

/-!
# A nonzero prime-period return of the Cayley map at precision nine

For W=(2^p+1)/3 prime and p>3 prime, the Cayley recurrence started at the
universal cyclotomic root in (Z/9)[z]/Phi_W does not return projectively
after p steps. The proof computes the first-order defect and certifies its
nonzero image using the disjoint signed-doubling orbits. No assumption on
the order of -3 is required.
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
