import OMAReductions.R_mo_503833_R2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Irreducibility of the characteristic-three Cayley polynomial

The proof works for any W>1 coprime to 3 for which -3 has order W-1.
The imaginary-coordinate recurrence first descends the normalized polynomial
to F3. A primitive W-th root corresponds to a Cayley point whose Frobenius
return forces a power of -3 to be 1 modulo W. Thus its minimal polynomial
has degree at least W-1. Cancellation of the leading terms bounds the degree
of the descended polynomial by W-1, identifying its unique irreducible factor.

Uses: #876194 (characteristic-three conjugacy, @zhoubobby), #1678036.
Source: https://github.com/KishanBagaria/open-math-agents/blob/cf1cada8c70e4756c0137f73f3679f8bad774595/research/mo-503833/PrecisionNine.md
-/

namespace OMA.BooleOrbit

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

end OMA.BooleOrbit

theorem OMA.solution : OMA.R_mo_503833_R2.H1 := by
  intro p _ gt W prime ord
  have h : 16≤2^p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4≤p)
  have wide : 3<W := by dsimp [W];omega
  exact OMA.BooleOrbit.orbit_irreducible W (by omega)
    (fun hd => (by omega : 3≠W) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd)) ord
