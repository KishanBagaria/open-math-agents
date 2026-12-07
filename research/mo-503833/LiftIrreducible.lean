import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

namespace OMA.BooleLift
open Polynomial

/-- A primitive integral polynomial whose reduction has a single prime factor
is irreducible if the value at one lift is divisible by the uniformizer only once. -/
theorem irreducible_from_one_lift {K S : Type*} [Field K] [CommRing S]
    (reduce : ℤ →+* K) (lift : ℤ[X] →+* S) (π : S)
    (F : ℤ[X]) (hF : F.IsPrimitive) (deg : 0<F.natDegree) (lead : reduce F.leadingCoeff≠0)
    (G : K[X]) (prime : Irreducible G) (s : ℕ) (primary : F.map reduce ∣ G^s)
    (detect : ∀ A : ℤ[X], G ∣ A.map reduce → π ∣ lift A)
    (once : ¬π^2 ∣ lift F) : Irreducible (F.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hF).mp
  refine ⟨not_isUnit_of_natDegree_pos _ deg,?_⟩
  intro A B eq
  by_contra! forbidden
  have hne : reduce A.leadingCoeff * reduce B.leadingCoeff ≠ 0 := by
    rwa [eq,leadingCoeff_mul,map_mul] at lead
  have forFactor (U : ℤ[X]) (hd : U∣F) (hu : ¬IsUnit U) (hl : reduce U.leadingCoeff≠0) : π ∣ lift U := by
    have hpos : 0<U.natDegree := by
      by_contra! hd0
      have ee := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd0)
      have hcu : IsUnit (U.coeff 0) := hF _ (ee ▸ hd)
      exact hu (ee ▸ hcu.map C)
    have hdu : U.map reduce ∣ G^s := (map_dvd reduce hd).trans primary
    obtain ⟨i,_,assoc⟩ := (dvd_prime_pow prime.prime s).mp hdu
    apply detect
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
  simpa [eq,pow_two] using mul_dvd_mul a b

end OMA.BooleLift
