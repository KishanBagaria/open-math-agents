import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative

/-! The definition of centralTrinomial is verbatim from project statement mo-491563.
The digit factorization is due to Deutsch and Sagan. -/
open scoped BigOperators

namespace OMA.S_mo_491563

/-- The coefficient of X ^ n in (X ^ 2 + X + 1) ^ n. -/
def centralTrinomial (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * (2 * k).choose k

end OMA.S_mo_491563

namespace OMA.Trinomial
open Finset Polynomial
open OMA.S_mo_491563

theorem central_as_coeff (R : Type) [CommRing R] (n : ℕ) :
    ((X^2 + X + 1 : R[X])^n).coeff n = (centralTrinomial n : R) := by
  classical
  rw [show (X^2 + X + 1 : R[X]) = (X^2+1)+X by ring, add_pow,
    ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, ← C_eq_natCast, coeff_mul_C]
  have term (j : ℕ) (hj : j ∈ range (n+1)) :
      (((X^2+1 : R[X])^j * X^(n-j)).coeff n) =
        if 2 ∣ j then (j.choose (j/2) : R) else 0 := by
    have h := mem_range.mp hj
    rw [coeff_mul_X_pow', if_pos (by omega), show n-(n-j)=j by omega]
    rw [show (X^2+1 : R[X])^j = expand R 2 ((X+1)^j) by simp,
      coeff_expand (by decide : 0 < 2), coeff_X_add_one_pow]
  unfold centralTrinomial
  push_cast
  calc
    _ = ∑ j ∈ range (n+1), if 2∣j then (j.choose (j/2):R)*(n.choose j:R) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [term j hj]
      split <;> simp
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun j _ => j/2) (fun i _ => 2*i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter,mem_range] at *
        omega
      · intro i hi
        simp only [mem_filter,mem_range] at *
        exact ⟨by omega, dvd_mul_right _ _⟩
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        omega
      · intro i _
        omega
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        rw [show 2*(j/2)=j by omega, mul_comm]

theorem lucas_step {p : ℕ} (hp : p.Prime) (n r : ℕ) (hr : r < p) :
    (centralTrinomial (p*n+r) : ZMod p) =
      (centralTrinomial r : ZMod p) * (centralTrinomial n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^2+X+1
  have hF : F^p=expand (ZMod p) p F := by
    simp only [F, add_pow_char, map_add, map_pow, expand_X, map_one, one_pow]
    ring
  have deg : F.natDegree ≤ 2 := by
    change (X^2+X+1 : (ZMod p)[X]).natDegree ≤ 2
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have dg : (F^r).natDegree ≤ 2*r :=
    (natDegree_pow_le.trans (Nat.mul_le_mul_left r deg)).trans_eq (Nat.mul_comm r 2)
  rw [←central_as_coeff, ←central_as_coeff, ←central_as_coeff]
  change (F^(p*n+r)).coeff _ = (F^r).coeff r * (F^n).coeff n
  rw [pow_add,pow_mul,hF,←map_pow,coeff_mul]
  rw [sum_eq_single (p*n,r), coeff_expand_mul' hp.pos, mul_comm]
  · intro ab hab hne
    obtain ⟨s,t⟩ := ab
    simp only [mem_antidiagonal] at hab
    by_cases bound : t ≤ 2*r
    · rw [coeff_expand hp.pos]
      split_ifs with h
      · obtain ⟨j,rfl⟩ := h
        have eq : j=n := by
          rcases lt_trichotomy j n with h|h|h
          · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at hh
            omega
          · exact h
          · have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_succ] at hh
            omega
        subst j
        have : t=r := by omega
        exact False.elim (hne (by simp [this]))
      · rw [zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (F^r).natDegree<t),mul_zero]
  · simp

theorem digit_product {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (centralTrinomial n : ZMod p) =
      ((p.digits n).map (fun r => (centralTrinomial r : ZMod p))).prod := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; simp [centralTrinomial]
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn,List.map_cons,List.prod_cons,
      ← ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)]
    have z := lucas_step hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
    simpa only [Nat.div_add_mod] using z

/-- The digit product of a perfect power is an e-th power in every residue
field; for units the group order makes this an explicit computation. -/
theorem power_test {n b e p : ℕ} (hp : p.Prime) (eqn : centralTrinomial n=b^e) :
    let z := ((p.digits n).map (fun r => (centralTrinomial r : ZMod p))).prod
    z=0 ∨ z^((p-1)/(e.gcd (p-1)))=1 := by
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [←digit_product hp, eqn, Nat.cast_pow]
  by_cases h : (b:ZMod p)^e=0
  · exact Or.inl h
  right
  by_cases he : e=0
  · simp [he]
  have hb : (b:ZMod p)≠0 := fun hz => h (by rw [hz,zero_pow he])
  let g := e.gcd (p-1)
  have h1 : g*(e/g)=e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*((p-1)/g)=p-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have mul : e*((p-1)/g)=(p-1)*(e/g) := by
    calc e*((p-1)/g) = (g*(e/g))*((p-1)/g) := congrArg (·*((p-1)/g)) h1.symm
         _ = (g*((p-1)/g))*(e/g) := by ring
         _ = _ := by rw [h2]
  rw [←pow_mul,mul,pow_mul,ZMod.pow_card_sub_one_eq_one hb,one_pow]

#print axioms lucas_step
#print axioms digit_product
#print axioms power_test
end OMA.Trinomial
namespace OMA.Trinomial
open Polynomial OMA.S_mo_491563
private noncomputable abbrev F : ℤ[X] := X^2+X+1

private theorem symmetric (n : ℕ) : reflect (2*n) (F^n)=F^n := by
  have deg : F.natDegree≤2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (by simp))) (by simp))
  have base : reflect 2 F=F := by
    have xx : reflect 2 (X:ℤ[X])=X := by simpa using (reflect_monomial 2 1 (R:=ℤ))
    simp only [F,reflect_add,reflect_monomial,xx,reflect_one]
    rw [revAt_le (le_refl 2)]; simp; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,reflect_mul _ _ (natDegree_pow_le.trans ((Nat.mul_le_mul_left n deg).trans_eq (Nat.mul_comm n 2))) deg, ih,base]

private theorem neighbor (n : ℕ) :
    (F^(n+1)).coeff (n+2)=(F^(n+1)).coeff n := by
  have h := congrArg (fun f : ℤ[X] => f.coeff (n+2)) (symmetric (n+1))
  simpa [revAt_le (show n+2≤2*(n+1) by omega),show 2*(n+1)-(n+2)=n by omega] using h.symm

private theorem step (n : ℕ) :
    (centralTrinomial (n+1):ℤ)=(centralTrinomial n:ℤ)+2*(F^n).coeff (n+1) := by
  cases n with
  | zero => simp [centralTrinomial,coeff_one]
  | succ n =>
    rw [←central_as_coeff,←central_as_coeff]
    change (F^(n+1+1)).coeff _=(F^(n+1)).coeff _+_
    rw [pow_succ (n:=n+1)]
    conv_lhs => arg 1; arg 2; change X^2+X+1
    simp only [mul_add,mul_one,coeff_add,coeff_mul_X_pow,coeff_mul_X]
    rw [neighbor n]
    ring

/-- The exact integer recurrence used to verify the one-digit values. -/
theorem trinomial_recurrence (n : ℕ) :
    (n+2:ℤ)*(centralTrinomial (n+2):ℤ)=
    (2*n+3:ℤ)*(centralTrinomial (n+1):ℤ)+3*(n+1)*(centralTrinomial n:ℤ) := by
  have dd := congrArg (fun f : ℤ[X] => f.coeff (n+1)) (derivative_pow_succ F n)
  have deriv : derivative F=2*X+1 := by simp [F]
  simp only [coeff_derivative,deriv, mul_add,mul_one] at dd
  rw [show C ((n:ℤ)+1)*F^n*(2*X) = C (2*((n:ℤ)+1))*(F^n*X) by simp;ring] at dd
  simp only [coeff_add,coeff_C_mul,coeff_mul_X] at dd
  have center : (F^n).coeff n=(centralTrinomial n:ℤ) := central_as_coeff ℤ n
  rw [center] at dd
  have s := step n
  rw [step (n+1)]
  push_cast at *
  linear_combination 2*dd-(n+1:ℤ)*s

#print axioms trinomial_recurrence
end OMA.Trinomial
