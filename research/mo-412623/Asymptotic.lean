import Growth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.NormNum

namespace OMA.RecamanGrowth
open OMA.S_mo_412623 Filter
open scoped Topology

private theorem exp_wins (L C : ℕ) (cp : 0<C) :
    ∃ K : ℕ, ∀ k≥K, C*k^L < 10^k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt L (by norm_num : (1:ℝ)<10)
  have c : 0 < 1/(C:ℝ) := by positivity
  have e := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds c))
  obtain ⟨K,hh⟩ := e
  refine ⟨K,fun k hk => ?_⟩
  have h1 := hh k hk
  change (k:ℝ)^L / 10^k < 1/(C:ℝ) at h1
  have cmp := (div_lt_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<10) k)
    (show 0<(C:ℝ) by exact_mod_cast cp)).1 h1
  have h2 : (C:ℝ)*(k:ℝ)^L < 10^k := by linarith
  exact_mod_cast h2

/-- All sufficiently large prime seeds of Recamán's exact map start with L
multiplications and each of these L steps strictly increases the seed. -/
theorem all_large_prime_runs (L : ℕ) : ∃ X : ℕ, ∀ p≥X, p.Prime →
    ∀ i<L, step^[i+1] p = step^[i] p * digits (step^[i] p) ∧ step^[i] p < step^[i+1] p := by
  by_cases zero : L=0
  · subst L; exact ⟨0,by omega⟩
  have lp : 0<L := by omega
  obtain ⟨K,cut⟩ := exp_wins L (10*(2*L)^L) (by positivity)
  refine ⟨10^(10^(K+10)),fun p lower prime => ?_⟩
  let D := digits p
  let m := digits D
  have Dhuge : 10^(K+10)<D := (Nat.lt_digits_length_iff (by decide : 1<10) p).2 lower
  have mhuge : K+10<m := (Nat.lt_digits_length_iff (by decide : 1<10) D).2 Dhuge.le
  have smallD : 10≤D := by
    have q := Nat.pow_le_pow_right (by decide : 0<10) (show 1≤K+10 by omega)
    omega
  have floorD := (Nat.lt_digits_length_iff (by decide : 1<10) D).1 (show m-1<m by omega)
  have floorp := (Nat.lt_digits_length_iff (by decide : 1<10) p).1 (show D-1<D by omega)
  have ceilD : D<10^m := Nat.lt_base_pow_length_digits (m:=D) (by decide : 1<10)
  have h1 := cut m (by omega)
  have hh : L*(m+1) ≤ (2*L)*m := by nlinarith [Nat.mul_le_mul_left L (show 1≤m by omega)]
  have h2 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hh L)
  rw [mul_pow (2*L) m] at h2
  have h3 : 10^m ≤ 10*D := by
    calc
      10^m = 10^(m-1)*10 := by conv_lhs => rw [show m=(m-1)+1 by omega,pow_succ]
      _ ≤ _ := by nlinarith only [floorD]
  have small : (L*(m+1))^L < D := by nlinarith only [h1,h2,h3]
  have pos : 0<L*(m+1) := by positivity
  have sp := Nat.pow_le_pow_right pos (show 1≤L by omega)
  rw [pow_one] at sp
  have large2 (a : ℕ) : 2*(a+3)<10^(a+2) := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show a+1+2=(a+2)+1 by omega,pow_succ]
      omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3≤D by omega)
  have pd : 2*D<p := by
    have e : D-1=a+2 := by omega
    rw [e] at floorp
    have w := large2 a
    omega
  apply prime_multiplication_run (h:=m+1) prime smallD _ _ pos small
  · change D+L*(m+1) ≤ 10^(m+1)
    rw [pow_succ]
    omega
  · change D+L*(m+1)<p
    omega

theorem arbitrarily_long_prime_runs (L X : ℕ) : ∃ p≥X, p.Prime ∧
    ∀ i<L, step^[i] p < step^[i+1] p := by
  obtain ⟨K,h⟩ := all_large_prime_runs L
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max K X)
  exact ⟨p,(le_max_right ..).trans hp,prime,fun i hi => (h p ((le_max_left ..).trans hp) prime i hi).2⟩

/-- The search for the first division in reduction H1 has no uniform finite
horizon, even if the seed is restricted to primes. -/
theorem first_division_delay (L : ℕ) : ∃ X : ℕ, ∀ p≥X, p.Prime →
    let m := fun v : ℕ => v*digits v
    ∀ i<L, ¬ digits (m^[i] p) ∣ m^[i] p := by
  obtain ⟨X,run⟩ := all_large_prime_runs L
  refine ⟨X,fun p hp prime => ?_⟩
  let m := fun v : ℕ => v*digits v
  have eq (i) (il : i≤L) : m^[i] p=step^[i] p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact (run p hp prime i (by omega)).1.symm
  change ∀ i<L, ¬ digits (m^[i] p)∣m^[i] p
  intro i hi
  rw [eq i hi.le]
  intro dv
  have up := (run p hp prime i hi).2
  rw [Function.iterate_succ_apply'] at up
  simp only [step,if_pos dv] at up
  exact (Nat.div_le_self _ _).not_gt up

#print axioms first_division_delay
#print axioms all_large_prime_runs
#print axioms arbitrarily_long_prime_runs
end OMA.RecamanGrowth
