import OMAStatements.S_oeis_a380414
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.IntervalCases

/-! Linear and weighted bounds for Paolo Xausa's nested totient, using the project
sequence definitions credited to Sudharsan Rajendiran. -/
namespace OMA.Xausa
open OMA.S_oeis_a380414

private theorem q_infinite : (Set.ofPred (IsPrimePow : Nat → Prop)).Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => Nat.Prime.isPrimePow hp

theorem q_mono : StrictMono q := Nat.nth_strictMono q_infinite
theorem q_two_le (i : Nat) : 2 ≤ q i := (Nat.nth_mem_of_infinite q_infinite i).two_le
theorem q_zero : q 0 = 2 := by
  change Nat.nth IsPrimePow 0 = 2
  exact (by decide : Nat.count IsPrimePow 2 = 0) ▸ Nat.nth_count Nat.prime_two.isPrimePow

private theorem phi_two_le (k : Nat) : (2*k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k=0
    · simp [hk]
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨l, hl⟩ := he.two_dvd
      rw [Nat.totient_two_mul_of_even he, hl]
      exact Nat.mul_le_mul_left _ (ih l (by omega))
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le _

private theorem phi_contract {k : Nat} (h : Even k) : 2*k.totient ≤ k := by
  obtain ⟨l,rfl⟩ := h.two_dvd
  exact Nat.mul_le_mul_left _ (phi_two_le _)

noncomputable def block (i : Nat) := (2:Nat)^(Nat.log 2 (q i))
noncomputable def before (i : Nat) := (2:Nat)^(Nat.log 2 (q i-1))

private theorem block_bounds (i : Nat) : block i ≤ q i ∧ q i < 2*block i := by
  exact ⟨Nat.pow_log_le_self _ (by have := q_two_le i; omega),
    by simpa only [block, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<2) (q i)⟩

private theorem before_next (i : Nat) : before (i+1) = block i := by
  have hi : q i < q (i+1) := q_mono (Nat.lt_succ_self i)
  have hb := block_bounds i
  have hh := Nat.prime_two.isPrimePow.pow (Nat.succ_ne_zero (Nat.log 2 (q i)))
  have hn : q (i+1) ≤ 2*block i := by
    by_contra! h
    have h' : 2*block i ≤ q i := Nat.le_nth_of_lt_nth_succ h (by simpa [pow_succ',block] using hh)
    omega
  unfold before block
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · change block i ≤ q (i+1)-1
    omega
  · rw [pow_succ']
    change q (i+1)-1 < 2*block i
    have := q_two_le (i+1)
    omega

private theorem before_regular (i : Nat) (h : q i ≠ block i) : before i = block i := by
  have hb := block_bounds i
  unfold before block
  congr 1
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · change block i ≤ q i-1
    omega
  · rw [pow_succ']
    change q i-1 < 2*block i
    omega

private theorem even_jump (i : Nat) (h : q i = block i) :
    block i = 2*before i ∧ Even (q i) := by
  have hq := q_two_le i
  have hx : Nat.log 2 (q i) ≠ 0 := by
    intro e
    simp [block,e] at h
    omega
  obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero hx
  have hp : q i = 2 * 2^z := by simpa [block,hz,pow_succ'] using h
  have hzpos : 0 < (2:Nat)^z := Nat.pow_pos (by decide)
  have hl : Nat.log 2 (q i-1) = z := Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ']; omega)
  exact ⟨by rw [← h, before, hl, hp], ⟨2^z, by omega⟩⟩

private theorem tail_even (n j : Nat) (hj : j<n) : Even (inner n j) := by
  cases j with
  | zero => exact ⟨0,rfl⟩
  | succ j =>
    apply Nat.totient_even
    have hi := q_mono (show 0<n-(j+1) by omega)
    rw [q_zero] at hi
    omega

private theorem normalized_step (n j : Nat) (hj : j<n) :
    (inner n (j+1) : ℚ)/before (n-(j+1)) ≤
      (q (n-(j+1)) : ℚ)/block (n-(j+1)) + (inner n j : ℚ)/before (n-j) := by
  let i := n-(j+1)
  have hi : n-j=i+1 := by dsimp [i]; omega
  change ((q i + inner n j).totient : ℚ)/before i ≤ (q i : ℚ)/block i + (inner n j : ℚ)/before (n-j)
  rw [hi, before_next, ← add_div]
  have hb : 0 < (block i : ℚ) := by unfold block; positivity
  by_cases h : q i = block i
  · obtain ⟨he, hv⟩ := even_jump i h
    have bound := phi_contract (hv.add (tail_even n j hj))
    have hc : (block i : ℚ) = 2*(before i : ℚ) := by exact_mod_cast he
    have hh : 0 < (before i : ℚ) := by unfold before; positivity
    have hb' : 2*((q i + inner n j).totient : ℚ) ≤ (q i : ℚ)+(inner n j : ℚ) := by exact_mod_cast bound
    apply (div_le_div_iff₀ hh hb).2
    rw [hc]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') hh.le]
  · rw [before_regular i h]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le (q i + inner n j)) hb.le

/-- Real-valued weighted bound, expressed exactly in rational arithmetic. -/
theorem inner_weighted (n j : Nat) (hj : j≤n) :
    (inner n j : ℚ)/before (n-j) ≤
      ∑ t ∈ Finset.range j, (q (n-1-t) : ℚ)/block (n-1-t) := by
  induction j with
  | zero => simp [inner]
  | succ j ih =>
    have h := normalized_step n j (by omega)
    rw [Finset.sum_range_succ, show n-1-j=n-(j+1) by omega]
    exact h.trans (by linarith [ih (by omega)])

theorem weighted (n : Nat) : (a n : ℚ) ≤ ∑ i ∈ Finset.range n, (q i : ℚ)/block i := by
  have h := inner_weighted n n le_rfl
  rw [← Finset.sum_range_reflect (fun i => (q i : ℚ)/block i) n]
  simpa only [Nat.sub_self, before, q_zero, show Nat.log 2 (2-1) = 0 by decide,
    pow_zero, Nat.cast_one, div_one, a] using h

private theorem term_lt_two (i : Nat) : (q i : ℚ)/block i < 2 := by
  have h : 0 < (block i : ℚ) := by unfold block; positivity
  apply (div_lt_iff₀ h).2
  exact_mod_cast (block_bounds i).2

theorem inner_linear {n j : Nat} (hpos : 0<j) (hj : j≤n) :
    inner n j < 2*j*before (n-j) := by
  have hs := inner_weighted n j hj
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega : j≠0))
      (fun t (_ : t∈Finset.range j) => term_lt_two (n-1-t))
  have hlt' : (inner n j : ℚ)/before (n-j) < 2*j := by
    refine lt_of_le_of_lt hs ?_
    simpa [mul_comm] using hlt
  have h : 0 < (before (n-j) : ℚ) := by unfold before; positivity
  exact_mod_cast (div_lt_iff₀ h).mp hlt'

theorem linear {n : Nat} (hn : 0<n) : a n < 2*n := by
  simpa only [a, Nat.sub_self, before, q_zero, show Nat.log 2 (2-1) = 0 by decide,
    pow_zero, Nat.mul_one] using inner_linear hn (le_refl n)

end OMA.Xausa

/-! Exact twenty-level continuation certificate for Paolo Xausa's nested totient.
The kernel-checked trial division routine also appears in the A067992 project
research on coprime counts. -/
namespace OMA.Xausa

open OMA.S_oeis_a380414
/-- Trial division by odd candidates, stopping once the next square exceeds n. -/
private def trial (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | t+1, k => if n < k*k then n else if n%k=0 then k else trial n t (k+2)

private theorem trial_eq (n t k : Nat) (hk : 0<k) (hf : n<k+t) :
    trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero =>
    have h : n<k*k := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right k hk)
    rw [trial,Nat.minFacAux,if_pos h]
  | succ t ih =>
    rw [trial,Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    by_cases h : n<k*k
    · simp [h]
    · by_cases e : n%k=0
      · simp [h,e]
      · simp only [h,e,if_false]
        exact ih _ (by omega) (by omega)

private def minFactor (n : Nat) : Nat := if n%2=0 then 2 else trial n n 3

private theorem minFactor_eq (n : Nat) : minFactor n=n.minFac := by
  rw [minFactor,Nat.minFac_eq,trial_eq _ _ _ (by decide) (by omega)]
  simp only [Nat.dvd_iff_mod_eq_zero]

private def factorList : Nat → Nat → List Nat
  | 0,_ => []
  | t+1,n => if n<2 then [] else
      let p := minFactor n
      p :: factorList t (n/p)

private theorem factorList_eq (t n : Nat) (hn : n≤t+1) : factorList t n=n.primeFactorsList := by
  induction t generalizing n with
  | zero =>
    have h : n=0 ∨ n=1 := by omega
    rcases h with rfl|rfl <;> simp [factorList]
  | succ t ih =>
    match n with
    | 0 => simp [factorList]
    | 1 => simp [factorList]
    | k+2 =>
      have h : ¬k+2<2 := by omega
      have shrink : (k+2)/(k+2).minFac<k+2 := Nat.factors_lemma
      rw [factorList,if_neg h,minFactor_eq,Nat.primeFactorsList]
      exact congrArg _ (ih _ (by omega))

def factors (u : Nat) : List Nat := (factorList u u).dedup

theorem factors_nodup (u : Nat) : (factors u).Nodup := List.nodup_dedup _

theorem factors_toFinset (u : Nat) : (factors u).toFinset=u.primeFactors := by
  ext p
  simp [factors,factorList_eq u u (by omega)]


private def phi (n : Nat) : Nat :=
  (n / ∏ p ∈ (factors n).toFinset, p) * ∏ p ∈ (factors n).toFinset, (p-1)

private lemma phi_eq (n : Nat) : phi n = n.totient := by
  rw [phi, factors_toFinset, Nat.totient_eq_div_primeFactors_mul]

private def first : Nat → Nat
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 5
  | 4 => 7
  | 5 => 8
  | 6 => 9
  | 7 => 11
  | 8 => 13
  | 9 => 16
  | 10 => 17
  | 11 => 19
  | 12 => 23
  | 13 => 25
  | 14 => 27
  | 15 => 29
  | 16 => 31
  | 17 => 32
  | 18 => 37
  | 19 => 41

  | _ => 0

private def countPowers : Nat → Nat
  | 0 => 0
  | n+1 => countPowers n + if (factors n).toFinset.card=1 then 1 else 0

private theorem countPowers_eq (n : Nat) : countPowers n=Nat.count IsPrimePow n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countPowers, Nat.count_succ, ih, isPrimePow_iff_card_primeFactors_eq_one, factors_toFinset]

private theorem q_by_count (u i : Nat) (h : (factors u).toFinset.card=1) (hc : countPowers u=i) :
    q i=u := by
  rw [countPowers_eq] at hc
  rw [factors_toFinset] at h
  exact hc ▸ Nat.nth_count (isPrimePow_iff_card_primeFactors_eq_one.mpr h)

private theorem first_eq {i : Nat} (hi : i<20) : q i=first i := by
  interval_cases i <;> (apply q_by_count <;> decide +kernel)

/-- Apply the first k levels of the official sequence to any continuation. -/
noncomputable def applyPrefix : Nat → Nat → Nat
  | 0, z => z
  | k+1, z => applyPrefix k ((q k+z).totient)

theorem prefix_inner (n k : Nat) (hk : k≤n) : applyPrefix k (inner n (n-k))=a n := by
  induction k with
  | zero => simp [applyPrefix,a]
  | succ k ih =>
    have hi : n-(k+1)+1=n-k := by omega
    have hj : n-(n-(k+1)+1)=k := by omega
    calc applyPrefix (k+1) (inner n (n-(k+1))) = applyPrefix k (inner n (n-(k+1)+1)) := by
           rw [applyPrefix, inner, hj]
         _ = a n := hi ▸ ih (by omega)

private def compute : Nat → Nat → Nat
  | 0, z => z
  | k+1, z => compute k (phi (first k+z))

private theorem compute_eq {k : Nat} (hk : k≤20) (z : Nat) : compute k z=applyPrefix k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [compute,applyPrefix,ih (by omega),phi_eq,first_eq (by omega)]

private def accepted (z : Nat) : Bool := z==1 || z==2 || z==4 || z==6 || z==8

private lemma accepted_iff {z : Nat} : accepted z=true ↔ z∈({1,2,4,6,8} : Finset Nat) := by
  simp [accepted,or_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem all_small : (List.range 523).all (fun k => accepted (compute 20 (2*k))) = true := by
  decide +kernel

theorem prefix20_small (z : Nat) (he : Even z) (hz : z<1046) :
    applyPrefix 20 z ∈ ({1,2,4,6,8} : Finset Nat) := by
  obtain ⟨k,rfl⟩ := he.two_dvd
  rw [← compute_eq (by decide : 20≤20)]
  exact accepted_iff.mp (List.all_eq_true.mp all_small k (List.mem_range.mpr (by omega)))

theorem prefix20_boundary : applyPrefix 20 1046=12 := by
  rw [← compute_eq (by decide : 20≤20)]
  decide +kernel

theorem range_of_small_tail {n : Nat} (hn : 20≤n) (small : inner n (n-20)<1046) :
    a n ∈ ({1,2,4,6,8} : Finset Nat) := by
  rw [← prefix_inner n 20 hn]
  exact prefix20_small _ (by
    cases hy : n-20 with
    | zero => exact ⟨0,rfl⟩
    | succ k =>
      apply Nat.totient_even
      have e : n-(k+1) = 20 := by omega
      have gt : 2 < q (n-(k+1)) := by
        rw [e, ← q_zero]
        exact q_mono (by decide)
      omega) small

end OMA.Xausa
