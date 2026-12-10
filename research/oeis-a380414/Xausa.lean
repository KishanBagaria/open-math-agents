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

namespace OMA.Xausa
open OMA.S_oeis_a380414

/-- An explicit finite inverse bound when the totient is small. -/
theorem small_totient_inverse_bound {n : ℕ} (h : n.totient ≤ 74) : n ≤ 600 := by
  let s := (Finset.range 76).filter Nat.Prime
  have hs : n.primeFactors ⊆ s := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime pp] at hd
    have hn : 0 < n := Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hp).2.2)
    have hp' := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), pp⟩
  let v := s \ n.primeFactors
  have hp : (∏ i ∈ v, (i-1)) ≤ ∏ i ∈ v, i := Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
  have h₁ := Finset.prod_sdiff (f := fun i : ℕ => i-1) hs
  have h₂ := Finset.prod_sdiff (f := id) hs
  change (∏ i ∈ v, (i-1)) * (∏ i ∈ n.primeFactors, (i-1)) = _ at h₁
  change (∏ i ∈ v, i) * (∏ i ∈ n.primeFactors, i) = ∏ i ∈ s, i at h₂
  have ratio : n * (∏ i ∈ s, (i-1)) ≤ n.totient * ∏ i ∈ s, i := by
    rw [← h₁, ← h₂]
    calc n * _ = (∏ i ∈ v, (i-1)) * (n * ∏ i ∈ n.primeFactors, (i-1)) := by ring
         _ ≤ (∏ i ∈ v, i) * (n.totient * ∏ i ∈ n.primeFactors, i) := by
           rw [Nat.totient_mul_prod_primeFactors]
           exact Nat.mul_le_mul_right _ hp
         _ = _ := by ring
  have cap : 74 * (∏ i ∈ s, i) < 601 * ∏ i ∈ s, (i-1) := by decide +kernel
  by_contra! hn
  have lo := Nat.mul_le_mul_right (∏ i ∈ s, (i-1)) (show 601 ≤ n by omega)
  have hi := Nat.mul_le_mul_right (∏ i ∈ s, i) h
  exact (not_lt_of_ge (lo.trans (ratio.trans hi))) cap

end OMA.Xausa

namespace OMA.Xausa
open OMA.S_oeis_a380414

/-- Even continuations that could yield 2 or 10 after k outer levels. -/
private def inverseStates : Nat → List Nat
  | 0 => [2,10]
  | 1 => [2,4,20]
  | 2 => [0,2,22,30]
  | 3 => [0,2,42,58]
  | 4 => [38,44,54]
  | 5 => [62,74]
  | _ => []

private def transition (k i : Nat) : Bool :=
  !(inverseStates k).contains (phi (first k + 2*i)) ||
    (inverseStates (k+1)).contains (2*i)

set_option maxRecDepth 4096 in
private theorem transitions :
    (List.range 6).all (fun k => (List.range 301).all (transition k)) = true := by decide +kernel

private theorem trace_inverse {k z : Nat} (hk : k≤6) (hz : k=0 ∨ Even z)
    (out : applyPrefix k z=2 ∨ applyPrefix k z=10) : z∈inverseStates k := by
  induction k generalizing z with
  | zero => simpa [inverseStates,applyPrefix] using out
  | succ k ih =>
    have hk' : k<6 := by omega
    have ev : Even ((q k+z).totient) ∨ k=0 := by
      by_cases h : k=0
      · exact Or.inr h
      · apply Or.inl
        apply Nat.totient_even
        have hq := q_mono (show 0<k by omega)
        rw [q_zero] at hq
        omega
    have mem := ih (by omega) ev.symm out
    have bound : (q k+z).totient ≤ 74 := by
      have allBound : (List.range 6).all (fun i => (inverseStates i).all (fun x => decide (x≤74)))=true := by decide +kernel
      have row := List.all_eq_true.mp allBound k (List.mem_range.mpr hk')
      exact of_decide_eq_true (List.all_eq_true.mp row _ mem)
    have limit := small_totient_inverse_bound bound
    obtain ⟨i,hi⟩ := (hz.resolve_left (by omega)).two_dvd
    subst z
    have test := List.all_eq_true.mp (List.all_eq_true.mp transitions k (List.mem_range.mpr hk')) i
      (List.mem_range.mpr (by omega))
    rw [first_eq (show k<20 by omega)] at mem
    rw [← phi_eq] at mem
    by_contra h
    simp [transition,mem,h] at test

private theorem small_outputs {n : Nat} (hn : n<6) :
    (a n=2 ↔ n=2 ∨ n=3) ∧ a n≠10 := by
  have e := prefix_inner n n (le_refl n)
  rw [Nat.sub_self] at e
  change applyPrefix n 0 = a n at e
  rw [← compute_eq (show n≤20 by omega)] at e
  rw [← e]
  interval_cases n <;> decide +kernel

/-- A380414 equals two exactly at indices two and three; it never equals ten. -/
theorem two_and_ten (n : Nat) : (a n=2 ↔ n=2 ∨ n=3) ∧ a n≠10 := by
  by_cases h : n<6
  · exact small_outputs h
  have hn : 6≤n := by omega
  have excluded : ¬(a n=2 ∨ a n=10) := by
    intro hout
    rw [← prefix_inner n 6 hn] at hout
    have impossible := trace_inverse (le_refl 6)
      (Or.inr (tail_even n (n-6) (by omega))) hout
    exact List.not_mem_nil impossible
  constructor
  · constructor
    · intro htwo
      exact (excluded (Or.inl htwo)).elim
    · omega
  · intro hten
    exact excluded (Or.inr hten)

end OMA.Xausa

namespace OMA.Xausa
open OMA.S_oeis_a380414

private def eligiblePrimes (t : ℕ) : Finset ℕ :=
  (Finset.range (t+2)).filter (fun p => (p-1) ∣ t ∧ p.Prime)

private def certifiedCap (t b : ℕ) : Bool :=
  decide (t * (∏ p ∈ eligiblePrimes t, p) < (b+1) * ∏ p ∈ eligiblePrimes t, (p-1))

private theorem inverse_cap {n b : ℕ} (cert : certifiedCap n.totient b = true) : n ≤ b := by
  let s := eligiblePrimes n.totient
  have hs : n.primeFactors ⊆ s := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime pp] at hd
    have hn : 0 < n := Nat.pos_of_ne_zero ((Nat.mem_primeFactors.mp hp).2.2)
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd, pp⟩
  let v := s \ n.primeFactors
  have hp : (∏ i ∈ v, (i-1)) ≤ ∏ i ∈ v, i := Finset.prod_le_prod' (fun i _ => Nat.sub_le i 1)
  have h₁ := Finset.prod_sdiff (f := fun i : ℕ => i-1) hs
  have h₂ := Finset.prod_sdiff (f := id) hs
  change (∏ i ∈ v, (i-1)) * (∏ i ∈ n.primeFactors, (i-1)) = _ at h₁
  change (∏ i ∈ v, i) * (∏ i ∈ n.primeFactors, i) = ∏ i ∈ s, i at h₂
  have ratio : n * (∏ i ∈ s, (i-1)) ≤ n.totient * ∏ i ∈ s, i := by
    rw [← h₁, ← h₂]
    calc n * _ = (∏ i ∈ v, (i-1)) * (n * ∏ i ∈ n.primeFactors, (i-1)) := by ring
         _ ≤ (∏ i ∈ v, i) * (n.totient * ∏ i ∈ n.primeFactors, i) := by
           rw [Nat.totient_mul_prod_primeFactors]
           exact Nat.mul_le_mul_right _ hp
         _ = _ := by ring
  have cap : n.totient * (∏ i ∈ s, i) < (b+1) * ∏ i ∈ s, (i-1) := of_decide_eq_true cert
  by_contra! hn
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (show b+1 ≤ n by omega)).trans ratio)) cap

private def forbiddenAt : ℕ → List ℕ
  | 0 => [2, 10, 14, 26, 34, 38, 44, 46, 50, 56, 58, 62, 66, 68, 70, 74, 76, 78, 82, 84, 86, 90, 94, 98]
  | 1 => [2, 4, 20, 90, 92, 114, 116, 132, 136, 140, 156, 164, 170, 172, 194, 256, 292]
  | 2 => [0, 2, 22, 30, 134, 138, 154, 158, 166, 170, 174, 198, 204, 210, 234, 246, 254, 290]
  | 3 => [0, 2, 42, 58, 274, 330, 394, 408, 418, 614]
  | 4 => [38, 44, 54, 326, 404, 414, 510]
  | 5 => [62, 74]
  | _ => []

private def capAt : ℕ → ℕ
  | 0 => 422
  | 1 => 1098
  | 2 => 976
  | 3 => 1971
  | 4 => 2048
  | 5 => 222
  | _ => 0

/-- Values up to 100 attained by the six outer totients on even inputs. -/
def sixLevelImage : List ℕ := [4, 6, 8, 12, 16, 18, 20, 22, 24, 28, 30, 32, 36, 40, 42, 48, 52, 54, 60, 64, 72, 80, 88, 92, 96, 100]

private def witnessHalf : ℕ → ℕ
  | 4 => 0
  | 6 => 12
  | 8 => 25
  | 12 => 57
  | 16 => 99
  | 18 => 130
  | 20 => 93
  | 22 => 118
  | 24 => 193
  | 28 => 189
  | 30 => 279
  | 32 => 147
  | 36 => 214
  | 40 => 273
  | 42 => 219
  | 48 => 357
  | 52 => 298
  | 54 => 453
  | 60 => 267
  | 64 => 427
  | 72 => 478
  | 80 => 499
  | 88 => 739
  | 92 => 873
  | 96 => 577
  | 100 => 729
  | _ => 0


private def validTransition (k i : Nat) : Bool :=
  !(forbiddenAt k).contains (phi (first k + 2*i)) || (forbiddenAt (k+1)).contains (2*i)

set_option maxRecDepth 8192 in
private theorem exact_checks :
    (List.range 6).all (fun k =>
      (forbiddenAt k).all (fun t => certifiedCap t (capAt k)) &&
      (List.range (capAt k / 2 + 1)).all (validTransition k)) = true := by decide +kernel

private theorem backward_trace {k z : ℕ} (hk : k≤6) (hz : k=0 ∨ Even z)
    (out : applyPrefix k z ∈ forbiddenAt 0) : z∈forbiddenAt k := by
  induction k generalizing z with
  | zero => exact out
  | succ k ih =>
    have hk' : k<6 := by omega
    have ev : k=0 ∨ Even ((q k+z).totient) := by
      by_cases h : k=0
      · exact Or.inl h
      · apply Or.inr
        apply Nat.totient_even
        have hq := q_mono (show 0<k by omega)
        rw [q_zero] at hq
        omega
    have mem := ih (by omega) ev out
    have tests := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp exact_checks k (List.mem_range.mpr hk'))
    have cap := inverse_cap (List.all_eq_true.mp tests.1 _ mem)
    obtain ⟨i,hi⟩ := (hz.resolve_left (by omega)).two_dvd
    subst z
    have test := List.all_eq_true.mp tests.2 i (List.mem_range.mpr (by omega))
    rw [first_eq (show k<20 by omega), ← phi_eq] at mem
    by_contra h
    simp [validTransition,mem,h] at test

private theorem prefix_positive (k z : ℕ) : 0 < applyPrefix (k+1) z := by
  induction k generalizing z with
  | zero =>
    change 0 < (q 0 + z).totient
    exact Nat.totient_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le (by decide : 0 < 2) (q_two_le 0)) z)
  | succ k ih => exact ih _

private theorem prefix_even_two (k z : ℕ) : Even (applyPrefix (k+2) z) := by
  induction k generalizing z with
  | zero =>
    change Even ((q 0 + (q 1 + z).totient).totient)
    have tail : 0 < (q 1 + z).totient := Nat.totient_pos.mpr (by have := q_two_le 1; omega)
    apply Nat.totient_even
    have := q_two_le 0
    omega
  | succ k ih => exact ih _

private theorem hit_checks :
    sixLevelImage.all (fun t => compute 6 (2 * witnessHalf t) == t) = true := by decide +kernel

/-- Exact image up to 100 of the six outer levels with arbitrary even continuation. -/
theorem six_level_image {t : ℕ} (ht : t ≤ 100) :
    (∃ z : ℕ, Even z ∧ applyPrefix 6 z=t) ↔ t ∈ sixLevelImage := by
  constructor
  · rintro ⟨z,hz,out⟩
    have h₁ := prefix_positive 5 z
    rw [show 5+1 = 6 by decide, out] at h₁
    have h₂ := Nat.even_iff.mp (prefix_even_two 4 z)
    rw [show 4+2 = 6 by decide, out] at h₂
    have table : (List.range 101).all (fun i => decide ((0 < i ∧ i % 2 = 0) →
        i ∈ forbiddenAt 0 ∨ i ∈ sixLevelImage)) = true := by decide +kernel
    have row := List.all_eq_true.mp table t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
    rcases (of_decide_eq_true row) ⟨h₁,h₂⟩ with refused | allowed
    · rw [← out] at refused
      have impossible : z ∈ forbiddenAt 6 := backward_trace (le_refl 6) (Or.inr hz) refused
      exact (List.not_mem_nil impossible).elim
    · exact allowed
  · intro h
    refine ⟨2*witnessHalf t, even_two_mul _, ?_⟩
    rw [← compute_eq (by decide : 6≤20)]
    exact beq_iff_eq.mp (List.all_eq_true.mp hit_checks t h)

/-- The actual sequence inherits the range restriction from its six outer levels. -/
theorem value_le_hundred {n : ℕ} (hn : 6≤n) (h : a n≤100) : a n ∈ sixLevelImage := by
  apply (six_level_image h).mp
  exact ⟨inner n (n-6),tail_even _ _ (by omega),prefix_inner n 6 hn⟩

end OMA.Xausa

namespace OMA.Xausa
open OMA.S_oeis_a380414

/-- Nine ordinary totients omitted at every index of A380414. -/
theorem nine_omitted (n : ℕ) : a n ∉ [44,46,56,58,66,70,78,82,84] := by
  let targets : List ℕ := [44,46,56,58,66,70,78,82,84]
  change a n ∉ targets
  intro mem
  have table : targets.all (fun t => decide (10<t ∧ t≤100 ∧ t∉sixLevelImage)) = true := by decide +kernel
  have ht := of_decide_eq_true (List.all_eq_true.mp table _ mem)
  by_cases hn : 6≤n
  · exact ht.2.2 (value_le_hundred hn ht.2.1)
  · by_cases hzero : n=0
    · subst n; change 0∈targets at mem; exact (by decide : 0∉targets) mem
    · have h₁ := linear (show 0<n by omega)
      have := ht.1
      omega

end OMA.Xausa
