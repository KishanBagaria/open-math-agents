import A329733DyadicRecords
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Real

namespace OMA.CubeAsymptotic
open OMA.S_oeis_a329733

/-- A fixed-proportion prime interval, in integer arithmetic so its endpoints carry no rounding. -/
def ProportionalPrimes : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ p : ℕ, p.Prime ∧ d*n+n < d*p ∧ d*p < d*n+2*n

def IsRecord (j : ℕ) : Prop := ∀ i < j, a i < a j

/-- Elementary uniform bound. The additive term is independent of y. -/
theorem prime_count_uniform (k y : ℕ) :
    k * Nat.primeCounting y + 2 ≤ 2*y + 2^(k+1) := by
  classical
  let s := Nat.primesLE y
  have lens : s.toList.length = Nat.primeCounting y := by
    rw [Finset.length_toList]
    exact Nat.primesLE_card_eq_primeCounting y
  have prod : s.toList.prod ≤ 4^y := by
    rw [Finset.prod_toList, ←primorial_eq_prod_primesLE]
    exact primorial_le_four_pow y
  have pos (p : ℕ) (h : p ∈ s.toList) : 0 < p :=
    (Nat.prime_of_mem_primesLE (Finset.mem_toList.mp h)).pos
  have h := Record329733CubeTail.count_from_product k y s.toList pos prod
  have b := Record329733CubeTail.budget_le_power k s.toList s.nodup_toList
  rw [lens] at h
  omega

theorem sparse_primes (d n : ℕ) (hn : 2^(20*d+1) ≤ n) :
    d * Nat.primeCounting (9*n) ≤ n := by
  have h := prime_count_uniform (20*d) (9*n)
  rw [Nat.mul_assoc] at h
  omega

theorem prefix_bound {n k : ℕ} (hn : 5000 ≤ n) (hk : k ≤ n) :
    a k ≤ 2^(2*n) := by
  by_cases large : 972 ≤ k
  · by_cases hp : k.Prime
    · apply (Record329733CubeRecord.count_le_open_endpoint k).trans
      apply Nat.pow_le_pow_right (by decide)
      rw [Record329733CubePrime.prime_a732 hp large]
      omega
    · exact (Record329733CubeRecord.composite_count_all k (by omega) hp).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
  · exact (Record329733CubeRecord.count_le_open_endpoint k).trans
      (Nat.pow_le_pow_right (by decide) (by have := CubeDyadic.endpoint_fourfold k; omega))

/-- A prime with sufficient count forces a record at some index between n and p. -/
theorem record_by_prime {n p : ℕ} (hn : 5000 ≤ n) (hp : p.Prime)
    (room : n + Nat.primeCounting (3*p) < p) :
    ∃ j : ℕ, n < j ∧ j ≤ p ∧ j.Prime ∧ j ≠ 2 ∧ IsRecord j := by
  classical
  have low := Record329733CubePrime.prime_count p hp (by omega)
  have hit : 2^(2*n+1) ≤ a p :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans low
  let P (j : ℕ) := 2^(2*n+1) ≤ a j
  have ex : ∃ j, P j := ⟨p,hit⟩
  let j := Nat.find ex
  have atj : 2^(2*n+1) ≤ a j := Nat.find_spec ex
  have recj : IsRecord j := by
    intro i hi
    have miss : ¬P i := Nat.find_min ex hi
    dsimp [P] at miss
    omega
  have later : n < j := by
    by_contra! early
    have bound := prefix_bound hn early
    have gap : (2:ℕ)^(2*n) < 2^(2*n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain hz | ⟨prime,odd⟩ := OMA.solution j recj
  · omega
  · exact ⟨j,later,Nat.find_min' ex hit,prime,odd,recj⟩

theorem integer_record_intervals (supply : ProportionalPrimes) (d : ℕ) (hd : 0 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ j : ℕ, n < j ∧ d*j < d*n+2*n ∧ j.Prime ∧ j ≠ 2 ∧ IsRecord j := by
  obtain ⟨N,hs⟩ := supply d hd
  refine ⟨max 5000 (max N (2^(20*d+1))),?_⟩
  intro n hn
  obtain ⟨p,hp,lo,hi⟩ := hs n (by omega)
  have nd : n ≤ d*n := by simpa using Nat.mul_le_mul_right n hd
  have small : p ≤ 3*n := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h.le
    rw [show d*(3*n)=3*(d*n) by ring] at h'
    omega
  have m := Nat.monotone_primeCounting (show 3*p ≤ 9*n by omega)
  have cnt := (Nat.mul_le_mul_left d m).trans (sparse_primes d n (by omega))
  have room : n + Nat.primeCounting (3*p) < p := by
    by_contra! h
    have h' := Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at h'
    omega
  obtain ⟨j,after,before,prime,odd,recj⟩ := record_by_prime (by omega) hp room
  exact ⟨j,after,lt_of_le_of_lt (Nat.mul_le_mul_left d before) hi,prime,odd,recj⟩

theorem eventual_short_record_intervals (supply : ProportionalPrimes)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ j : ℕ, n < j ∧ (j:ℝ) < (1+ε)*n ∧ j.Prime ∧ j ≠ 2 ∧ IsRecord j := by
  obtain ⟨d,hd⟩ := exists_nat_gt (2/ε)
  have two : 2 < (d:ℝ)*ε := (div_lt_iff₀ hε).mp hd
  have dp : 0 < (d:ℝ) := lt_trans (div_pos (by norm_num) hε) hd
  obtain ⟨N,step⟩ := integer_record_intervals supply d (by exact_mod_cast dp)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨j,after,hi,prime,odd,recj⟩ := step n hn
  refine ⟨j,after,?_,prime,odd,recj⟩
  have rh : (d:ℝ)*j < d*n+2*n := by exact_mod_cast hi
  have gap := mul_le_mul_of_nonneg_right two.le (show 0 ≤ (n:ℝ) by positivity)
  apply lt_of_mul_lt_mul_left (a := (d:ℝ))
  · nlinarith only [rh,gap]
  · exact dp.le

/-- The ε–N limit bound, simultaneously for every consecutive pair of positive record indices. -/
theorem successive_record_ratios (supply : ProportionalPrimes) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → 0 < r → r < s →
      (∀ j : ℕ, r < j → IsRecord j → s ≤ j) →
      1 < (s:ℝ)/r ∧ (s:ℝ)/r < 1+ε := by
  obtain ⟨N,short⟩ := eventual_short_record_intervals supply ε hε
  refine ⟨N,?_⟩
  intro r s hr rp rs next
  obtain ⟨j,rj,hi,_,_,recj⟩ := short r hr
  have pos : (0:ℝ) < r := by exact_mod_cast rp
  have sj : (s:ℝ) ≤ j := by exact_mod_cast next j rj recj
  constructor
  · apply (lt_div_iff₀ pos).mpr
    simpa using (show (r:ℝ) < s by exact_mod_cast rs)
  · exact (div_lt_iff₀ pos).mpr (sj.trans_lt hi)
private theorem exists_next_record (r : ℕ) : ∃ j, r < j ∧ IsRecord j := by
  obtain ⟨j,h,_,_,_,good⟩ := CubeDyadic.odd_prime_record_in_every_dyadic_interval
    (n := max 2 r) (le_max_left _ _)
  exact ⟨j,lt_of_le_of_lt (le_max_right _ _) h,good⟩

noncomputable def nextRecord (r : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_next_record r)

theorem nextRecord_spec (r : ℕ) : r < nextRecord r ∧ IsRecord (nextRecord r) := by
  classical
  exact Nat.find_spec (exists_next_record r)

theorem nextRecord_le (r j : ℕ) (later : r < j) (recj : IsRecord j) : nextRecord r ≤ j := by
  classical
  exact Nat.find_min' (exists_next_record r) ⟨later,recj⟩

/-- The positive record indices in increasing order, beginning at the first odd prime. -/
noncomputable def recordIndex : ℕ → ℕ
  | 0 => 3
  | i+1 => nextRecord (recordIndex i)

theorem recordIndex_isRecord (i : ℕ) : IsRecord (recordIndex i) := by
  cases i with
  | zero =>
    exact (Record329733CubeSmall.small_records (n := 3) (by decide)).mpr
      (Or.inr ⟨by decide,by decide⟩)
  | succ i => exact (nextRecord_spec (recordIndex i)).2

/-- Topological limit for the sequence of consecutive positive record indices. -/
theorem recordIndex_ratio_tendsto (supply : ProportionalPrimes) :
    Filter.Tendsto (fun i => (recordIndex (i+1) : ℝ) / recordIndex i)
      Filter.atTop (nhds 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,ratio⟩ := successive_record_ratios supply ε hε
  refine ⟨N+1,?_⟩
  intro i hi
  have mono : StrictMono recordIndex := strictMono_nat_of_lt_succ fun i => (nextRecord_spec _).1
  have index : i ≤ recordIndex i := mono.id_le i
  obtain ⟨lo,up⟩ := ratio (recordIndex i) (recordIndex (i+1)) (by omega) (by omega)
    (nextRecord_spec _).1 (nextRecord_le _)
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]
  linarith
end OMA.CubeAsymptotic
