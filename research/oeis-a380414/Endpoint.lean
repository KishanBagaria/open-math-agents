import Xausa

namespace OMA.Xausa
open OMA.S_oeis_a380414

private def pp (v : ℕ) : Bool := decide ((factors v).toFinset.card = 1)
private theorem pp_iff (v : ℕ) : pp v = true ↔ IsPrimePow v := by
  simp only [pp, decide_eq_true_eq, factors_toFinset, isPrimePow_iff_card_primeFactors_eq_one]

def num (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => num lo j + if pp (lo+j) then 1 else 0

private theorem count_add (lo j : ℕ) :
    Nat.count IsPrimePow (lo+j) = Nat.count IsPrimePow lo + num lo j := by
  induction j with
  | zero => simp [num]
  | succ j ih => simp only [Nat.add_succ, Nat.count_succ, ih, num, pp_iff, Nat.add_assoc]

def span (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | j+1, z => span lo j (if pp (lo+j) then phi (lo+j+z) else z)

private theorem tail_step {n c : ℕ} (h : c<n) :
    (q c + inner n (n-(c+1))).totient = inner n (n-c) := by
  have e : n-(c+1)+1=n-c := by omega
  conv_rhs => rw [← e,inner]
  rw [show n-(n-(c+1)+1)=c by omega]

private theorem span_correct (lo j n : ℕ) (ok : Nat.count IsPrimePow (lo+j) ≤ n) :
    span lo j (inner n (n-Nat.count IsPrimePow (lo+j))) = inner n (n-Nat.count IsPrimePow lo) := by
  induction j with
  | zero => simp [span]
  | succ j ih =>
    have cs : Nat.count IsPrimePow (lo+(j+1)) = Nat.count IsPrimePow (lo+j) + (if IsPrimePow (lo+j) then 1 else 0) := Nat.count_succ IsPrimePow (lo+j)
    rw [cs] at ok ⊢
    by_cases h : IsPrimePow (lo+j)
    · rw [if_pos h] at ok ⊢
      rw [span, if_pos ((pp_iff _).mpr h),phi_eq]
      have e : q (Nat.count IsPrimePow (lo+j)) = lo+j := Nat.nth_count h
      have step := tail_step (show Nat.count IsPrimePow (lo+j)<n by omega)
      rw [e] at step
      rw [step]
      exact ih (by omega)
    · rw [if_neg h] at ok ⊢
      simpa [span, pp_iff, h] using ih (by omega)

theorem at_endpoint (lo j n k v : ℕ) (low : num 0 lo=k)
    (cnt : num lo j=n-k) (le : k≤n) (value : span lo j 0=v) :
    inner n (n-k)=v := by
  have c0 : Nat.count IsPrimePow lo=k := by simpa using (count_add 0 lo).trans (by simp [low])
  have cn : Nat.count IsPrimePow (lo+j)=n := by rw [count_add,c0,cnt]; omega
  have e := span_correct lo j n cn.le
  rw [cn,c0,Nat.sub_self] at e
  change span lo j 0=_ at e
  exact e.symm.trans value

/-- Once two endpoints have a common tail, every remaining outer step agrees. -/
theorem common_value {m n k z : ℕ} (hm : k≤m) (hn : k≤n)
    (em : inner m (m-k)=z) (en : inner n (n-k)=z) : a m=a n := by
  rw [←prefix_inner m k hm, ←prefix_inner n k hn, em, en]

end OMA.Xausa
