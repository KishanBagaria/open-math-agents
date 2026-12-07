import Ceiling

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108 OMA.R_oeis_a063108_R1

theorem repunit_succ (h : ℕ) :
    (10^(h+1)-1)/9 = 10^h + (10^h-1)/9 := by
  have hh : 0 < 10^h := by positivity
  rw [pow_succ]
  omega

theorem repunit_lt (h : ℕ) : (10^h-1)/9 < 10^h := by
  have hh : 0 < 10^h := by positivity
  omega

/-- Strip each common leading one until the first low decimal digit of the crossing.
Here the leading decimal block outside the suffix has digit product two. -/
theorem double_suffix (k x : ℕ) (hx : x < (10^k-1)/9)
    (hc : (10^k-1)/9 ≤ x+2*prodNonzeroDigits x) :
    ∃ t u : ℕ, t < k ∧ u < 10^t ∧ (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u ∧
      x+2*prodNonzeroDigits x - (10^k-1)/9 = u+2*prodNonzeroDigits u - (10^(t+1)-1)/9 := by
  induction k generalizing x with
  | zero => simp at hx
  | succ k ih =>
    by_cases h0 : x < 10^k
    · exact ⟨k,x,by omega,h0,hc,rfl⟩
    let v := x - 10^k
    have he : 10^k+v = x := by dsimp [v]; omega
    have hv : v < (10^k-1)/9 := by rw [repunit_succ] at hx; omega
    have hp := product_join (p:=1) (hv.trans (repunit_lt k))
    rw [one_mul, he, show prodNonzeroDigits 1 = 1 by decide, one_mul] at hp
    rw [repunit_succ] at hc ⊢
    obtain ⟨t,u,ht,hu,hh,hu'⟩ := ih v hv (by omega)
    exact ⟨t,u,by omega,hu,hh,by omega⟩

theorem crossing_family {x : ℕ} (hx : x < 21111111111111111111)
    (hc : 21111111111111111111 ≤ step x) :
    (∃ u : ℕ, u < 10^19 ∧ (10^20-1)/9 ≤ step u ∧
      step x = 21111111111111111111 + (step u - (10^20-1)/9)) ∨
    (∃ t u : ℕ, t ≤ 18 ∧ u < 10^t ∧ (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u ∧
      step x = 21111111111111111111 + (u+2*prodNonzeroDigits u-(10^(t+1)-1)/9)) := by
  by_cases h0 : x < 20000000000000000000
  · have hlow : 10^19 ≤ x := by
      by_contra! hh
      have hsize := step_bound hh
      norm_num at hsize
      omega
    let u := x-10^19
    have hu : u < 10^19 := by dsimp [u]; omega
    have he : 10^19+u=x := by dsimp [u]; omega
    have hh := step_shift hu
    rw [he] at hh
    exact Or.inl ⟨u,hu,by omega,by omega⟩
  · let r := x-20000000000000000000
    have hr : r < (10^19-1)/9 := by dsimp [r]; omega
    have he : 2*10^19+r=x := by dsimp [r]; omega
    have hp := product_join (p:=2) (hr.trans (repunit_lt 19))
    rw [he, show prodNonzeroDigits 2 = 2 by decide] at hp
    simp only [step, hp] at hc ⊢
    obtain ⟨t,u,ht,hu,hh,heq⟩ := double_suffix 19 r hr (by omega)
    exact Or.inr ⟨t,u,by omega,hu,hh,by omega⟩

theorem bounded_sync_from_families (M : ℕ) (hm : M < 10^20)
    (single : ∀ u : ℕ, u < 10^19 → (10^20-1)/9 ≤ step u →
      ∃ n : ℕ, step^[n] (21111111111111111111 + (step u - (10^20-1)/9)) = M)
    (double : ∀ t u : ℕ, t ≤ 18 → u < 10^t → (10^(t+1)-1)/9 ≤ u+2*prodNonzeroDigits u →
      ∃ n : ℕ, step^[n] (21111111111111111111 + (u+2*prodNonzeroDigits u-(10^(t+1)-1)/9)) = M) :
    H1 ∧ H2 := by
  have common {s : ℕ} (hs : s ≤ 9^20) : ∃ i : ℕ, step^[i] s = M := by
    obtain ⟨n,hn,hx⟩ := first_crossing (show s < 21111111111111111111 by omega)
    obtain ⟨j,hj⟩ : ∃ j : ℕ, step^[j] (step (step^[n] s)) = M := by
      rcases crossing_family hn hx with ⟨u,hu,hc,he⟩ | ⟨t,u,ht,hu,hc,he⟩
      · rw [he]; exact single u hu hc
      · rw [he]; exact double t u ht hu hc
    exact ⟨j+(n+1),by simpa only [Function.iterate_add_apply,Function.iterate_succ_apply'] using hj⟩
  have go {s : ℕ} (hs : s ≤ 9^20) : ∃ i j : ℕ, step^[i] s = step^[j] 1 ∧ step^[i] s < 10^20 := by
    obtain ⟨i,hi⟩ := common hs
    obtain ⟨j,hj⟩ := common (s:=1) (by decide)
    exact ⟨i,j,hi.trans hj.symm,hi ▸ hm⟩
  exact ⟨fun _ hs => go (hs.le.trans (by decide)),fun _ _ hs => go hs⟩

end OMA.DigitBarrier
