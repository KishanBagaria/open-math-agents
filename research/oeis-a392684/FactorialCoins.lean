import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators

namespace OMA.FactorialCoins

/-- Ordinary bounded positive parts fill their entire sum interval. -/
private theorem bounded_parts (k m n : ℕ) (hk : 0 < k) (lo : m ≤ n) (hi : n ≤ k*m) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ≤ k) ∧ ∑ i, x i = n := by
  induction m generalizing n with
  | zero =>
    have : n=0 := by simpa using hi
    subst n
    exact ⟨Fin.elim0, (fun i => i.elim0), by simp⟩
  | succ m ih =>
    let d := min k (n-m)
    have dm : 0 < d ∧ d ≤ k ∧ d ≤ n-m := by
      dsimp [d]
      omega
    have rem : n-d ≤ k*m := by
      rw [Nat.mul_succ] at hi
      dsimp [d]
      have : m ≤ k*m := by nlinarith
      omega
    obtain ⟨x,hx,hs⟩ := ih (n-d) (by omega) rem
    exact ⟨Fin.cons d x, Fin.cases (by exact ⟨dm.1,dm.2.1⟩) hx,
      by rw [Fin.sum_univ_succ]; simpa [hs] using (show d+(n-d)=n by omega)⟩

/-- Descending factorial radices fill a full interval with exactly m divisors. -/
theorem radix_wide (k m n : ℕ) (hm : 0 < m) (mk : m ≤ k)
    (lo : m ≤ n) (hi : n ≤ ∑ j ∈ Finset.range m, k.descFactorial (j+1)) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ∣ k.factorial) ∧ ∑ i, x i = n := by
  induction m generalizing k n with
  | zero => omega
  | succ m ih =>
    by_cases small : n ≤ k*(m+1)
    · obtain ⟨x,hx,hs⟩ := bounded_parts k (m+1) n (by omega) lo small
      exact ⟨x,fun i => ⟨(hx i).1,Nat.dvd_factorial (hx i).1 (hx i).2⟩,hs⟩
    cases k with
    | zero => omega
    | succ k =>
      simp_rw [Nat.succ_descFactorial_succ] at hi
      rw [← Finset.mul_sum,Finset.sum_range_succ' (fun j => k.descFactorial j)] at hi
      simp only [Nat.descFactorial_zero] at hi
      have mpos : 0 < m := by
        by_contra hm
        have : m=0 := by omega
        subst m
        simp at hi
        simp only [Nat.mul_one,Nat.zero_add] at small
        omega
      let d := (n-1)%(k+1)+1
      let q := (n-1)/(k+1)
      have dpos : 0<d := by dsimp [d]; omega
      have dle : d ≤ k+1 := by
        have hlt : (n-1)%(k+1)<k+1 := Nat.mod_lt _ (by omega)
        dsimp [d]
        omega
      have he : d+(k+1)*q=n := by
        have := Nat.mod_add_div (n-1) (k+1)
        dsimp [d,q]
        omega
      have qlo : m ≤ q := by
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2
        rw [Nat.mul_succ] at small
        change m*(k+1) ≤ n-1
        rw [Nat.mul_comm]
        omega
      have qhi : q ≤ ∑ j ∈ Finset.range m, k.descFactorial (j+1) := by
        by_contra! h
        have hh : (k+1)*((∑ j ∈ Finset.range m, k.descFactorial (j+1))+1) ≤ (k+1)*q := Nat.mul_le_mul_left _ h
        omega
      obtain ⟨x,hx,hs⟩ := ih k q mpos (by omega) qlo qhi
      let y : Fin (m+1) → ℕ := Fin.cons d (fun i => (k+1)*x i)
      refine ⟨y,?_,?_⟩
      · intro i
        refine Fin.cases ⟨dpos,Nat.dvd_factorial dpos dle⟩ (fun i => ?_) i
        change 0 < (k+1)*x i ∧ (k+1)*x i ∣ (k+1).factorial
        rw [Nat.factorial_succ]
        exact ⟨Nat.mul_pos (Nat.succ_pos _) (hx i).1,Nat.mul_dvd_mul_left _ (hx i).2⟩
      · simpa [y,Fin.sum_univ_succ,← Finset.mul_sum,hs] using he

theorem radix (k m n : ℕ) (hm : 0<m) (mk : m≤k) (lo : m≤n) (hi : n≤k.descFactorial m) :
    ∃ x : Fin m → ℕ, (∀ i, 0 < x i ∧ x i ∣ k.factorial) ∧ ∑ i, x i = n :=
  radix_wide k m n hm mk lo (by
    have h := Finset.single_le_sum (s:=Finset.range m) (f:=fun j => k.descFactorial (j+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show m-1<m by omega))
    rw [show m-1+1=m by omega] at h
    exact hi.trans h)

/-- A block of factorial sums with its exact least common multiple. -/
theorem factorial_band_wide (k n : ℕ) (hk : 2 ≤ k)
    (lo : k.factorial + (k-1) ≤ n) (hi : n ≤ k.factorial + ∑ j ∈ Finset.range (k-1), k.descFactorial (j+1)) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ Finset.univ.lcm x = k.factorial := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one] at lo hi
    have hprod := Nat.factorial_mul_descFactorial (n:=k+1) (k:=k) (by omega)
    simp only [Nat.add_sub_cancel_left,Nat.factorial_one,Nat.one_mul] at hprod
    obtain ⟨x,hx,hs⟩ := radix_wide (k+1) k (n-(k+1).factorial) (by omega) (by omega)
      (by omega) (by omega)
    let y : Fin (k+1) → ℕ := Fin.cons (k+1).factorial x
    refine ⟨y,Fin.cases (Nat.factorial_pos _) (fun i => (hx i).1),?_,Nat.dvd_antisymm ?_ ?_⟩
    · rw [Fin.sum_univ_succ]
      change (k+1).factorial+∑ i, x i=n
      rw [hs]; omega
    · exact Finset.lcm_dvd (fun i _ => Fin.cases (dvd_refl _) (fun j => (hx j).2) i)
    · exact Finset.dvd_lcm (f:=y) (Finset.mem_univ (0 : Fin (k+1)))

theorem factorial_band (k n : ℕ) (hk : 2 ≤ k)
    (lo : k.factorial + (k-1) ≤ n) (hi : n ≤ 2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ Finset.univ.lcm x = k.factorial := by
  have hp := Nat.factorial_mul_descFactorial (n:=k) (k:=k-1) (Nat.sub_le ..)
  rw [show k-(k-1)=1 by omega,Nat.factorial_one,Nat.one_mul] at hp
  have h := Finset.single_le_sum (s:=Finset.range (k-1)) (f:=fun j => k.descFactorial (j+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show k-2<k-1 by omega))
  rw [show k-2+1=k-1 by omega,hp] at h
  exact factorial_band_wide k n hk lo (by omega)

end OMA.FactorialCoins
