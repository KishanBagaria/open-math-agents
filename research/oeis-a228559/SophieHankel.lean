import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

namespace OMA.SophieHankel

/-- Indicator of the residue class used in both blocks of A228559. -/
def bit (i : ℕ) : ℤ := if (6*i+5).Prime ∧ (2*(6*i+5)+1).Prime then 1 else 0

def hankel (f : ℕ → ℤ) (s r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => f (s + i.val + j.val)

theorem zero_runs (r N : ℕ) : ∃ s ≥ N, ∀ i < r, bit (s+i) = 0 := by
  let F := (6*r+5).factorial
  let s := (N+1)*F
  have hf : 0 < F := Nat.factorial_pos _
  have hs : N < s := by dsimp [s]; nlinarith
  refine ⟨s, by omega, ?_⟩
  intro i hi
  have hq : 6*i+5 ∣ F := Nat.dvd_factorial (by omega) (by omega)
  have hd : 6*i+5 ∣ 6*(s+i)+5 := by
    rw [show 6*(s+i)+5 = 6*s + (6*i+5) by omega]
    exact dvd_add ((hq.trans (dvd_mul_left F (N+1))).trans (dvd_mul_left s 6)) (dvd_refl _)
  have hn : ¬(6*(s+i)+5).Prime := by
    intro h
    rcases h.eq_one_or_self_of_dvd (6*i+5) hd with h | h <;> omega
  simp [bit,hn]

/-- A 1 on the anti-diagonal preceded by zeros certifies a unit determinant. -/
theorem unit_of_run (f : ℕ → ℤ) (s r : ℕ)
    (hz : ∀ j < r, f (s+j) = 0) (ho : f (s+r) = 1) :
    IsUnit (hankel f s (r+1)).det := by
  let M := hankel f s (r+1)
  let A := M.submatrix id Fin.revPerm
  have hl : A.IsLowerTriangular := by
    intro i j hij
    change f (s + i.val + (r+1-(j.val+1))) = 0
    have h1 := i.isLt
    have h2 := j.isLt
    have h3 : i.val < j.val := hij
    rw [Nat.add_assoc]
    exact hz _ (by omega)
  have hd (i : Fin (r+1)) : A i i = 1 := by
    change f (s + i.val + (r+1-(i.val+1))) = 1
    have hi := i.isLt
    simpa only [show s + i.val + (r+1-(i.val+1)) = s+r by omega] using ho
  have hdet : A.det = 1 := by rw [Matrix.det_of_isLowerTriangular _ hl]; simp [hd]
  change (M.submatrix id Fin.revPerm).det = 1 at hdet
  rw [Matrix.det_permute'] at hdet
  exact IsUnit.of_mul_eq_one_right _ hdet

/-- Arbitrarily far nonzero entries and arbitrarily late zero runs produce
arbitrarily late unit Hankel minors in every positive order. -/
theorem all_orders (f : ℕ → ℤ) (binary : ∀ i, f i = 0 ∨ f i = 1)
    (zeros : ∀ r N, ∃ s ≥ N, ∀ i < r, f (s+i) = 0)
    (ones : ∀ N, ∃ i ≥ N, f i = 1) (r N : ℕ) :
    ∃ s ≥ N, IsUnit (hankel f s (r+1)).det := by
  classical
  obtain ⟨a,ha,hz⟩ := zeros r N
  obtain ⟨b,hb,h1⟩ := ones (a+r)
  have ex : ∃ j, f (a+r+j) = 1 := ⟨b-(a+r), by rwa [Nat.add_sub_of_le hb]⟩
  let k := Nat.find ex
  have hk : f (a+r+k) = 1 := Nat.find_spec ex
  refine ⟨a+k, by omega, unit_of_run _ _ _ ?_ ?_⟩
  · intro i hi
    by_cases hki : k+i < r
    · simpa [Nat.add_assoc] using hz (k+i) hki
    · have hm : k+i-r < k := by omega
      have hn := Nat.find_min ex hm
      have he : a+r+(k+i-r)=a+k+i := by omega
      rw [he] at hn
      exact (binary _).resolve_right hn
  · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk

theorem equivalence : (∀ N, ∃ i ≥ N, bit i = 1) ↔
    ∀ r N, ∃ s ≥ N, IsUnit (hankel bit s (r+1)).det := by
  constructor
  · exact all_orders bit (fun i => by unfold bit; split <;> simp) zero_runs
  · intro h N
    obtain ⟨s,hs,hu⟩ := h 0 N
    refine ⟨s,hs,?_⟩
    change IsUnit (hankel bit s 1).det at hu
    rw [Matrix.det_fin_one] at hu
    change IsUnit (bit (s+0+0)) at hu
    simp only [Nat.add_zero] at hu
    by_contra hn
    have hz : bit s = 0 := by unfold bit at *; split <;> simp_all
    simp [hz] at hu

/-- Each single leading nonzero determinant gives a Sophie Germain prime in
an explicit interval, from the last row alone. -/
theorem prime_in_dyadic_interval {r shift : ℕ} (h : (hankel bit shift (r+1)).det ≠ 0) :
    ∃ p, p.Prime ∧ (2*p+1).Prime ∧ 6*(shift+r)+5 ≤ p ∧ p ≤ 6*(shift+2*r)+5 := by
  let last : Fin (r+1) := ⟨r, by omega⟩
  have hn : ¬∀ j, hankel bit shift (r+1) last j = 0 := fun hz =>
    h (Matrix.det_eq_zero_of_row_eq_zero last hz)
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hn
  change bit (shift+r+j.val) ≠ 0 at hj
  unfold bit at hj
  split at hj
  next hp => exact ⟨_,hp.1,hp.2,by omega,by have := j.isLt; omega⟩
  next => contradiction

/-- Removing the two exceptional primes loses no tail of the set of Sophie Germain primes. -/
theorem unbounded_primes_iff_indicator :
    (∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (2*p+1).Prime) ↔ ∀ N, ∃ i ≥ N, bit i = 1 := by
  constructor
  · intro h N
    obtain ⟨p,hp,hprime,hsafe⟩ := h (6*N+7)
    have odd := hprime.eq_two_or_odd
    have hnot3 : p % 3 ≠ 0 := by
      intro he
      have hd := hprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
      omega
    have hnot1 : p % 3 ≠ 1 := by
      intro he
      have hd := hsafe.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (show (2*p+1)%3=0 by omega))
      omega
    have form : 6*(p/6)+5=p := by omega
    exact ⟨p/6,by omega,by simp [bit,form,hprime,hsafe]⟩
  · intro h N
    obtain ⟨i,hi,hb⟩ := h N
    unfold bit at hb
    split at hb
    next hpr => exact ⟨_,by omega,hpr⟩
    next => contradiction

theorem sophie_primes_iff_unit_minors :
    (∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (2*p+1).Prime) ↔
    ∀ r N, ∃ s ≥ N, IsUnit (hankel bit s (r+1)).det :=
  unbounded_primes_iff_indicator.trans equivalence

#print axioms sophie_primes_iff_unit_minors
#print axioms prime_in_dyadic_interval

end OMA.SophieHankel
