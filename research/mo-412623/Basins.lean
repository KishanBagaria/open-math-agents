import Inverse

namespace OMA.RecamanInverse
open OMA.S_mo_412623

private theorem one_digit {n : ℕ} (p : 0<n) (h : n<10) : len n=1 := by
  have lo := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) n).mpr (by simpa using (show 1≤n by omega))
  have hi := (Nat.digits_length_le_iff (k:=1) (by decide : 1<10) n).mpr (by simpa using h)
  change 0<len n at lo
  change len n≤1 at hi
  omega

theorem small_parent_unique {y x : ℕ} (hy : 0<y) (small : y<5) (hx : 0<x) :
    step x=y ↔ x=y := by
  have ly := one_digit hy (show y<10 by omega)
  have fy : step y=y := by
    change (if len y∣y then y/len y else _) = y
    simp [ly]
  refine ⟨?_,fun eq => eq ▸ fy⟩
  intro ste
  obtain ⟨d,dp,_,parents⟩ := division_predecessors y hy
  have yback := (parents y hy).mp ⟨by simp [ly],fy⟩
  have d1 : d=1 := by
    have a (t : ℕ) (h : y=y*t) : t=1 := by
      by_contra ne
      have eq : y*1=y*t := by simpa using h
      exact ne (Nat.eq_of_mul_eq_mul_left hy eq.symm)
    rcases yback with h|⟨h,_⟩
    · exact a d h
    · have := a (d+1) h;omega
  by_cases dx : len x∣x
  · have p := (parents x hx).mp ⟨dx,ste⟩
    rw [d1] at p
    norm_num at p
    omega
  · have e : x*len x=y := (show step x=x*len x from if_neg dx).symm.trans ste
    have pos : 0<len x := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).mpr (by simpa using (show 1≤x by omega))
    have bound := Nat.mul_le_mul_left x (show 1≤len x by omega)
    have lx := one_digit hx (by nlinarith only [e,bound,small])
    exact (dx (by simp [lx])).elim

private theorem step_positive {x : ℕ} (hx : 0<x) : 0<step x := by
  have hp : 0<len x := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).2
    (by simpa using (show 1≤x by omega))
  change 0<(if len x∣x then x/len x else x*len x)
  split
  next h => exact Nat.div_pos (Nat.le_of_dvd hx h) hp
  next => exact Nat.mul_pos hx hp

/-- The full backward orbits of 1,2,3,4 are singletons. -/
theorem small_basin {y x : ℕ} (hy : 0<y) (small : y<5) (hx : 0<x) (t : ℕ) :
    step^[t] x=y ↔ x=y := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih (step_positive hx), small_parent_unique hy small hx]

/-- A positive target has arbitrarily large positive ancestors exactly when it is at least five. -/
theorem unbounded_basin_iff (y : ℕ) (hy : 0<y) :
    (∀ M : ℕ, ∃ x > M, ∃ t : ℕ, step^[t] x=y) ↔ 5≤y := by
  constructor
  · by_contra! h
    obtain ⟨all,small⟩ := h
    obtain ⟨x,large,t,hit⟩ := all y
    have := (small_basin hy small (by omega) t).mp hit
    omega
  · intro enough M
    obtain ⟨x,hx,hit,_⟩ := arbitrarily_many_divisions y enough (M+1)
    have g : M+1<2^(M+1) := Nat.lt_two_pow_self
    have b := Nat.mul_le_mul_left (2^(M+1)) (show 1≤y by omega)
    exact ⟨x,by omega,M+1,hit⟩

end OMA.RecamanInverse
