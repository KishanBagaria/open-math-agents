import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

namespace OMA.S_oeis_a351876

def nonzeroDigitCube (k : ℕ) : ℕ :=
  ((Nat.digits 10 k).filter (fun d => d ≠ 0)).prod ^ 3

def iterNonzeroDigitCube (k : ℕ) : ℕ → ℕ
  | 0 => k
  | t + 1 => nonzeroDigitCube (iterNonzeroDigitCube k t)

end OMA.S_oeis_a351876

namespace OMA.A351876Basin
open OMA.S_oeis_a351876

private theorem trailing {m : ℕ} (hm : 0<m) :
    nonzeroDigitCube ((10*m)^3) = nonzeroDigitCube (m^3) := by
  simp only [mul_pow,nonzeroDigitCube,Nat.digits_base_pow_mul (by decide : 1<10) (pow_pos hm 3),
    List.filter_append]
  simp

private theorem terminal_digit {m : ℕ} (hm : 0<m) (h : nonzeroDigitCube m=1) :
    m%10=0 ∨ m%10=1 := by
  by_cases hz : m%10=0
  · exact Or.inl hz
  · right
    unfold nonzeroDigitCube at h
    rw [Nat.digits_def' (by decide : 1<10) hm,List.filter_cons] at h
    simp only [ne_eq, hz, not_false_eq_true, decide_true, if_true, List.prod_cons] at h
    by_contra ne
    have hd : 2≤m%10 := by omega
    let rest := ((Nat.digits 10 (m/10)).filter (fun d => d≠0)).prod
    change (m%10*rest)^3=1 at h
    have one : m%10*rest=1 := (Nat.pow_eq_one.mp h).resolve_right (by decide)
    have dv : m%10 ∣ 1 := ⟨rest,one.symm⟩
    exact (by have := Nat.eq_one_of_dvd_one dv; omega)

theorem balanced_root (m : ℕ) (hm : 0<m) (h : nonzeroDigitCube (m^3)=1) :
    m.factorization 2 = m.factorization 5 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hd : 10∣m
    · obtain ⟨k,rfl⟩ := hd
      have kp : 0<k := by omega
      have reduced :=  ih k (by omega) kp ((trailing kp).symm.trans h)
      have tw : (10:ℕ).factorization 2=1 := by decide +kernel
      have fv : (10:ℕ).factorization 5=1 := by decide +kernel
      simp [Nat.factorization_mul (by decide : (10:ℕ)≠0) kp.ne',tw,fv,reduced]
    · have last := terminal_digit (pow_pos hm 3) h
      rw [Nat.pow_mod] at last
      have table : ∀ i : Fin 10, i.val≠0 → ((i.val^3%10=0) ∨ (i.val^3%10=1)) →
          i.val%2≠0 ∧ i.val%5≠0 := by decide +kernel
      have T := table ⟨m%10,Nat.mod_lt _ (by decide)⟩ (fun e => hd (Nat.dvd_of_mod_eq_zero e)) last
      have D (p : ℕ) (hp : p∣10) (r : m%10%p≠0) : ¬ p∣m := by
        rw [Nat.mod_mod_of_dvd _ hp] at r
        exact fun dv => r (Nat.mod_eq_zero_of_dvd dv)
      rw [Nat.factorization_eq_zero_of_not_dvd (D 2 (by decide) T.1),
        Nat.factorization_eq_zero_of_not_dvd (D 5 (by decide) T.2)]

theorem two_step_balance (n : ℕ) (h : iterNonzeroDigitCube n 2 = 1) :
    let m := ((Nat.digits 10 n).filter (fun d => d≠0)).prod
    m.factorization 2 = m.factorization 5 := by
  apply balanced_root _ _ h
  apply Nat.pos_of_ne_zero
  simp

end OMA.A351876Basin
