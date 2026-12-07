import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.FloorSquaring

def advance (n : ℕ) : ℕ := n*(n/3)

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => advance (orbit n i)

lemma orbit_shift (n i : ℕ) : orbit (advance n) i = orbit n (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg advance ih

lemma orbit_add (n a b : ℕ) : orbit (orbit n a) b = orbit n (a+b) := by
  induction b with
  | zero => rfl
  | succ i ih => exact congrArg advance ih

private lemma lift_le (a b k : ℕ) (hab : a≤b) (h : a%3=b%3) (hu : a%3≠0)
    (hf : advance a ≡ advance b [MOD 3^k]) : a ≡ b [MOD 3^(k+1)] := by
  have d0 := (Nat.modEq_iff_dvd' hab).mp (show a ≡ b [MOD 3] from h)
  obtain ⟨d,hd⟩ := d0
  have he : b = a+3*d := by omega
  subst b
  have divstep : (a+3*d)/3 = a/3+d := by omega
  let c := a+3*(a/3+d)
  have hf' : advance (a+3*d) = advance a + d*c := by unfold advance c; rw [divstep]; ring
  have hdvd : 3^k ∣ d*c := by
    rw [hf'] at hf
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp hf
  have hcop : Nat.Coprime c (3^k) := by
    apply (show Nat.Prime 3 by decide).coprime_pow_of_not_dvd
    intro hc
    have hz := Nat.mod_eq_zero_of_dvd hc
    dsimp [c] at hz
    omega
  have hcanc : 3^k ∣ d := hcop.symm.dvd_of_dvd_mul_right hdvd
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_succ, Nat.mul_comm (3^k) 3]
  exact Nat.mul_dvd_mul_left _ hcanc

/-- Equal nonzero digit words of length k force the initial states to agree modulo 3^k. -/
theorem congruent_of_common_word (k a b : ℕ)
    (h : ∀i<k, orbit a i%3=orbit b i%3 ∧ orbit a i%3≠0) : a ≡ b [MOD 3^k] := by
  induction k generalizing a b with
  | zero => change a % 1 = b % 1; omega
  | succ k ih =>
    have h0 := h 0 (Nat.succ_pos _)
    change a%3=b%3 ∧ a%3≠0 at h0
    have hf := ih (advance a) (advance b) (fun i hi => by simpa only [orbit_shift] using h (i+1) (Nat.succ_lt_succ hi))
    rcases le_total a b with hab|hba
    · exact lift_le _ _ _ hab h0.1 h0.2 hf
    · exact (lift_le _ _ _ hba h0.1.symm (h0.1 ▸ h0.2) hf.symm).symm

/-- Positive seeds at least six strictly increase, whether or not they hit an integer. -/
lemma orbit_strict {n : ℕ} (hn : 6≤n) : StrictMono (orbit n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hlarge : ∀ i, 6≤orbit n i := by
    intro i
    induction i with
    | zero => exact hn
    | succ i ih =>
      change 6 ≤ orbit n i * (orbit n i / 3)
      have := Nat.mul_le_mul_left (orbit n i) (show 1≤orbit n i/3 by omega)
      omega
  have hl := hlarge k
  change orbit n k < orbit n k*(orbit n k/3)
  have := Nat.mul_le_mul_left (orbit n k) (show 2≤orbit n k/3 by omega)
  omega

/-- A window length determined by its later state always separates two survivor tails. -/
theorem distinguish {n : ℕ} (hn : 6≤n) {a b k : ℕ} (hab : a<b)
    (hsize : orbit n b < 3^k) (hnz : ∀ i<k, orbit n (a+i)%3≠0) :
    ∃ i<k, orbit n (a+i)%3 ≠ orbit n (b+i)%3 := by
  by_contra! h
  have eq := congruent_of_common_word k (orbit n a) (orbit n b) (fun i hi => by
    simp only [orbit_add]; exact ⟨h i hi, hnz i hi⟩)
  have hab' := orbit_strict hn hab
  change orbit n a%3^k=orbit n b%3^k at eq
  rw [Nat.mod_eq_of_lt (hab'.trans hsize), Nat.mod_eq_of_lt hsize] at eq
  omega

/-- The residues of a surviving positive seed cannot be eventually periodic. -/
theorem aperiodic {n : ℕ} (hn : 6≤n) (hu : ∀i, orbit n i % 3 ≠ 0)
    (a p : ℕ) (hp : 0<p) : ∃ i≥a, orbit n i%3 ≠ orbit n (i+p)%3 := by
  let b := a+p
  let k := orbit n b+1
  have size : orbit n b < 3^k := by
    have h2 : k < 2^k := Nat.lt_two_pow_self
    exact (show orbit n b < k by dsimp [k]; omega).trans_le (h2.le.trans (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨i, _, h⟩ := distinguish hn (show a<b by dsimp [b]; omega) size (fun i _ => hu _)
  exact ⟨a+i,by omega,by simpa [b,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h⟩

end OMA.FloorSquaring
