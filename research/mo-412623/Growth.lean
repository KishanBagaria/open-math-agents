import OMAStatements.S_mo_412623
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.RecamanGrowth
open OMA.S_mo_412623

abbrev digits (x : ℕ) := (Nat.digits 10 x).length

/-- For a trial run we multiply at each step. We verify separately that the
division branch of Recamán's actual map cannot intervene. -/
def trial (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => trial x i * digits (trial x i)

private theorem length_step {x h : ℕ} (low : 10≤digits x) (high : digits x ≤ 10^h) :
    digits x < digits (x*digits x) ∧ digits (x*digits x) ≤ digits x+h := by
  have h1 := (Nat.lt_digits_length_iff (by decide : 1<10) x).1
    (show digits x-1 < digits x by omega)
  have h2 := Nat.lt_base_pow_length_digits (m:=x) (by decide : 1<10)
  constructor
  · apply (Nat.lt_digits_length_iff (by decide : 1<10) _).2
    have he : digits x = (digits x-1)+1 := by omega
    calc
      10^digits x = 10^(digits x-1)*10 := by conv_lhs => rw [he,pow_succ]
      _ ≤ _ := Nat.mul_le_mul h1 low
  · apply (Nat.digits_length_le_iff (by decide : 1<10) _).2
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right h2 (by omega : 0<digits x)).trans_le
      (Nat.mul_le_mul_left _ high)

private theorem len_corridor {x L h : ℕ} (low : 10≤digits x)
    (high : digits x + L*h ≤ 10^h) {i : ℕ} (il : i≤L) :
    digits x+i ≤ digits (trial x i) ∧ digits (trial x i) ≤ digits x+i*h := by
  induction i with
  | zero => simp [trial]
  | succ i ih =>
    obtain ⟨l,u⟩ := ih (by omega)
    have v := (Nat.mul_le_mul_right h (show i≤L by omega))
    have b := length_step (h:=h) (x:=trial x i) (by omega) (by omega)
    simp only [trial]
    rw [Nat.succ_mul]
    exact ⟨by omega,by omega⟩

/-- Reflect the earlier factors a to d-a. Divisibility by d is unchanged.
The coefficient b can carry the product of factors already reflected. -/
theorem reflect_dvd (d : ℕ) (a : ℕ → ℕ) (i b : ℕ) (h : ∀ j<i, a j≤d) :
    d ∣ b*(∏ j ∈ Finset.range i, a j) ↔
      d ∣ b*(∏ j ∈ Finset.range i, (d-a j)) := by
  induction i generalizing b with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have rearr (u v w : ℕ) : u*(v*w)=(u*w)*v := by ac_rfl
    rw [rearr b _ (a i),rearr b _ (d-a i), ih (b*a i) (fun j hj => h j (by omega))]
    let c := b*(∏ j ∈ Finset.range i,(d-a j))
    have hh := Nat.dvd_sub_iff_right (Nat.mul_le_mul_left c (h i (by omega))) (Nat.dvd_mul_left d c)
    rw [←Nat.mul_sub] at hh
    change d ∣ _ ↔ d ∣ _
    simp only [c] at hh
    exact (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh.symm)

private theorem trial_eq (x i : ℕ) : trial x i = x*(∏ j ∈ Finset.range i, digits (trial x j)) := by
  induction i with
  | zero => simp [trial]
  | succ i ih =>
    rw [trial,Finset.prod_range_succ,←Nat.mul_assoc,←ih]

private theorem prod_bound {i B : ℕ} (f : ℕ → ℕ) (bounds : ∀ j<i, 0<f j ∧ f j≤B) :
    0 < (∏ j ∈ Finset.range i,f j) ∧ (∏ j ∈ Finset.range i,f j) ≤ B^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨p,u⟩ := ih (fun j hj => bounds j (by omega))
    rw [Finset.prod_range_succ,pow_succ]
    exact ⟨Nat.mul_pos p (bounds i (by omega)).1,Nat.mul_le_mul u (bounds i (by omega)).2⟩


private theorem len_strict {x L h i j : ℕ} (low : 10≤digits x)
    (high : digits x+L*h≤10^h) (il : i≤L) (ji : j<i) :
    digits (trial x j)<digits (trial x i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    obtain ⟨lower,upper⟩ := len_corridor low high (i:=i) (by omega)
    have bound := Nat.mul_le_mul_right h (show i≤L by omega)
    have one := (length_step (h:=h) (x:=trial x i) (by omega) (by omega)).1
    change _ < digits (trial x i*digits (trial x i))
    rcases Nat.lt_or_eq_of_le (show j≤i by omega) with smaller|rfl
    · exact (ih (by omega) smaller).trans one
    · exact one

/-- Any division after i trial multiplications forces divisibility by the new
digit count after multiplication of the seed by a small positive integer. -/
theorem division_obstruction {x L h i : ℕ} (low : 10≤digits x)
    (high : digits x+L*h≤10^h) (il : i≤L)
    (division : digits (trial x i) ∣ trial x i) :
    ∃ c : ℕ, 0<c ∧ c≤(L*h)^i ∧ digits (trial x i)∣x*c := by
  let d := digits (trial x i)
  let f := fun j => digits (trial x j)
  have mono (j : ℕ) (hj : j<i) : f j<d := len_strict low high il hj
  have top := (len_corridor low high il).2
  have cap := Nat.mul_le_mul_right h il
  have b (j : ℕ) (hj : j<i) : 0<d-f j ∧ d-f j≤L*h := by
    have lower := (len_corridor low high (i:=j) (by omega)).1
    have upper := mono j hj
    change digits x+j≤f j at lower
    change d≤digits x+i*h at top
    omega
  obtain ⟨pos,size⟩ := prod_bound (fun j => d-f j) b
  refine ⟨_,pos,size,(reflect_dvd d f i x (fun j hj => (mono j hj).le)).mp ?_⟩
  change digits (trial x i) ∣ x*(∏ j ∈ Finset.range i, digits (trial x j))
  rw [←trial_eq];exact division

theorem prime_multiplication_run {x L h : ℕ} (prime : x.Prime)
    (low : 10≤digits x) (high : digits x+L*h≤10^h)
    (room : digits x+L*h<x) (span : 0<L*h) (small : (L*h)^L<digits x) :
    ∀ i<L, step^[i+1] x = step^[i] x * digits (step^[i] x) ∧ step^[i] x < step^[i+1] x := by
  have nd (i) (il : i<L) : ¬digits (trial x i)∣trial x i := by
    intro div
    obtain ⟨c,hc,bc,dc⟩ := division_obstruction low high il.le div
    obtain ⟨lo,hi⟩ := len_corridor low high il.le
    have mul := Nat.mul_le_mul_right h il.le
    have cp := (prime.coprime_iff_not_dvd.mpr
      (fun hh => by have h0 := Nat.le_of_dvd (show 0<digits (trial x i) by omega) hh; omega)).symm
    have val := Nat.le_of_dvd hc (cp.dvd_of_dvd_mul_left dc)
    have pow := Nat.pow_le_pow_right span il.le
    omega
  have orbit (i) (il : i≤L) : step^[i] x = trial x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      simp only [step,if_neg (nd i (by omega)),trial,digits]
  intro i il
  rw [orbit i il.le,orbit (i+1) il,trial]
  have lo := (len_corridor low high il.le).1
  have nonzero : 0<trial x i := by
    by_contra! z
    have h0 : trial x i=0 := by omega
    rw [h0] at lo
    change digits x+i ≤ 0 at lo
    omega
  exact ⟨rfl,by nlinarith [Nat.mul_le_mul_left (trial x i) (show 2≤digits (trial x i) by omega)]⟩

#print axioms prime_multiplication_run
end OMA.RecamanGrowth
