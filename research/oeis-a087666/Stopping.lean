import Runs
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

-- Definition from the official A087666 statement by @Dugongue.
namespace OMA.S_oeis_a087666

def b (n : ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) / 3
  | k + 1 => b n k * (⌊b n k⌋ : ℚ)

end OMA.S_oeis_a087666

namespace OMA.FloorSquaring
open OMA.S_oeis_a087666

lemma value_eq (n j : ℕ) : b n j = (orbit n j : ℚ)/3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [b, ih]
    have h := Rat.floor_natCast_div_natCast (orbit n j) 3
    rw [show ⌊((orbit n j : ℚ)/3)⌋ = ((orbit n j/3 : ℕ) : ℤ) from h]
    simp only [orbit,advance,Nat.cast_mul,Int.cast_natCast]
    ring

lemma den_one_iff (n j : ℕ) : (b n j).den=1 ↔ orbit n j%3=0 := by
  rw [value_eq]
  let m := orbit n j
  change ((m : ℚ)/3).den=1 ↔ m%3=0
  constructor
  · intro h
    have hi := (Rat.den_eq_one_iff _).mp h
    let z := ((m:ℚ)/3).num
    change (z:ℚ) = (m:ℚ)/3 at hi
    have heq : (z:ℚ)*3=m := by linarith
    have heq' : z*3=(m:ℤ) := by exact_mod_cast heq
    omega
  · intro h
    obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero h
    have heq : ((m:ℚ)/3)=(u:ℚ) := by rw [hu, Nat.cast_mul]; norm_num
    rw [heq]; exact Rat.den_natCast u

theorem first_integer {r s u : ℕ} (hr : 0<r) (hr' : r<3) (h : (r+r^s*u)%3=0) :
    (b (3+r+3^s*u) s).den=1 ∧ ∀ i<s, (b (3+r+3^s*u) i).den≠1 := by
  obtain ⟨last,early⟩:=first_hit hr hr' h
  exact ⟨(den_one_iff _ _).2 last,fun i hi he => early i hi ((den_one_iff _ _).1 he)⟩

end OMA.FloorSquaring
