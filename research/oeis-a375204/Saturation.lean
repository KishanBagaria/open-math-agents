import OfficialChild
import Exceptions
import Mathlib.Data.ZMod.Basic

namespace OMA.ThreeSquareClasses
open OMA.S_oeis_a375204 OMA.ThreeSquareAubry

abbrev Bad (n : ℕ) := n<6*(a n).toNat^2
abbrev E7 (n : ℕ) := ∃ j:ℕ,n=3*4^j
abbrev E23 (n : ℕ) := ∃ j:ℕ,n=22*4^j ∨ n=43*4^j
abbrev NS7 (n : ℕ) := n%7=3 ∨ n%7=5 ∨ n%7=6
abbrev NS23 (n : ℕ) := ∀ b:ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]

theorem bad_descends {t n : ℕ} (pos : 0<t) (bad : Bad (t^2*n)) : Bad n := by
  by_contra! h
  exact (Nat.not_le_of_lt bad) (square_propagation n t pos 6 (by simpa only [Bad,not_lt] using h))

private theorem witness_good {n x : ℕ} (y z : ℤ) (eq : (n:ℤ)=(x:ℤ)^2+y^2+z^2) (small : 6*x^2≤n) :
    6*(a n).toNat^2 ≤ n := by
  classical
  have ex : ∃ k : ℕ, ∃ v w : ℤ, (n:ℤ)=(k:ℤ)^2+v^2+w^2 := ⟨x,y,z,eq⟩
  have lb := Nat.find_min' ex (show ∃ v w : ℤ, (n:ℤ)=(x:ℤ)^2+v^2+w^2 from ⟨y,z,eq⟩)
  have val : (a n).toNat=Nat.find ex := by simp [a,dif_pos ex]
  rw [val];exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lb 2)).trans small

private theorem seven_of_unit {s:ℕ} (h:¬7∣s) : NS7 (s^2*3) := by
  have nz : s%7≠0 := by omega
  unfold NS7
  rw [sq,Nat.mul_mod (s*s) 3,Nat.mul_mod s s]
  have bound : s%7<7 := Nat.mod_lt _ (by decide)
  interval_cases w : s%7 <;> norm_num at *

private theorem twenty_three_of_unit {s d:ℕ} (h:¬23∣s) (hd:d=22 ∨ d=43) : NS23 (s^2*d) := by
  have nz : (s:ZMod 23)≠0 := fun e => h ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have table : ∀ u v : ZMod 23, u≠0 → u^2*22≠v*v ∧ u^2*43≠v*v := by decide
  intro b eb
  have cast := (ZMod.intCast_eq_intCast_iff _ _ 23).mpr eb
  push_cast at cast
  rcases hd with rfl|rfl
  · exact (table _ (b:ZMod 23) nz).1 (by simpa using cast)
  · exact (table _ (b:ZMod 23) nz).2 (by simpa using cast)

theorem bad_three_square (s : ℕ) (pos : 0<s) (bad : Bad (s^2*3)) : E7 (s^2*3) := by
  by_cases dv : 7∣s
  · obtain ⟨c,rfl⟩ := dv
    have small : 6*(a 147).toNat^2≤147 := witness_good (x:=1) 5 11 (by norm_num) (by decide)
    have e : (7*c)^2*3=c^2*147 := by ring
    rw [e] at bad
    exact ((Nat.not_le_of_lt (bad_descends (by omega) bad)) small).elim
  · exact (OMA.ThreeSquareExceptions.exact_seven_exceptions _ (seven_of_unit dv)).mp bad

theorem bad_axis_square (s d : ℕ) (pos : 0<s) (hd : d=22 ∨ d=43) (bad : Bad (s^2*d)) : E23 (s^2*d) := by
  by_cases dv : 23∣s
  · obtain ⟨c,rfl⟩ := dv
    have small : 6*(a (529*d)).toNat^2≤529*d := by
      rcases hd with rfl|rfl
      · exact witness_good (x:=3) 35 102 (by norm_num) (by decide)
      · exact witness_good (x:=3) 63 137 (by norm_num) (by decide)
    have e : (23*c)^2*d=c^2*(529*d) := by ring
    rw [e] at bad
    exact ((Nat.not_le_of_lt (bad_descends (by omega) bad)) small).elim
  · exact (OMA.Axis23Cert.exact_mod23 _ (twenty_three_of_unit dv hd)).mp bad

private theorem dyadic {d t j:ℕ} : t^2*(d*4^j)=(t*2^j)^2*d := by
  rw [mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul];ring

theorem saturated_seven (n t : ℕ) (pos : 0<t) (res : NS7 n) :
    Bad (t^2*n) ↔ E7 (t^2*n) := by
  constructor
  · intro h
    obtain ⟨j,rfl⟩ := (OMA.ThreeSquareExceptions.exact_seven_exceptions n res).mp (bad_descends pos h)
    rw [dyadic] at h ⊢; exact bad_three_square _ (by positivity) h
  · rintro ⟨j,eq⟩
    have r : NS7 (3*4^j) := by
      have t := seven_of_unit (s:=2^j) (by exact fun k => (by decide : ¬(7:ℕ)∣2) ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7)) k))
      rwa [←pow_mul,Nat.mul_comm j 2,pow_mul,Nat.mul_comm] at t
    rw [eq];exact (OMA.ThreeSquareExceptions.exact_seven_exceptions _ r).mpr ⟨j,rfl⟩

theorem saturated_twenty_three (n t : ℕ) (pos : 0<t) (res : NS23 n) :
    Bad (t^2*n) ↔ E23 (t^2*n) := by
  constructor
  · intro h
    obtain ⟨j,eq|eq⟩ := (OMA.Axis23Cert.exact_mod23 n res).mp (bad_descends pos h)
    · rw [eq,dyadic] at h ⊢;exact bad_axis_square _ _ (by positivity) (Or.inl rfl) h
    · rw [eq,dyadic] at h ⊢;exact bad_axis_square _ _ (by positivity) (Or.inr rfl) h
  · rintro ⟨j,eq|eq⟩
    · rw [eq];exact (OMA.ThreeSquareAxisBases.axes_are_exceptions j).1
    · rw [eq];exact (OMA.ThreeSquareAxisBases.axes_are_exceptions j).2

end OMA.ThreeSquareClasses

#print axioms OMA.ThreeSquareClasses.saturated_seven
#print axioms OMA.ThreeSquareClasses.saturated_twenty_three
