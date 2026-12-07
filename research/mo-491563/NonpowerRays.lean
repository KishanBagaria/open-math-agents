import OMAReductions.R_mo_491563_R1
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OMA.Trinomial
open Finset Polynomial
open OMA.S_mo_491563

theorem central_as_coeff (R : Type) [CommRing R] (n : ℕ) :
    ((X^2 + X + 1 : R[X])^n).coeff n = (centralTrinomial n : R) := by
  classical
  rw [show (X^2 + X + 1 : R[X]) = (X^2+1)+X by ring, add_pow,
    ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, ← C_eq_natCast, coeff_mul_C]
  have term (j : ℕ) (hj : j ∈ range (n+1)) :
      (((X^2+1 : R[X])^j * X^(n-j)).coeff n) =
        if 2 ∣ j then (j.choose (j/2) : R) else 0 := by
    have h := mem_range.mp hj
    rw [coeff_mul_X_pow', if_pos (by omega), show n-(n-j)=j by omega]
    rw [show (X^2+1 : R[X])^j = expand R 2 ((X+1)^j) by simp,
      coeff_expand (by decide : 0 < 2), coeff_X_add_one_pow]
  unfold centralTrinomial
  push_cast
  calc
    _ = ∑ j ∈ range (n+1), if 2∣j then (j.choose (j/2):R)*(n.choose j:R) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [term j hj]
      split <;> simp
    _ = _ := by
      rw [← sum_filter]
      refine sum_bij' (fun j _ => j/2) (fun i _ => 2*i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter,mem_range] at *
        omega
      · intro i hi
        simp only [mem_filter,mem_range] at *
        exact ⟨by omega, dvd_mul_right _ _⟩
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        omega
      · intro i _
        omega
      · intro j hj
        obtain ⟨_, hd⟩ := mem_filter.mp hj
        rw [show 2*(j/2)=j by omega, mul_comm]

lemma nil_binomial {R : Type} [CommRing R] (a b : R) (nil : b^3=0) (n : ℕ) :
    (a+b)^(n+2) = a^(n+2) + (n+2:R)*a^(n+1)*b +
      ((n+2).choose 2:R)*a^n*b^2 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega, pow_succ (a+b), ih,
      Nat.choose_succ_succ (n+2) 1]
    push_cast
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
    simp only [pow_succ a]
    linear_combination ((↑((n+2).choose 2):R)*a^n) * nil

end OMA.Trinomial

namespace OMA.Trinomial
open Polynomial OMA.S_mo_491563

private noncomputable abbrev f27 : (ZMod 27)[X] := X^2+X+1

private theorem frobenius_nine (a b : (ZMod 27)[X]) :
    (a+3*b)^9 = a^9 := by
  have nil : (3*b)^3=0 := by
    rw [mul_pow, show (3:(ZMod 27)[X])^3=27 by ring]
    change C (27:ZMod 27) * _=0
    rw [show (27:ZMod 27)=0 by decide,map_zero,zero_mul]
  have e := nil_binomial a (3*b) nil 7
  have van : (27:(ZMod 27)[X])=0 := by
    change C (27:ZMod 27)=0
    rw [show (27:ZMod 27)=0 by decide,map_zero]
  norm_num [Nat.choose] at e
  calc (a+3*b)^9 = a^9 + 27*(a^8*b+12*a^7*b^2) := by rw [e]; ring
       _ = _ := by rw [van,zero_mul,add_zero]

theorem triple_stable (m : ℕ) : (centralTrinomial (27*m):ZMod 27)=centralTrinomial (9*m) := by
  let h : (ZMod 27)[X] := X^5+2*X^4+2*X^3+2*X^2+X
  have triple : f27^3=expand (ZMod 27) 3 f27 + 3*h := by
    simp only [f27,h,map_add,map_pow,expand_X,map_one]; ring
  have pw : f27^27=expand (ZMod 27) 3 (f27^9) := by
    change f27^(3*9 : ℕ)=expand (ZMod 27) 3 (f27^9)
    rw [pow_mul,triple,frobenius_nine,map_pow]
  rw [← central_as_coeff, ← central_as_coeff]
  change (f27^(27*m)).coeff _ = (f27^(9*m)).coeff _
  rw [pow_mul,pw,←map_pow,←pow_mul,show 27*m=3*(9*m) by omega,coeff_expand_mul' (by decide : 0<3)]

theorem ray_stable (m j : ℕ) :
    (centralTrinomial (9*m*3^j):ZMod 27) = centralTrinomial (9*m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 9*m*3^(j+1)=27*(m*3^j) by ring, triple_stable, ←mul_assoc, ih]

theorem forbidden_eighteen {u b e : ℕ} (h : (u:ZMod 27)=18) (he : 2≤e) : u≠b^e := by
  intro eqn
  rw [eqn,Nat.cast_pow] at h
  have nine : 3∣u := by
    have hu : u%27=18 := (ZMod.natCast_eq_natCast_iff' u 18 27).mp (eqn ▸ by simpa [Nat.cast_pow] using h)
    omega
  have hb := Nat.prime_three.dvd_of_dvd_pow (eqn ▸ nine)
  obtain ⟨c,rfl⟩ := hb
  by_cases et : e=2
  · subst e
    push_cast at h
    exact (show ∀z : ZMod 27, (3*z)^2≠18 by decide) _ h
  · have d : 27∣(3*c)^e := (pow_dvd_pow_of_dvd (show 3∣3*c from dvd_mul_right _ _) 3).trans (pow_dvd_pow _ (by omega))
    have h0 := (ZMod.natCast_eq_zero_iff _ 27).mpr d
    rw [Nat.cast_pow,h] at h0
    exact (by decide : (18:ZMod 27)≠0) h0

theorem two_nonpower_rays (j : ℕ) : ∀ b e : ℕ, 2≤e →
    centralTrinomial (45*3^j)≠b^e ∧ centralTrinomial (72*3^j)≠b^e := by
  have a : (centralTrinomial 45 : ZMod 27)=18 := by
    unfold centralTrinomial; rw [Nat.choose_eq_fast_choose]; decide +kernel
  have c : (centralTrinomial 72 : ZMod 27)=18 := by
    unfold centralTrinomial; rw [Nat.choose_eq_fast_choose]; decide +kernel
  intro b e he
  exact ⟨forbidden_eighteen ((ray_stable 5 j).trans a) he,
    forbidden_eighteen ((ray_stable 8 j).trans c) he⟩

end OMA.Trinomial
