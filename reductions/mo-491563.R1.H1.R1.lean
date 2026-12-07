import OMAReductions.R_mo_491563_R1
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Sun's central-trinomial perfect-power conjecture (MO 491563). For every n≥1,
(-4)^n T_n ≡ -2(n+1) Catalan(n-1) modulo 27. We obtain the congruence
from (X-1)^2+3X, nilpotence of 3X, and the central-binomial recurrence.
Krattenthaler and Müller, arXiv:1308.2856, §10, give a related modulo-27
generating function. The modulo-three digit criterion is due to Deutsch
and Sagan. The result includes the earlier desk subfamily of @zhoubobby.
Credit: @KishanBagaria.
Uses: #680693.
-/

namespace OMA.R_mo_491563_R1_H1_R1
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

theorem central_truncated (n : ℕ) :
    ((-1 : ZMod 27)^(n+2))*(centralTrinomial (n+2) : ZMod 27) =
      ((n+2).centralBinom : ZMod 27) - 3*(n+2)*(n+1).centralBinom +
        9*((n+2).choose 2)*n.centralBinom := by
  have diag (m j : ℕ) : ((((X-1 : (ZMod 27)[X])^2)^m * X^j).coeff (m+j)) =
      (-1 : ZMod 27)^m * m.centralBinom := by
    rw [coeff_mul_X_pow, ← pow_mul, show (X-1 : (ZMod 27)[X])=X+C (-1) by simp [sub_eq_add_neg],
      coeff_X_add_C_pow, show 2*m-m=m by omega, Nat.centralBinom]
  rw [← central_as_coeff, show (X^2+X+1 : (ZMod 27)[X])=(X-1)^2+(3: (ZMod 27)[X])*X by ring,
    nil_binomial _ _ (by rw [mul_pow]; norm_num; change C (27 : ZMod 27) * _ = 0; rw [show (27:ZMod 27)=0 by decide, map_zero, zero_mul])]
  simp only [coeff_add]
  have p0 := diag (n+2) 0
  have p1 := diag (n+1) 1
  have p2 := diag n 2
  simp only [pow_zero, mul_one, add_zero] at p0
  have h1 (a : (ZMod 27)[X]) :
      (((n:(ZMod 27)[X])+2) * a * (3 * X)) = C ((n+2 : ZMod 27)*3) * (a*X^1) := by
    simp only [map_mul, map_add, map_natCast, map_ofNat, pow_one]; ring
  have h2 (a : (ZMod 27)[X]) :
      (((n+2).choose 2) : (ZMod 27)[X]) * a * (3*X)^2 =
        C (((n+2).choose 2 : ZMod 27)*9) * (a*X^2) := by
    simp only [map_mul, map_natCast, map_ofNat]; ring
  rw [h1, h2, coeff_C_mul, coeff_C_mul, p0, p1, p2]
  have sign : ((-1:ZMod 27)^n)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp only [pow_succ (-1:ZMod 27)]
  linear_combination (↑(n+2).centralBinom - 3*(↑n+2)*↑(n+1).centralBinom +
        9*↑((n+2).choose 2)*↑n.centralBinom)*sign

theorem assemble (k t x y z : ZMod 27)
    (ht : 2*t=k*(k-1)) (hx : k*x=(4*k-2)*y) (hy : (k-1)*y=(4*k-6)*z) :
    (1+3*k+9*t)*(x-3*k*y+9*t*z) = x-6*y := by
  have half : (14 : ZMod 27)*2=1 := by decide
  have ht' : t=14*k*(k-1) := by
    calc t = (14*2)*t := by rw [half, one_mul]
         _ = _ := by linear_combination 14*ht
  subst t
  linear_combination (norm := ring_nf) (3+9*14*(k-1))*hx + 9*(k-1)*hy
  simp [show (729:ZMod 27)=0 by decide, show (216:ZMod 27)=0 by decide, show (864:ZMod 27)=0 by decide, show (15660:ZMod 27)=0 by decide, show (378:ZMod 27)=0 by decide, show (31374:ZMod 27)=0 by decide, show (15876:ZMod 27)=0 by decide, show (243:ZMod 27)=0 by decide, show (54:ZMod 27)=0 by decide]

theorem central_binomial_congruence (n : ℕ) :
    ((-4:ZMod 27)^(n+1)) * (centralTrinomial (n+1):ZMod 27) =
    ((n+1).centralBinom : ZMod 27) - 6*n.centralBinom := by
  cases n with
  | zero => decide
  | succ n =>
    let k : ZMod 27 := ↑n+2
    let t : ZMod 27 := ((n+2).choose 2 : ℕ)
    have t_nat : (n+2)*(n+1)=(n+2).choose 2*2 := by
      simpa using Nat.add_one_mul_choose_eq (n+1) 1
    have ht : 2*t=k*(k-1) := by
      dsimp [k,t]
      have := congrArg (fun s:ℕ => (s:ZMod 27)) t_nat
      push_cast at this
      linear_combination -this
    have hx : k*(n+2).centralBinom=(4*k-2)*(n+1).centralBinom := by
      have := congrArg (fun s:ℕ => (s:ZMod 27)) (Nat.succ_mul_centralBinom_succ (n+1))
      push_cast at this
      dsimp [k]
      linear_combination this
    have hy : (k-1)*(n+1).centralBinom=(4*k-6)*n.centralBinom := by
      have := congrArg (fun s:ℕ => (s:ZMod 27)) (Nat.succ_mul_centralBinom_succ n)
      push_cast at this
      dsimp [k]
      linear_combination this
    have pw : (4:ZMod 27)^(n+2) = 1+3*k+9*t := by
      have e := nil_binomial (1:ZMod 27) 3 (by decide) n
      norm_num at e
      dsimp [k,t]
      linear_combination e
    change (-4:ZMod 27)^(n+2)*_ = _
    rw [show (-4:ZMod 27)=4*(-1) by decide, mul_pow, mul_assoc, central_truncated, pw]
    exact assemble k t _ _ _ ht hx hy

theorem central_catalan_congruence (n : ℕ) :
    (-(4:ℤ))^(n+1) * (centralTrinomial (n+1) : ℤ) ≡
    -2*(n+2)*((n.centralBinom / (n+1) : ℕ) : ℤ) [ZMOD 27] := by
  let q := n.centralBinom / (n+1)
  have qeq : (n+1)*q=n.centralBinom := Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have next : (n+1).centralBinom = 2*(2*n+1)*q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<n+1 by omega)
    rw [Nat.succ_mul_centralBinom_succ, ←qeq]
    ring
  apply (ZMod.intCast_eq_intCast_iff _ _ 27).mp
  push_cast
  change (-4:ZMod 27)^(n+1)*(centralTrinomial (n+1):ZMod 27) = -2*(↑n+2)*(q:ZMod 27)
  rw [central_binomial_congruence, next, ←qeq]
  push_cast
  ring

theorem exact_test (n : ℕ) (P : ℕ) (hp : P ∣ 27) :
    P ∣ centralTrinomial (n+1) ↔ P ∣ (n+2)*(n.centralBinom/(n+1)) := by
  have eqn := (central_catalan_congruence n).of_dvd (show (P:ℤ)∣27 by exact_mod_cast hp)
  have a : IsCoprime (-(4:ℤ)) (P:ℤ) := by
    apply IsCoprime.of_isCoprime_of_dvd_right (y := (27:ℤ))
    · exact ⟨-7,-1,by decide⟩
    · exact_mod_cast hp
  have b : IsCoprime (-2:ℤ) (P:ℤ) := by
    apply IsCoprime.of_isCoprime_of_dvd_right (y := (27:ℤ))
    · exact ⟨13,1,by decide⟩
    · exact_mod_cast hp
  have h := eqn.dvd_iff
  rw [show (-2:ℤ)*(↑n+2)*↑(n.centralBinom/(n+1)) =
     (-2:ℤ)*↑((n+2)*(n.centralBinom/(n+1))) by push_cast; ring] at h
  have lx : ∀ x y : ℤ, IsCoprime x (P:ℤ) → (((P:ℤ)∣x*y) ↔ ((P:ℤ)∣y)) := by
    intro x y cop
    exact ⟨fun h => cop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
  rw [lx _ _ (a.pow_left), lx _ _ b] at h
  exact_mod_cast h

lemma nine_unit (j : ℕ) : (-4:ZMod 27)^j *9 = if j%2=0 then 9 else 18 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, mul_right_comm, ih]
    split_ifs with h h' h'
    · omega
    · decide
    · decide
    · omega

theorem square_residue (n b : ℕ) (hp : 3 ∣ b)
    (hn : ¬27 ∣ (n+2)*(n.centralBinom/(n+1)))
    (eqn : centralTrinomial (n+1)=b^2) :
    ((n+2)*(n.centralBinom/(n+1)))%27 = if (n+1)%2=0 then 9 else 18 := by
  let D := (n+2)*(n.centralBinom/(n+1))
  have z : ¬(b:ZMod 27)^2=0 := by
    intro h
    apply hn
    apply (exact_test n 27 (dvd_refl _)).mp
    rw [eqn, ← ZMod.natCast_eq_zero_iff, Nat.cast_pow]
    exact h
  obtain ⟨a, rfl⟩ := hp
  have classification : ∀ t : ZMod 27, (3*t)^2=0 ∨ (3*t)^2=9 := by decide
  have nine : (3*(a:ZMod 27))^2=9 := (classification a).resolve_left (by simpa using z)
  have congrI : (-(4:ℤ))^(n+1)*(centralTrinomial (n+1):ℤ) ≡ -2*(D:ℤ) [ZMOD 27] := by
    simpa only [D,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc] using central_catalan_congruence n
  have congr := (ZMod.intCast_eq_intCast_iff _ _ 27).mpr congrI
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast] at congr
  rw [eqn] at congr
  push_cast at congr
  rw [nine, nine_unit] at congr
  have hD : (D:ZMod 27) = if (n+1)%2=0 then 9 else 18 := by
    have forced : ∀ x : ZMod 27, (9 = -2*x → x=9) ∧ (18 = -2*x → x=18) := by decide
    by_cases h : (n+1)%2=0
    · rw [if_pos h] at congr ⊢
      apply (forced _).1
      exact congr
    · rw [if_neg h] at congr ⊢
      apply (forced _).2
      exact congr
  change D%27=_
  by_cases h : (n+1)%2=0
  · rw [if_pos h] at hD ⊢
    exact (ZMod.natCast_eq_natCast_iff' D 9 27).mp hD
  · rw [if_neg h] at hD ⊢
    exact (ZMod.natCast_eq_natCast_iff' D 18 27).mp hD


/-- The 3-adic unit branch, identified from the index alone. -/
def H1 : Prop := ∀ n b e : ℕ, 0<n → 1<e →
    ¬3∣(n+2)*(n.centralBinom/(n+1)) → centralTrinomial (n+1) ≠ b^e

/-- The branch with at least three factors of 3, also identified from the index. -/
def H2 : Prop := ∀ n b e : ℕ, 0<n → 1<e →
    27∣(n+2)*(n.centralBinom/(n+1)) → centralTrinomial (n+1) ≠ b^e

/-- At exact 3-adic valuation two there is only a normalized square problem.
The parity-dependent residue discards one of the two unit residues modulo 3. -/
def H3 : Prop := ∀ n a : ℕ, 0<n →
    ((n+2)*(n.centralBinom/(n+1)))%27 = (if (n+1)%2=0 then 9 else 18) →
    centralTrinomial (n+1)/9 ≠ a^2

theorem main : H1 → H2 → H3 → OMA.R_mo_491563_R1.H1 := by
  intro unit deep square N b e hN he eqn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N≠0 by omega)
  have hn : 0<n := by omega
  by_cases hp : 3∣(n+2)*(n.centralBinom/(n+1))
  · by_cases hd : 27∣(n+2)*(n.centralBinom/(n+1))
    · exact deep n b e hn he hd eqn
    have three : 3∣b^e := eqn ▸ (exact_test n 3 (by decide)).mpr hp
    have hb : 3∣b := Nat.prime_three.dvd_of_dvd_pow three
    have e2 : e=2 := by
      by_contra hh
      have le : 3≤e := by omega
      apply hd
      apply (exact_test n 27 (dvd_refl _)).mp
      rw [eqn]
      exact (show 27 ∣ b^3 from pow_dvd_pow_of_dvd hb 3).trans (pow_dvd_pow _ le)
    subst e
    have r := square_residue n b hb hd eqn
    obtain ⟨a,rfl⟩ := hb
    apply square n a hn r
    rw [eqn, mul_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0<9)

  · exact unit n b e hn he hp eqn

end OMA.R_mo_491563_R1_H1_R1
