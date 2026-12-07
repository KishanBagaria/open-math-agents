import Direct
import Mathlib.Data.Nat.Find

namespace OMA.RecamanBounds
open OMA.RecamanGrowth OMA.RecamanFirst

private theorem q_space {s j : ℕ} (slo : 1000≤s) (jlo : j+1≤s) (exp : s^143≤10^j) :
    2*(10*s^64+4)*(j+(10*s^64+4)*(j+1))<10^j := by
  have sp : 0<s := by omega
  have s1 : 1≤s^64 := Nat.one_le_pow _ _ sp
  have m : 10*s^64+4 ≤ s^65 := by
    rw [show s^65=s^64*s by ring]
    nlinarith [Nat.mul_le_mul_right (s^64) (show 14≤s by omega)]
  have mul := Nat.mul_le_mul m jlo
  have p66 : s^65*s=s^66 := by ring
  rw [p66] at mul
  have jpow : j≤s^66 := (show j≤s by omega).trans (by
    simpa using Nat.pow_le_pow_right sp (show 1≤66 by decide))
  have b : j+(10*s^64+4)*(j+1)≤2*s^66 := by omega
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left 2 m) b
  have simp_pow : 2*s^65*(2*s^66)=4*s^131 := by ring
  rw [simp_pow] at c
  have small : 4*s^131<s^132 := by
    rw [show s^132=s*s^131 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos sp _)
  exact (c.trans_lt small).trans_le ((Nat.pow_le_pow_right sp (by decide : 132≤143)).trans exp)

private theorem q_scale (w : ℕ) : 144*(w+3)+4 ≤ 10^(w+3) := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [show w+1+3=(w+3)+1 by omega,pow_succ]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem bounded_at_scale (x r : ℕ) (hx:0<x) (xlo:2≤digits x)
    (rp:3≤r) (start : digits x<10^(144*r-1)) :
    ∃ i, digits (trial x i) ∣ trial x i ∧ digits (trial x i) ≤ 2*10^(144*r+1) := by
  let s := 10^r
  let j := 144*r-1
  let k := j+2
  let y := s^64
  have high : 144*r+4 ≤ s := by
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le rp
    simpa [s,hw,Nat.add_comm w 3] using q_scale w
  have jk : k=144*r+1 := by dsimp [k,j];omega
  have kj : k=j+2 := rfl
  have slo : 1000≤s := Nat.pow_le_pow_right (by decide : 0<10) rp
  have ksmall : k+2≤s := by omega
  have odd : Odd k := by
    rw [jk]
    exact ⟨72*r,by ring⟩
  have jp : 0<j := by dsimp [j];omega
  have verylarge : s^143≤10^j := by
    dsimp [s,j]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have tiny : digits x<10^j := start
  have takeWindow (i : ℕ) (ilo : j ≤ i) (ihi : i ≤ k) :
      ∃ b a : ℕ, 10^i≤a ∧ a+4*y*i≤2*10^i ∧
        ∀ t≤4*y,digits (trial x (b+t))=a+t*i := by
    have ep := Nat.pow_le_pow_right (by decide : 0<10) ilo
    exact decimal_window x i y xlo (tiny.trans_le ep) (by omega)
      (q_space slo (by omega) (verylarge.trans ep))
  obtain ⟨b,a,_,ub,old₁⟩ := takeWindow j le_rfl (by omega)
  obtain ⟨c,z,_,uc,old₂⟩ := takeWindow (j+1) (by omega) (by omega)
  obtain ⟨d,u,lo,hi,latest⟩ := takeWindow k (by omega) le_rfl
  have eqT : 10^k=10*s^144 := by
    dsimp [s]
    rw [jk,pow_succ,←pow_mul,Nat.mul_comm r 144,Nat.mul_comm]
  have a1 : 10*s^144≤u := eqT ▸ lo
  have a2 : u+4*s^64*k≤20*s^144 := by
    change u+4*s^64*k ≤ 2*10^k at hi
    rw [eqT] at hi
    omega
  obtain ⟨t,f,g,h,ht,fp,gp,hp,fy,gy,hy,feq⟩ :=
    smooth_in_progression slo (by omega : 1≤k) ksmall odd a1 a2
  have mono := digits_trial_mono x hx
  have earlier (idx offset stride : ℕ) (sk : stride<k)
      (top : offset+4*y*stride≤2*10^stride)
      (ap : ∀ t≤4*y,digits (trial x (idx+t))=offset+t*stride) : idx+4*y<d+t := by
    by_contra! rev
    have cmp := mono rev
    change digits (trial x (d+t)) ≤ digits (trial x (idx+4*y)) at cmp
    rw [latest t ht,ap _ le_rfl] at cmp
    have gap := Nat.pow_le_pow_right (by decide : 0<10) (show stride+1≤k by omega)
    rw [pow_succ] at gap
    have pos := pow_pos (by decide : 0<10) stride
    omega
  have got := collect_three_factors (early₁:=earlier b a j (by omega) ub old₁)
    (early₂:=earlier c z (j+1) (by omega) uc old₂) old₁ old₂ fp gp hp fy gy hy
  refine ⟨d+t,?_,?_⟩
  · rw [latest t ht,feq];exact got
  · rw [latest t ht,jk] at *
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _).trans hi


set_option maxRecDepth 8000 in
/-- An explicit linear upper bound in the original digit length for the digit
length of a divisible multiplication-only state. -/
theorem bounded_first_division (x : ℕ) (hx : 0<x) :
    ∃ i, digits (trial x i) ∣ trial x i ∧
      digits (trial x i) ≤ 2*max (10^433) (10^146*digits x) := by
  by_cases xlo : 2≤digits x
  · let P := fun r : ℕ => 3≤r ∧ digits x<10^(144*r-1)
    have existsR : ∃ r, P r := by
      refine ⟨digits x+3,by omega,?_⟩
      have h := q_scale (digits x)
      have z := Nat.pow_le_pow_right (by decide : 0<10)
        (show digits x+3≤144*(digits x+3)-1 by omega)
      omega
    let r := Nat.find existsR
    have chosen : P r := Nat.find_spec existsR
    obtain ⟨i,hit,bound⟩ := bounded_at_scale x r hx xlo chosen.1 chosen.2
    refine ⟨i,hit,bound.trans (Nat.mul_le_mul_left 2 ?_)⟩
    by_cases tiny : r=3
    · rw [show 144*r+1=433 by omega]
      exact le_max_left _ _
    have rlo := chosen.1
    have prev : 10^(144*(r-1)-1)≤digits x := by
      by_contra! neg
      exact (Nat.find_min existsR (show r-1<r by omega)) ⟨by omega,neg⟩
    have add : 144*r+1 = 146+(144*(r-1)-1) := by omega
    rw [add,pow_add]
    exact (Nat.mul_le_mul_left _ prev).trans (le_max_right _ _)
  · have pos := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).2
      (by simpa using (show 1≤x by omega))
    change 0<digits x at pos
    have d1 : digits x=1 := by omega
    refine ⟨0,by change digits x∣x;rw [d1];exact one_dvd _,?_⟩
    change digits x ≤ 2*max (10^433) (10^146*digits x)
    have positive_power (e : ℕ) : 1≤(10:ℕ)^e := Nat.one_le_pow _ _ (by decide : 0<10)
    have low := positive_power 433
    have cmp : (10:ℕ)^433 ≤ max (10^433) (10^146*digits x) := le_max_left _ _
    exact d1.le.trans (low.trans (cmp.trans (Nat.le_mul_of_pos_left _ (by decide : 0<2))))

private theorem digit_shift {u j : ℕ} (hp : 0<u) : digits (u*10^j)=digits u+j := by
  have h := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) u).2 (by simpa using (show 1≤u by omega))
  change 0<digits u at h
  have lo := (Nat.lt_digits_length_iff (k:=digits u-1) (by decide : 1<10) u).1 (show digits u-1<digits u by omega)
  have hi := Nat.lt_base_pow_length_digits (m:=u) (by decide : 1<10)
  have gl := Nat.mul_le_mul_right (10^j) lo
  have gu := Nat.mul_lt_mul_of_pos_right hi (pow_pos (by decide : 0<10) j)
  rw [←pow_add] at gl gu
  have big := (Nat.lt_digits_length_iff (by decide : 1<10) _).2 gl
  have sml := (Nat.digits_length_le_iff (by decide : 1<10) _).2 gu
  change digits u-1+j<digits (u*10^j) at big
  change digits (u*10^j) ≤ digits u+j at sml
  omega


/-- Simultaneous explicit bounds on the digit count and the index of a division.
The second inequality yields O(D/log D) multiplications for D-digit seeds. -/
theorem bounded_wait (x : ℕ) (hx:0<x) :
    ∃ i, digits (trial x i) ∣ trial x i ∧
      digits (trial x i) ≤ 2*max (10^433) (10^146*digits x) ∧
      digits x+i*(Nat.log 10 (digits x)) ≤ digits (trial x i) := by
  obtain ⟨i,hit,bound⟩ := bounded_first_division x hx
  refine ⟨i,hit,bound,?_⟩
  let D := digits x
  let l := Nat.log 10 D
  have dp : 0<D := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).2
    (by simpa using (show 1≤x by omega))
  have growth : 10^l≤D := Nat.pow_le_of_le_log dp.ne' le_rfl
  change D+i*l ≤ digits (trial x i)
  clear hit bound
  induction i with
  | zero => simp [D,trial]
  | succ i ih =>
    have hd : D≤digits (trial x i) := digits_trial_mono x hx (show 0 ≤ i by omega)
    have up := Nat.le_length_digits_le 10 _ _ (Nat.mul_le_mul_left (trial x i) (growth.trans hd))
    change digits (trial x i*10^l) ≤ digits (trial x (i+1)) at up
    rw [digit_shift (trial_pos x hx i)] at up
    have old := ih
    rw [Nat.succ_mul]
    omega

#print axioms bounded_first_division
#print axioms bounded_wait
end OMA.RecamanBounds
