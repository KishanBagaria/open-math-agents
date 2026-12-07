import OMAStatements.S_mo_412623
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Immediate predecessors and backward orbits for the digit-count map of
Bernardo Recamán Santos, MathOverflow 412623. Credit: @KishanBagaria. -/
namespace OMA.RecamanInverse
open OMA.S_mo_412623 Finset
abbrev len (x : ℕ) := (Nat.digits 10 x).length

private theorem len_eq {x d : ℕ} (pos : 0<d) :
    len x=d ↔ 10^(d-1)≤x ∧ x<10^d := by
  rw [←Nat.lt_digits_length_iff (by decide : 1<10),←Nat.digits_length_le_iff (by decide : 1<10)]
  change len x=d ↔ d-1<len x ∧ len x≤d
  omega

theorem square_lt_tenpow (d : ℕ) : (d+1)^2<10^(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [pow_succ (10:ℕ) (d+1)]
    nlinarith only [ih, Nat.zero_le (d*d)]

private theorem first_band (y : ℕ) :
    ∃ d : ℕ, 0<d ∧ y*d<10^d ∧ ∀ t<d, 0<t → 10^t≤y*t := by
  let P := fun d : ℕ => 0<d ∧ y*d<10^d
  have existsD : ∃ d, P d := ⟨y+1,by dsimp [P]; exact ⟨by omega,by nlinarith only [square_lt_tenpow y]⟩⟩
  let d := Nat.find existsD
  have h : P d := Nat.find_spec existsD
  refine ⟨d,h.1,h.2,fun t ht pt => ?_⟩
  by_contra! no
  exact (Nat.find_min existsD ht) ⟨pt,no⟩

/-- Every positive y has a division predecessor. All such predecessors are
y*d and (possibly) y*(d+1), where d is the first allowed digit length. -/
theorem division_predecessors (y : ℕ) (hy : 0<y) :
    ∃ d : ℕ, 0<d ∧ len (y*d)=d ∧
      ∀ x : ℕ, 0<x → (len x ∣ x ∧ step x=y ↔
        x=y*d ∨ x=y*(d+1) ∧ 10^d≤y*(d+1)) := by
  obtain ⟨d,dp,lt,prior⟩ := first_band y
  have low : 10^(d-1)≤y*d := by
    by_cases one : d=1
    · simpa [one] using (show 1≤y by omega)
    · exact (prior (d-1) (by omega) (by omega)).trans (Nat.mul_le_mul_left y (by omega))
  have eq := (len_eq dp).mpr ⟨low,lt⟩
  have twice : y*(d+1) < 10^(d+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left y (show d+1≤2*d by omega)
    nlinarith
  have no_larger (e : ℕ) (he : d+2≤e) : y*e<10^(e-1) := by
    induction e, he using Nat.le_induction with
    | base =>
      have h := Nat.mul_le_mul_left y (show d+2≤3*d by omega)
      rw [show d+2-1=d+1 by omega,pow_succ];nlinarith
    | succ e he ih =>
      have h := Nat.mul_le_mul_left y (show e+1≤2*e by omega)
      have pow : (10:ℕ)^e=10^(e-1)*10 := by
        conv_lhs => rw [show e=(e-1)+1 by omega,pow_succ]
      rw [Nat.add_sub_cancel,pow]; nlinarith
  refine ⟨d,dp,eq,fun x hx => ?_⟩
  constructor
  · rintro ⟨dvd,st⟩
    have epos : 0<len x := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).mpr (by simpa using (show 1≤x by omega))
    have val : x=y*len x := by
      rw [show step x=x/len x by simp [step,len] at dvd ⊢; simp_all] at st
      rw [←st,Nat.div_mul_cancel dvd]
    have band := (len_eq (x:=x) epos).mp rfl
    have nd : d≤len x := by
      by_contra! smaller
      have := prior (len x) smaller epos
      omega
    have bound : len x≤d+1 := by
      by_contra! larger
      have := no_larger (len x) (by omega)
      omega
    rcases (show len x=d ∨ len x=d+1 by omega) with v|v
    · exact Or.inl (v ▸ val)
    · right
      rw [v] at val band
      exact ⟨val,by simpa only [Nat.add_sub_cancel,←val] using band.1⟩
  · have back (t : ℕ) (tp : 0<t) (e : len (y*t)=t) : len (y*t)∣y*t ∧ step (y*t)=y := by
      have div : t∣y*t := dvd_mul_left _ _
      refine ⟨by rw [e]; exact div,?_⟩
      change (if len (y*t) ∣ y*t then y*t/len (y*t) else _) = y
      rw [e,if_pos div,Nat.mul_div_cancel _ tp]
    rintro (rfl|⟨rfl,large⟩)
    · exact back d dp eq
    · exact back (d+1) (by omega) ((len_eq (by omega)).mpr ⟨by simpa using large,twice⟩)

private theorem mul_strict : StrictMono (fun x : ℕ => x*len x) := by
  intro a b hab
  have hb : 0<len b := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) b).mpr (by simp;omega)
  exact (Nat.mul_le_mul_left a (Nat.le_length_digits_le 10 _ _ hab.le)).trans_lt (Nat.mul_lt_mul_of_pos_right hab hb)

/-- The whole map has at most three positive immediate predecessors per target. -/
theorem at_most_three (y : ℕ) (hy : 0<y) : ∃ A : Finset ℕ, A.card≤3 ∧
    ∀ x : ℕ, 0<x → (step x=y ↔ x∈A) := by
  classical
  obtain ⟨d,dp,ed,all⟩ := division_predecessors y hy
  let B : Finset ℕ := if 10^d≤y*(d+1) then {y*d,y*(d+1)} else {y*d}
  have bi (x) (hx : 0<x) : len x∣x ∧ step x=y ↔ x∈B := by
    rw [all x hx]
    by_cases h : 10^d≤y*(d+1) <;> simp [B,h]
  have card : B.card ≤ 2 := by
    dsimp [B]; split
    · exact (card_insert_le ..).trans (by simp)
    · simp
  by_cases add : ∃ a, ¬len a∣a ∧ a*len a=y
  · obtain ⟨a,na,ea⟩ := add
    refine ⟨insert a B,(card_insert_le ..).trans (by omega),fun x hx => ?_⟩
    rw [mem_insert,←bi x hx]
    by_cases h : len x∣x
    · exact ⟨fun v => Or.inr ⟨h,v⟩,fun v => v.elim (fun he => (na (he ▸ h)).elim) And.right⟩
    · have st : step x=x*len x := if_neg h
      rw [st]
      simp only [h,false_and,or_false]
      constructor
      · intro v;exact mul_strict.injective (v.trans ea.symm)
      · rintro rfl;exact ea
  · refine ⟨B,by omega,fun x hx => ?_⟩
    rw [←bi x hx]
    constructor
    · intro eq
      by_contra! opp
      have h : ¬len x∣x := fun v => opp v eq
      exact add ⟨x,h,(show step x=x*len x from if_neg h) ▸ eq⟩
    · exact And.right

/-- Even a prescribed endpoint admits arbitrarily long consecutive divisions. -/
theorem large_parent (y : ℕ) (h : 5≤y) :
    ∃ x : ℕ, 2*y≤x ∧ len x∣x ∧ step x=y := by
  obtain ⟨d,dp,ed,parents⟩ := division_predecessors y (by omega)
  by_cases one : d=1
  · have small := ((len_eq dp).mp ed).2
    rw [one] at small
    norm_num at small
    refine ⟨y*2,by omega,?_⟩
    apply (parents _ (by omega)).mpr
    right; rw [one]; norm_num; omega
  · have grow := Nat.mul_le_mul_left y (show 2≤d by omega)
    exact ⟨y*d,by omega,(parents _ (Nat.mul_pos (by omega) dp)).mpr (Or.inl rfl)⟩

theorem arbitrarily_many_divisions (y : ℕ) (h : 5≤y) (k : ℕ) :
    ∃ x : ℕ, 2^k*y ≤ x ∧ step^[k] x=y ∧
      ∀ i<k, len (step^[i] x) ∣ step^[i] x := by
  induction k with
  | zero => exact ⟨y,by simp, rfl,by simp⟩
  | succ k ih =>
    obtain ⟨a,high,ea,seq⟩ := ih
    have one : 1≤2^k := Nat.one_le_pow _ _ (by decide)
    have bound := Nat.mul_le_mul_right y one
    obtain ⟨x,gx,dx,sx⟩ := large_parent a (by omega)
    refine ⟨x,?_,?_,?_⟩
    · rw [pow_succ]; nlinarith only [high,gx]
    · rw [Function.iterate_succ_apply,sx,ea]
    · intro i hi; cases i with
      | zero => exact dx
      | succ i => rw [Function.iterate_succ_apply,sx]; exact seq i (by omega)

/-- These are exactly the windows where the division branch has two parents. -/
theorem double_division_iff (y : ℕ) (hy : 0<y) :
    (∃ x z : ℕ, 0<x ∧ x<z ∧ len x∣x ∧ step x=y ∧ len z∣z ∧ step z=y) ↔
      ∃ d : ℕ, 0<d ∧ y*d<10^d ∧ 10^d≤y*(d+1) := by
  constructor
  · rintro ⟨x,z,xp,xz,dx,sx,dz,sz⟩
    obtain ⟨d,dp,ed,all⟩ := division_predecessors y hy
    have xmem := (all x xp).mp ⟨dx,sx⟩
    have zmem := (all z (by omega)).mp ⟨dz,sz⟩
    exact ⟨d,dp,((len_eq dp).mp ed).2,by rcases xmem with h|⟨_,h⟩ <;> rcases zmem with g|⟨_,g⟩ <;> omega⟩
  · rintro ⟨d,dp,lt,cross⟩
    have prev : 10^d=10^(d-1)*10 := by
      conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
    have h := Nat.mul_le_mul_left y (show d+1≤10*d by omega)
    have low : 10^(d-1)≤y*d := by nlinarith only [h,cross,prev]
    have hi : y*(d+1)<10^(d+1) := by rw [pow_succ];nlinarith only [h,lt]
    have back (t : ℕ) (tp : 0<t) (l : len (y*t)=t) : len (y*t)∣y*t ∧ step (y*t)=y := by
      refine ⟨by rw [l];exact dvd_mul_left _ _,?_⟩
      change (if len (y*t)∣y*t then y*t/len (y*t) else _) = y
      rw [l,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ tp]
    have a := back d dp ((len_eq dp).mpr ⟨low,lt⟩)
    have b := back (d+1) (by omega) ((len_eq (by omega)).mpr ⟨by simpa using cross,hi⟩)
    exact ⟨y*d,y*(d+1),Nat.mul_pos hy dp,Nat.mul_lt_mul_of_pos_left (by omega) hy,a.1,a.2,b⟩

set_option maxHeartbeats 1000000 in
/-- At arbitrarily large targets the upper bound of three is attained. -/
theorem three_predecessors_unbounded (M : ℕ) :
    ∃ y > M, ∃ x a b : ℕ, 0<x ∧ x<a ∧ a<b ∧ step x=y ∧ step a=y ∧ step b=y := by
  let r := M+1
  let d := 10^r
  let k := d-2*r+1
  have margin (t : ℕ) : 4*(t+1)+4≤10^(t+1) := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ (10:ℕ) (t+1)];omega
  have wide : 4*r+4≤d := margin M
  have rpos : 0<r := by dsimp [r]; omega
  have sizes : 6≤k ∧ k+1≤d ∧ d≤2*k ∧ k-1+2*r=d := by dsimp [k];omega
  have large (s : ℕ) (hs : 6≤s) : 4*(s+1)^2≤10^(s-1) := by
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [show t+1-1=(t-1)+1 by omega,pow_succ (10:ℕ) (t-1)]
      nlinarith only [ih,ht,Nat.zero_le (t*t)]
  let E := 10^(k-1)
  have Ebig : 4*(k+1)^2≤E := large k sizes.1
  have Ep : 1≤E := Nat.one_le_pow _ _ (by decide)
  have kpos : 0<k := by omega
  let A := d*E
  have power : A*d=10^d := by
    calc
      A*d = 10^(k-1)*(10^r*10^r) := by dsimp [A,d]; ring
      _ = 10^((k-1)+(r+r)) := by rw [pow_add (10:ℕ) (k-1) (r+r),pow_add (10:ℕ) r r]
      _ = 10^d := by congr 1; omega
  let K := k*k
  let q := A/K
  have qp : 1≤q := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos kpos kpos)).mpr
    change 1*(k*k)≤d*E
    have p := Nat.mul_le_mul_right E (show 1≤d by omega)
    nlinarith
  let x := k*q-1
  let y := k*x
  have kq : 1≤k*q := Nat.mul_pos kpos (by omega)
  have xeq : x+1=k*q := by dsimp [x];omega
  have rem := Nat.mod_add_div A K
  have rem_lt := Nat.mod_lt A (show 0<K from Nat.mul_pos kpos kpos)
  change A%K+K*q=A at rem
  have yplus : y+k=K*q := by
    calc
      y+k=k*(x+1) := by dsimp [y];ring
      _=K*q := by rw [xeq]; dsimp [K]; ring
  have err : y < A ∧ A ≤ y+k+k*k := by
    have e : A%K<k*k := rem_lt
    omega
  have waste : k+k*k≤E := by nlinarith only [Ebig]
  have xlo : E≤x := by
    by_contra! fail
    have h := Nat.mul_lt_mul_of_pos_left fail kpos
    have v := Nat.mul_le_mul_right E sizes.2.1
    change (k+1)*E≤A at v
    change y<k*E at h
    nlinarith
  have xhi : x<10*E := by
    by_contra! fail
    have u := Nat.mul_le_mul_left k fail
    have v := Nat.mul_le_mul_right E sizes.2.2.1
    change A≤(2*k)*E at v
    change k*(10*E)≤y at u
    nlinarith
  have lx : len x=k := (len_eq kpos).mpr ⟨xlo,by
    rw [show k=(k-1)+1 by omega,pow_succ]
    simpa only [Nat.add_sub_cancel,Nat.mul_comm] using xhi⟩
  have nodiv : ¬k∣x := by
    intro dv
    have both : k∣x+1 := xeq ▸ dvd_mul_right k q
    have := (Nat.dvd_add_right dv).mp both
    exact (by omega : k≠1) (Nat.dvd_one.mp this)
  have deficit : d*(k+k*k)≤y := by
    have u := Nat.mul_le_mul_left k xlo
    have v := Nat.mul_le_mul_right (k+k*k) sizes.2.2.1
    have ee : 2*(k+k*k)≤E := by nlinarith only [Ebig]
    have w := Nat.mul_le_mul_left k ee
    change k*E≤y at u
    nlinarith only [u,v,w]
  have top : y*d<10^d := by rw [←power]; exact Nat.mul_lt_mul_of_pos_right err.1 (by omega)
  have cross : 10^d≤y*(d+1) := by
    rw [←power]
    have h := Nat.mul_le_mul_right d err.2
    nlinarith only [h,deficit]
  have y0 : 0<y := by dsimp [y]; exact Nat.mul_pos kpos (by omega)
  have dlo : 10^(d-1)≤y*d := by
    by_contra! fail
    have e : (10:ℕ)^d=10^(d-1)*10 := by
      conv_lhs => rw [show d=(d-1)+1 by omega,pow_succ]
    have h := Nat.mul_le_mul_left y (show d+1≤10*d by omega)
    nlinarith
  have dhi : y*(d+1)<10^(d+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left y (show d+1≤10*d by omega)
    nlinarith
  have back (t : ℕ) (tp : 0<t) (l : len (y*t)=t) : step (y*t)=y := by
    change (if len (y*t) ∣ y*t then y*t/len (y*t) else _) = y
    rw [l,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ tp]
  have yl : M<y := by
    have u := Nat.mul_le_mul_left k (show 2≤x by nlinarith only [xlo,Ebig,sizes.1])
    change k*2≤y at u
    dsimp [r] at wide
    omega
  refine ⟨y,yl,x,y*d,y*(d+1),by omega,?_,?_,?_,?_,?_⟩
  · have u := Nat.mul_le_mul_right x (show 1≤k by omega)
    have v := Nat.mul_lt_mul_of_pos_left (show 1<d by omega) y0
    change 1*x≤y at u
    nlinarith
  · exact Nat.mul_lt_mul_of_pos_left (by omega) y0
  · change (if len x∣x then _ else x*len x)=y
    rw [lx,if_neg nodiv]; exact Nat.mul_comm _ _
  · exact back d (by omega) ((len_eq (by omega)).mpr ⟨dlo,top⟩)
  · exact back (d+1) (by omega) ((len_eq (by omega)).mpr ⟨by simpa using cross,dhi⟩)

end OMA.RecamanInverse
