import OMAStatements.S_oeis_a166040
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-!
For each odd nonsquare D, this proves a quadratic quasi-polynomial for A166040
at all indices n with 2n+1=D*p² and p prime. The coefficients require only the
D successive prefix heights. The final theorem uses the official sequence.
-/

open Finset OMA.S_oeis_a166040
namespace OMA.JacobiQuadratic

def pref (d n : ℕ) : ℤ := ∑ i ∈ range n, jacobiSym ((i+1 : ℕ) : ℤ) d

@[simp] theorem pref_zero (d : ℕ) : pref d 0 = 0 := by simp [pref]

theorem pref_succ (d n : ℕ) : pref d (n+1) = pref d n + jacobiSym ((n+1 : ℕ) : ℤ) d := by
  exact sum_range_succ _ _

theorem prefix_delete {d p : ℕ} (hd : d≠0) (hp : p.Prime) (n : ℕ) :
    pref (d*p^2) n = pref d n - jacobiSym (p : ℤ) d * pref d (n/p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let : NeZero p := ⟨hp.ne_zero⟩
    rw [pref_succ, pref_succ d n, ih, jacobiSym.mul_right' _ hd (pow_ne_zero _ hp.ne_zero),
      jacobiSym.pow_right]
    by_cases h : p ∣ n+1
    · have hz : jacobiSym ((n+1:ℕ):ℤ) p = 0 := by
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        rw [Int.gcd_natCast_natCast]
        exact fun hh => hp.coprime_iff_not_dvd.mp (Nat.Coprime.symm hh) h
      have he : (n/p+1)*p=n+1 := by rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
      have he' := congrArg (fun v : ℕ => jacobiSym (v : ℤ) d) he
      simp only [Nat.cast_mul, jacobiSym.mul_left] at he'
      rw [hz,Nat.succ_div_of_dvd h,pref_succ]
      linear_combination he'
    · have h1 : jacobiSym ((n+1:ℕ):ℤ) p ^ 2 = 1 := by
        apply jacobiSym.sq_one
        rw [Int.gcd_natCast_natCast]
        exact (hp.coprime_iff_not_dvd.mpr h).symm
      rw [h1,Nat.succ_div_of_not_dvd h]
      ring

theorem sum_one_to {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i+1) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [h,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem block_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n b : ℕ) :
    (∑ i ∈ range (n*b), f i) = ∑ j ∈ range n, ∑ i ∈ range b, f (j*b+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem count_bridge (n : ℕ) :
    a n + 1 =
    ∑ i ∈ range (2*n+1), (if pref (2*n+1) i=0 then 1 else 0) := by
  unfold OMA.S_oeis_a166040.a
  rw [card_filter,sum_one_to,sum_range_succ']
  simp only [sum_one_to,pref_zero,if_true]
  rfl

theorem period_sum {m P r : ℕ} (hP : 0<P) (hcop : P.Coprime r)
    (neg : jacobiSym (r:ℤ) m= -1)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) m=jacobiSym (x:ℤ) m) :
    pref m P=0 := by
  let f (i : ℕ) := jacobiSym (i:ℤ) m
  let g (i : ℕ) := r*i%P
  have inj : Set.InjOn g (range P : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.ModEq.cancel_left_of_coprime hcop he).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have image : (range P).image g=range P := by
    apply eq_of_subset_of_card_le
    · intro _ h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hP)
    · rw [card_image_of_injOn inj]
  have mult (i : ℕ) : f (g i) = -f i := by
    simp [g,f,per,jacobiSym.mul_left,neg]
  have hperm := sum_image (f:=f) inj
  rw [image] at hperm
  simp only [mult,sum_neg_distrib] at hperm
  have hzero : ∑ i ∈ range P, f i = 0 := by omega
  have x := sum_range_succ' f P
  have hP0 : f P=f 0 := by simpa [f] using (per P).symm
  rw [sum_range_succ,hzero,hP0,zero_add] at x
  change (∑ i ∈ range P, f (i+1))=0
  omega

theorem prefix_block {m P : ℕ} (hz : pref m P=0)
    (per : ∀ x : ℕ, jacobiSym ((x%P:ℕ):ℤ) m=jacobiSym (x:ℤ) m) (q r : ℕ) :
    pref m (q*P+r) = pref m r := by
  have one (s : ℕ) : pref m (P+s)=pref m s := by
    unfold pref
    rw [sum_range_add,show (∑ i ∈ range P, jacobiSym ((i+1:ℕ):ℤ) m)=0 from hz,zero_add]
    apply sum_congr rfl
    intro i _
    rw [← per (P+i+1),← per (i+1)]
    rw [show P+i+1=P+(i+1) by omega,Nat.add_mod_left]
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,show q*P+P+r=P+(q*P+r) by omega,one,ih]

theorem congruent_chars {d x y : ℕ} (h : x ≡ y [MOD d]) :
    jacobiSym (x:ℤ) d = jacobiSym (y:ℤ) d := by
  apply jacobiSym.mod_left'
  simpa only [← Int.natCast_mod] using congrArg (fun z : ℕ => (z:ℤ)) h

theorem nonprincipal {d : ℕ} (hd : Odd d) (hs : ¬IsSquare d) :
    ∃ r : ℕ, jacobiSym (r:ℤ) d = -1 := by
  induction d using Nat.recOnPrimePow with
  | zero => simp at hd
  | one => exact (hs (show IsSquare (1:ℕ) by exact ⟨1,rfl⟩)).elim
  | prime_pow_mul a p n hp hpa hn ih =>
    have oa := hd.of_dvd_nat (dvd_mul_left a (p^n))
    have op := hd.of_dvd_nat ((dvd_pow_self p hn.ne').trans (dvd_mul_right (p^n) a))
    have hcop := hp.coprime_iff_not_dvd.mpr hpa
    by_cases sq : IsSquare a
    · have on : Odd n := (Nat.even_or_odd n).resolve_left (fun en => hs ((en.isSquare_pow p).mul sq))
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by
        rw [ringChar.eq (ZMod p) p]; exact fun e => by subst p; exact (by decide : ¬Odd 2) op)
      let r := Nat.chineseRemainder hcop x.val 1
      have hr1 := congruent_chars r.property.1
      have hr2 := congruent_chars r.property.2
      have hleg : jacobiSym (x.val:ℤ) p= -1 := by
        apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
        simpa using hx
      refine ⟨r.val,?_⟩
      rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) oa.pos.ne',jacobiSym.pow_right,
        hr1,hr2,hleg,on.neg_one_pow]
      simp
    · obtain ⟨u,hu⟩ := ih oa sq
      let r := Nat.chineseRemainder hcop 1 u
      refine ⟨r.val,?_⟩
      rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) oa.pos.ne',jacobiSym.pow_right,
        congruent_chars r.property.1,congruent_chars r.property.2,hu]
      simp

theorem whole_zero {d : ℕ} (hd : Odd d) (hs : ¬IsSquare d) : pref d d=0 := by
  obtain ⟨r,hr⟩ := nonprincipal hd hs
  have hcop : r.Coprime d := by
    by_contra hn
    have h0 : jacobiSym (r:ℤ) d=0 := jacobiSym.eq_zero_iff.mpr
      ⟨hd.pos.ne',by rwa [Int.gcd_natCast_natCast]⟩
    omega
  exact period_sum hd.pos hcop.symm hr (fun x => congruent_chars (Nat.mod_modEq x d))

theorem prefix_mod {d : ℕ} (hd : Odd d) (hs : ¬IsSquare d) (x : ℕ) :
    pref d x=pref d (x%d) := by
  have h := prefix_block (whole_zero hd hs) (fun u => congruent_chars (Nat.mod_modEq u d)) (x/d) (x%d)
  rwa [Nat.mul_comm (x/d) d,Nat.div_add_mod] at h

/-- Counts in one complete square block of the D-periodic character walk. -/
def bulk (d : ℕ) (c : ℤ) : ℕ := ∑ j ∈ range d, ∑ i ∈ range d,
    if pref d i=c*pref d j then 1 else 0

/-- Counts from the final t positions in each row of a block. -/
def tail (d t : ℕ) (c : ℤ) : ℕ := ∑ j ∈ range d, ∑ i ∈ range t,
    if pref d ((t*j+i)%d)=c*pref d j then 1 else 0

theorem sum_shift {d : ℕ} (hd : 0<d) (b : ℕ) (f : ℕ→ℕ) :
    (∑ i ∈ range d, f ((b+i)%d))=∑ i ∈ range d, f i := by
  let g (i : ℕ) := (b+i)%d
  have inj : Set.InjOn g (range d : Set ℕ) := by
    intro i hi j hj he
    exact (Nat.ModEq.add_left_cancel' b (show b+i ≡ b+j [MOD d] from he)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have im : (range d).image g=range d := by
    apply eq_of_subset_of_card_le
    · intro _ h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hd)
    · rw [card_image_of_injOn inj]
  have h := sum_image (f:=f) inj
  rw [im] at h
  exact h.symm

theorem quadratic_counts {d p n : ℕ} (hd : Odd d) (ns : ¬IsSquare d) (hp : p.Prime)
    (hn : 2*n+1=d*p^2) :
    let t := p%d
    let c := jacobiSym (t:ℤ) d
    a n+1 = p*((p/d)*bulk d c + tail d t c) := by
  let t := p%d
  let c := jacobiSym (t:ℤ) d
  let A (j : ℕ) := ∑ i ∈ range d, if pref d i=c*pref d j then 1 else 0
  let B (j : ℕ) := ∑ i ∈ range t, if pref d ((t*j+i)%d)=c*pref d j then 1 else 0
  let F (j i : ℕ) : ℕ := if pref d ((t*j+i)%d)=c*pref d j then 1 else 0
  have cval : jacobiSym (p:ℤ) d=c := congruent_chars (Nat.mod_modEq p d).symm
  have ht : t<d := Nat.mod_lt _ hd.pos
  have row (q : ℕ) : (∑ i ∈ range p, (if pref (d*p^2) (q*p+i)=0 then 1 else 0 : ℕ))
      = (p/d)*A (q%d)+B (q%d) := by
    have h : (∑ i ∈ range p, (if pref (d*p^2) (q*p+i)=0 then 1 else 0 : ℕ)) =
        ∑ i ∈ range p, F (q%d) (i%d) := by
      apply sum_congr rfl
      intro i hi
      rw [prefix_delete hd.pos.ne' hp,cval,Nat.mul_comm q p,Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (mem_range.mp hi), Nat.add_zero,prefix_mod hd ns (p*q+i),prefix_mod hd ns q]
      simp only [sub_eq_zero,F]
      have hv : (p*q+i)%d=(t*(q%d)+(i%d))%d :=
        ((Nat.mod_modEq p d).mul (Nat.mod_modEq q d) |>.add (Nat.mod_modEq i d)).symm
      rw [hv]
    rw [h]
    have hpart : (∑ i ∈ range p, F (q%d) (i%d)) =
      (∑ i ∈ range ((p/d)*d), F (q%d) (i%d)) + ∑ i ∈ range t, F (q%d) (i%d) := by
      conv_lhs => arg 1; rw [← Nat.div_add_mod p d,Nat.mul_comm d (p/d)]
      rw [sum_range_add]
      simp [t]
    rw [hpart,block_sum]
    simp only [Nat.mul_add_mod_self_right]
    have eA : (∑ i ∈ range d, F (q%d) (i%d))=A (q%d) := by
      change (∑ i ∈ range d, if pref d ((t*(q%d)+i%d)%d)=c*pref d (q%d) then 1 else 0)
        = ∑ i ∈ range d, if pref d i=c*pref d (q%d) then 1 else 0
      simp only [Nat.add_mod_mod]
      exact sum_shift hd.pos _ (fun i => if pref d i=c*pref d (q%d) then 1 else 0)
    have eB : (∑ i ∈ range t, F (q%d) (i%d))=B (q%d) := by
      apply sum_congr rfl; intro i hi
      rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans ht)]
    rw [eA,eB]
    simp
  change a n+1=_
  rw [count_bridge,hn]
  conv_lhs => arg 1; rw [show d*p^2=(p*d)*p by ring]
  rw [block_sum]
  simp_rw [row]
  rw [block_sum]
  have small : (∑ j ∈ range d, ((p/d)*A (j%d)+B (j%d)))=(p/d)*bulk d c+tail d t c := by
    unfold bulk tail
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro i hi
    rw [Nat.mod_eq_of_lt (mem_range.mp hi)]
  calc
    _ = ∑ _j ∈ range p, ((p/d)*bulk d c+tail d t c) := by
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ i ∈ range d, ((p/d)*A (i%d)+B (i%d)) := by
          apply sum_congr rfl; intro i _
          rw [Nat.mul_add_mod_self_right j d i]
        _ = _ := small
    _ = _ := by simp [t,c]

end OMA.JacobiQuadratic
