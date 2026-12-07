import OMAReductions.R_oeis_a359505_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.InverseTail
open Finset

/-- A fixed pair of cofactors permits at most two common divisors modulo p.
This includes vanishing cofactors and the prime two. -/
theorem two_roots (p i j : Nat) (hp : p.Prime) :
    ((range p).filter (fun q => q^2*i*j ≡ 1 [MOD p])).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := (range p).filter (fun q => q^2*i*j ≡ 1 [MOD p])
  change R.card ≤ 2
  rcases R.eq_empty_or_nonempty with empty|⟨r,hr⟩
  · simp [empty]
  have eq {q : Nat} (hq : q∈R) : (q:ZMod p)^2*((i:ZMod p)*j)=1 := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hq).2
    push_cast at e
    simpa only [mul_assoc] using e
  have coef : (i:ZMod p)*j≠0 := by
    intro h
    have e := eq hr
    rw [h,mul_zero] at e
    exact zero_ne_one e
  let vals : Finset (ZMod p) := {(r : ZMod p),-(r : ZMod p)}
  have card : R.card ≤ vals.card := by
    apply Finset.card_le_card_of_injOn (fun q : Nat => (q:ZMod p))
    · intro q hq
      have delta : ((q:ZMod p)^2-(r:ZMod p)^2)*((i:ZMod p)*j)=0 := by
        linear_combination eq hq - eq hr
      have d := (mul_eq_zero.mp delta).resolve_right coef
      have pair : ((q:ZMod p)-r)*(q+r)=0 := by linear_combination d
      change (q:ZMod p) ∈ vals
      simp only [vals,mem_insert,mem_singleton]
      rcases mul_eq_zero.mp pair with minus|plus
      · exact Or.inl (sub_eq_zero.mp minus)
      · exact Or.inr (eq_neg_of_add_eq_zero_left plus)
    · intro a ha b hb he
      have av := ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)
      have bv := ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)
      simpa only [av,bv] using congrArg ZMod.val he
  exact card.trans (by
    simpa [vals] using (Finset.card_insert_le (r:ZMod p) {-(r:ZMod p)}))

/-- There are at most two possible divisors for each ordered pair i,j<T. -/
theorem from_small_cofactors (p T : Nat) (hp : p.Prime) (S : Finset (Nat×Nat))
    (factor : ∀ z∈S, ∃ q i j : Nat,
      q<p ∧ i<T ∧ j<T ∧ z=(q*i,q*j) ∧ q^2*i*j ≡ 1 [MOD p]) :
    S.card ≤ 2*T^2 := by
  classical
  let base := (range T) ×ˢ (range T)
  let fiber := fun z : Nat×Nat =>
    ((range p).filter fun q => q^2*z.1*z.2 ≡ 1 [MOD p]).image (fun q => (q*z.1,q*z.2))
  have subs : S ⊆ base.biUnion fiber := by
    intro z hz
    obtain ⟨q,i,j,hq,hi,hj,rfl,con⟩ := factor z hz
    refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,?_⟩
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr hq,con⟩,rfl⟩
  have each (z : Nat×Nat) : (fiber z).card ≤ 2 :=
    Finset.card_image_le.trans (two_roots p z.1 z.2 hp)
  calc
    S.card ≤ (base.biUnion fiber).card := Finset.card_le_card subs
    _ ≤ ∑ z∈base, (fiber z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z∈base, 2 := Finset.sum_le_sum (fun z _ => each z)
    _ = 2*T^2 := by simp [base,pow_two];ring

/-- Count all ordered inverse pairs carrying some large common divisor.
Primality of that divisor is unnecessary. -/
theorem large_shared_divisor (p T : Nat) (hp : p.Prime) (S : Finset (Nat×Nat))
    (hS : ∀ z∈S, 0<z.1 ∧ z.1<p ∧ z.2<p ∧ z.1*z.2 ≡ 1 [MOD p] ∧
      ∃ q : Nat, q∣z.1 ∧ q∣z.2 ∧ p ≤ q*T) :
    S.card ≤ 2*T^2 := by
  apply from_small_cofactors p T hp S
  intro z hz
  obtain ⟨ha,ap,bp,mod, q,⟨i,ai⟩,⟨j,bj⟩,qbig⟩ := hS z hz
  have qp : q<p := lt_of_le_of_lt (Nat.le_of_dvd ha ⟨i,ai⟩) ap
  have it : i<T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    omega
  have jt : j<T := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    omega
  refine ⟨q,i,j,qp,it,jt,Prod.ext ai bj,?_⟩
  rwa [ai,bj,show q*i*(q*j)=q^2*i*j by ring] at mod

end OMA.InverseTail

namespace OMA.R_oeis_a359505_R1_H2_R1
open Finset
open scoped Classical

/-- The bounded interval left after the explicit large-prime argument. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 65536 < p → p < 2^160 → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q < p

/-- Pairs surviving the sieve for square coordinates and small common primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2^160 ≤ p →
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  p ≤ 24 * (box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    Squarefree z.1 ∧ Squarefree z.2 ∧
    ∀ q : ℕ, q.Prime → (16*q)^5 ≤ p^2 → q ∣ z.1 → ¬ q ∣ z.2).card

/-- Bound the medium common primes; the large common divisors are handled below. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 2^160 ≤ p →
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  100 * (box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q.Prime ∧ p^2 < (16*q)^5 ∧ q * (p.sqrt / 128) < p ∧
      q ∣ z.1 ∧ q ∣ z.2).card ≤ p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a359505_R1.H2 := by
  intro finite many few p hp lo nonsq
  by_cases h : p < 2^160
  · exact finite p hp lo h nonsq
  have big : 2^160 ≤ p := by omega
  let box := (Ico 2 p) ×ˢ (Ico 2 p)
  let T := p.sqrt / 128
  let A := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧ Squarefree z.1 ∧ Squarefree z.2 ∧
    ∀ q : ℕ, q.Prime → (16*q)^5 ≤ p^2 → q ∣ z.1 → ¬ q ∣ z.2
  let B := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q.Prime ∧ p^2 < (16*q)^5 ∧ q*T < p ∧ q ∣ z.1 ∧ q ∣ z.2
  let C := box.filter fun z => z.1*z.2 ≡ 1 [MOD p] ∧
    ∃ q : ℕ, q ∣ z.1 ∧ q ∣ z.2 ∧ p ≤ q*T
  have ha : p ≤ 24*A.card := many _ hp big
  have hb : 100*B.card ≤ p := few _ hp big
  have hc : C.card ≤ 2*T^2 := by
    apply OMA.InverseTail.large_shared_divisor p T hp
    intro z hz
    obtain ⟨hb,hm,hex⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hb
    obtain ⟨h1l,h1u⟩ := mem_Ico.mp h1
    exact ⟨by omega,h1u,(mem_Ico.mp h2).2,hm,hex⟩
  have ts : 128*T ≤ p.sqrt := Nat.mul_div_le p.sqrt 128
  have tss := (Nat.pow_le_pow_left ts 2).trans (by simpa [pow_two] using Nat.sqrt_le p)
  rw [Nat.mul_pow] at tss
  norm_num at tss
  have sep : ¬ A ⊆ B ∪ C := by
    intro sub
    have card := (card_le_card sub).trans (card_union_le B C)
    omega
  obtain ⟨z,hz,away⟩ := Finset.not_subset.mp sep
  obtain ⟨hbox,hm,sa,sb,small⟩ := mem_filter.mp hz
  obtain ⟨h1,h2⟩ := mem_product.mp hbox
  obtain ⟨la,ua⟩ := mem_Ico.mp h1
  obtain ⟨lb,ub⟩ := mem_Ico.mp h2
  have cop : Nat.Coprime z.1 z.2 := by
    apply Nat.coprime_of_dvd
    intro q prime da db
    by_cases litt : (16*q)^5 ≤ p^2
    · exact small q prime litt da db
    by_cases med : q*T < p
    · exact away (mem_union_left _ (mem_filter.mpr ⟨hbox,hm,q,prime,by omega,med,da,db⟩))
    · exact away (mem_union_right _ (mem_filter.mpr ⟨hbox,hm,q,da,db,by omega⟩))
  refine ⟨z.1*z.2,by nlinarith, Nat.mul_le_mul ua.le ub.le,hm.symm.dvd',
    (Nat.squarefree_mul cop).mpr ⟨sa,sb⟩,?_⟩
  intro q hq
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  rcases prime.dvd_mul.mp div with da|db
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) da) ua
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) db) ub

end OMA.R_oeis_a359505_R1_H2_R1
