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
  change R.card≤2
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
  have card : R.card≤vals.card := by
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
    S.card≤2*T^2 := by
  classical
  let base := (range T) ×ˢ (range T)
  let fiber := fun z : Nat×Nat =>
    ((range p).filter fun q => q^2*z.1*z.2 ≡ 1 [MOD p]).image (fun q => (q*z.1,q*z.2))
  have subs : S ⊆ base.biUnion fiber := by
    intro z hz
    obtain ⟨q,i,j,hq,hi,hj,rfl,con⟩ := factor z hz
    refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,?_⟩
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr hq,con⟩,rfl⟩
  have each (z : Nat×Nat) : (fiber z).card≤2 :=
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
      ∃ q : Nat, q∣z.1 ∧ q∣z.2 ∧ p≤q*T) :
    S.card≤2*T^2 := by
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
