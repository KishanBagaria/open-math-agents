import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic

namespace OMA.MersenneWitness

open scoped BigOperators

/-- The moduli attached to distinct prime exponents have disjoint factors. -/
theorem moduli_coprime {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hn : q ≠ r) :
    (2^q-1).Coprime (2^r-1) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.pow_sub_one_gcd_pow_sub_one,
    (Nat.coprime_primes hq hr).mpr hn |>.gcd_eq_one]
  decide

theorem modulus_mod_four {q : ℕ} (hq : 2 ≤ q) : (2^q-1)%4 = 3 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [pow_add]
  have : 0 < 2^j := Nat.two_pow_pos j
  omega

def symbol {m : ℕ} (u : (ZMod m)ˣ) : ℤ := jacobiSym (u : ZMod m).val m

private theorem unit_sign {m : ℕ} (u : (ZMod m)ˣ) : symbol u=1 ∨ symbol u = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  exact (ZMod.val_coe_unit_coprime u).gcd_eq_one

theorem sign_neg {m : ℕ} [NeZero m] (hm : m%4=3) (u : (ZMod m)ˣ) :
    symbol (-u) = -symbol u := by
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  unfold symbol
  calc
    _ = jacobiSym (-(↑(u : ZMod m).val : ℤ)) m := by
      apply jacobiSym.mod_left'
      apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
      simp
    _ = _ := by rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four hm, neg_one_mul]

/-- Each prescribed sign fiber in a Mersenne coordinate has exactly half the units. -/
noncomputable def splitUnit {m : ℕ} [NeZero m] (hm : m%4=3) (s : ℤ)
    (hs : s=1 ∨ s = -1) :
    (ZMod m)ˣ ≃ Bool × {u : (ZMod m)ˣ // symbol u = s} where
  toFun u := if h : symbol u = s then (true, ⟨u,h⟩) else
    (false, ⟨-u,by rw [sign_neg hm]; rcases unit_sign u with h1|h1 <;> rcases hs with h2|h2 <;> omega⟩)
  invFun x := if x.1 then x.2.val else -x.2.val
  left_inv u := by by_cases h : symbol u = s <;> simp [h]
  right_inv x := by
    rcases x with ⟨b, u, h⟩
    cases b <;> simp [h, sign_neg hm, show -s ≠ s by rcases hs with h|h <;> omega]

/-- The prime-modulus symbol is read from the Mersenne coordinate and the mod-four coordinate. -/
theorem mersenne_reciprocity {q p : ℕ} (hq : 2 ≤ q) (hp : Odd p)
    (hu : p.Coprime (2^q-1)) :
    jacobiSym ((2^q-1 : ℕ) : ℤ) p =
      if p%4=3 then -symbol (ZMod.unitOfCoprime p hu) else symbol (ZMod.unitOfCoprime p hu) := by
  let m := 2^q-1
  have hm : m%4=3 := modulus_mod_four hq
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have he : symbol (ZMod.unitOfCoprime p hu) = jacobiSym p m := by
    unfold symbol
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
    apply jacobiSym.mod_left'
    simp
  rw [he]
  change jacobiSym (m : ℤ) p = _
  by_cases h : p%4=3
  · rw [if_pos h, jacobiSym.quadratic_reciprocity_three_mod_four hm h]
  · rw [if_neg h, jacobiSym.quadratic_reciprocity_one_mod_four' ho
      (show p%4=1 by have := Nat.odd_iff.mp hp; omega)]

noncomputable section

/-- The product of the reduced local residue systems has 2^k equally sized sign strata. -/
theorem pattern_count {k : ℕ} (M : Fin k → ℕ) [∀ i, NeZero (M i)]
    (hm : ∀ i, M i % 4=3) (s : Fin k → ℤ) (hs : ∀ i, s i=1 ∨ s i = -1) :
    Fintype.card (∀ i, (ZMod (M i))ˣ) =
      2^k * Fintype.card (∀ i, {u : (ZMod (M i))ˣ // symbol u = s i}) := by
  classical
  simp only [Fintype.card_pi]
  calc
    _ = ∏ i, (2 * Fintype.card {u : (ZMod (M i))ˣ // symbol u = s i}) := by
      apply Finset.prod_congr rfl
      intro i _
      simpa using Fintype.card_congr (splitUnit (hm i) (s i) (hs i))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end
end OMA.MersenneWitness
