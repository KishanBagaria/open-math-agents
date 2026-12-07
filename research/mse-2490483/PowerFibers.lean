import Mathlib.Algebra.Polynomial.Roots

namespace OMA.SmallWaringBases
open Polynomial Finset

/-- At any prime dividing a squarefree sieve modulus, whichever variable is
largest supplies at most its exponent many choices of residue class. -/
theorem power_fiber {K : Type*} [Field K] [DecidableEq K] (S : Finset K)
    (h : K) (e : ℕ) (he : 0<e) :
    (S.filter fun x => x^e+h=0).card ≤ e := by
  classical
  let P : K[X] := X^e+C h
  have deg : P.natDegree=e := natDegree_X_pow_add_C
  have nonzero : P≠0 := by intro hz; rw [hz,natDegree_zero] at deg; omega
  calc
    _ ≤ P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      rw [Multiset.mem_toFinset, mem_roots nonzero]
      simpa [Polynomial.IsRoot,P] using (Finset.mem_filter.mp hx).2
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _
    _ = e := deg

#print axioms power_fiber
end OMA.SmallWaringBases
