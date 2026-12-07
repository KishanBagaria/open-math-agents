import OMAStatements.S_oeis_a166040
import JacobiParity
namespace JacobiParity
theorem official_class_49 (k : ℕ) : Even (OMA.S_oeis_a166040.a (54*k+49)) := class_49 k

theorem official_square_lift (n d t : ℕ) (hm : 2*n+1=d*t^2) (hd : d%4=3) (ht : Odd t) :
    Odd (OMA.S_oeis_a166040.a n) ↔ pref d (d/2) ≠ 0 ∧
        ∀ p : ℕ, p.Prime → p ∣ t → jacobiSym (p:ℤ) d ≠ 1 := by
  have hfour : (2*n+1)%4=3 := by rw [hm,Nat.mul_mod,hd,square_mod_four ht]
  change Odd (zeroVisits n) ↔ _
  rw [odd_visits hfour]
  conv_lhs => arg 1; arg 2; rw [show n = (d*t^2)/2 by omega]
  rw [hm, nonzero_square_lift t hd ht]

#print axioms official_square_lift
#print axioms official_class_49
end JacobiParity
