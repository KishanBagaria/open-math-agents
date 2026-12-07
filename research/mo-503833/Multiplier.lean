import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The multiplier of the Boole map at precision nine, in a form valid
over any residue ring on which nine vanishes. -/
namespace OMA.BooleMultiplier
open Finset
variable {R : Type*} [CommRing R]

/-- With u=z² and v=z⁻², clearing the unit denominator in z φ'(z)/φ(z)
gives this identity modulo nine. -/
theorem single_multiplier (u v : R) (inverse : u*v=1) (nine : (9:R)=0) :
    (1-3*(1+u+v))*(u+3)*(3*u+1)=16*u := by
  linear_combination (-u^3-4*u^2-u^2*v-5*u-4-v)*nine - 30*inverse

theorem multiply_linear_terms {ι : Type*} (S : Finset ι) (a : ι→R) (nine : (9:R)=0) :
    (∏ i∈S,(1-3*a i)) = 1-3*∑ i∈S,a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,ih]
    linear_combination (a i*(∑j∈S,a j))*nine

/-- Product of logarithmic derivatives along a unit orbit, with all
denominators retained, so the calculation uses no formal divisions. -/
theorem cycle_multiplier {ι : Type*} (S : Finset ι) (u v : ι→R)
    (inverse : ∀i∈S,u i*v i=1) (nine : (9:R)=0) :
    (1-3*(∑i∈S,(1+u i+v i)))*(∏i∈S, ((u i+3)*(3*u i+1))) =
      ∏i∈S,16*u i := by
  rw [←multiply_linear_terms S (fun i => 1+u i+v i) nine, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simpa [mul_assoc] using single_multiplier (u i) (v i) (inverse i hi) nine

#print axioms cycle_multiplier
end OMA.BooleMultiplier
