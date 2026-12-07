import WeightedTransfer
import Mathlib.Tactic.NormNum
namespace OMA.FiveSingletons
open Finset

def sixFamily : Finset (Finset (Fin 6)) := (univ : Finset (Fin 6)).powerset.filter
  (fun s => s=∅ ∨ s.card=1 ∨ (0∈s ∧ 1∈s))

theorem six_hypotheses : ∅∈sixFamily ∧ (∀ i : Fin 6, {i}∈sixFamily) ∧
    (∀ A∈sixFamily, ∀ B∈sixFamily, A ∩ B ∈sixFamily) := by decide +kernel

theorem six_mass : (∑ T∈sixFamily, (6-2*(T.card:ℤ))) = -2 := by decide +kernel

#print axioms six_mass
end OMA.FiveSingletons
