import WeightedTransfer
import Mathlib.Tactic.NormNum

namespace OMA.PhanTransfer

open Finset

def sharpFamily : Finset (Finset (Fin 5)) := {univ,{0,4},{4}}

theorem sharpFamily_hypotheses : (univ : Finset (Fin 5)) ∈ sharpFamily ∧
    ((univ : Finset (Fin 5)).card = 1+4) ∧
    (∀ A ∈ sharpFamily, A ⊆ (univ : Finset (Fin 5))) ∧
    (∀ A ∈ sharpFamily, ∀ B ∈ sharpFamily, A ∪ B ∈ sharpFamily) ∧
    ({4} : Finset (Fin 5)) ∈ (univ : Finset (Fin 5)).powersetCard 1 := by decide +kernel

private theorem point4 : ((univ : Finset (Fin 5)) \ {4}) = {0,1,2,3} ∧
    balance sharpFamily {4} 0 = 1 ∧ balance sharpFamily {4} 1 = -1 ∧
    balance sharpFamily {4} 2 = -1 ∧ balance sharpFamily {4} 3 = -1 := by decide +kernel

theorem sharpFamily_weight_constraint (w : Fin 5 → ℝ)
    (h : 0 ≤ ∑ k ∈ ((univ : Finset (Fin 5)) \ {4}), w k*(balance sharpFamily {4} k : ℝ)) :
    w 1 + w 2 + w 3 ≤ w 0 := by
  obtain ⟨s,h0,h1,h2,h3⟩ := point4
  rw [s] at h
  have f : (0:Fin 5) ∉ ({1,2,3} : Finset (Fin 5)) := by decide
  have g : (1:Fin 5) ∉ ({2,3} : Finset (Fin 5)) := by decide
  have i : (2:Fin 5) ∉ ({3} : Finset (Fin 5)) := by decide
  rw [sum_insert f,sum_insert g,sum_insert i,sum_singleton,h0,h1,h2,h3] at h
  norm_num at h
  linarith

theorem necessary_factor_three (w : Fin 5 → ℝ)
    (h : ∀ B ∈ (univ : Finset (Fin 5)).powersetCard 1,
      0 ≤ ∑ k ∈ ((univ : Finset (Fin 5)) \ B), w k*(balance sharpFamily B k : ℝ)) :
    ∃ i : Fin 5, i ∈ ({1,2,3} : Finset (Fin 5)) ∧ 3*w i ≤ w 0 := by
  have s := sharpFamily_weight_constraint w (h {4} sharpFamily_hypotheses.2.2.2.2)
  by_cases a : 3*w 1 ≤ w 0
  · exact ⟨1,by decide,a⟩
  by_cases b : 3*w 2 ≤ w 0
  · exact ⟨2,by decide,b⟩
  exact ⟨3,by decide,by linarith⟩

theorem obstruction_to_smaller_distortion (w : Fin 5 → ℝ) (r : ℝ)
    (positive : ∀ i, 0 < w i) (cap : ∀ i j, w i ≤ r * w j)
    (h : ∀ B ∈ (univ : Finset (Fin 5)).powersetCard 1,
      0 ≤ ∑ k ∈ ((univ : Finset (Fin 5)) \ B), w k*(balance sharpFamily B k : ℝ)) : 3 ≤ r := by
  obtain ⟨i,_,hi⟩ := necessary_factor_three w h
  exact le_of_mul_le_mul_right (hi.trans (cap 0 i)) (positive i)

#print axioms obstruction_to_smaller_distortion
end OMA.PhanTransfer
