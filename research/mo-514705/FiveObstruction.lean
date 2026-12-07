import WeightedTransfer
import Mathlib.Tactic.NormNum
namespace OMA.PhanTransfer
open Finset

/-- Encoding five live coordinates in the first five bits leaves point 5
in every member of the complementary union-closed family. -/
def fiveClosed : Finset (Finset (Fin 6)) :=
  ({0,4,8,16,17,18,19,22,23,26,27,30,31} : Finset ℕ).image
    (fun mask => (univ : Finset (Fin 6)).filter (fun k => mask.testBit k.val))

def fiveFamily : Finset (Finset (Fin 6)) := fiveClosed.image (fun s => univ \ s)

def coordinateCore {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Finset α))
    (i : α) : Finset α :=
  univ.filter (fun j => ∀ s ∈ C, i ∈ s → j ∈ s)

def coreType {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Finset α))
    (i : α) : ℕ×ℕ :=
  let K := coordinateCore C i
  (K.card,(univ.filter fun j => coordinateCore C j=K).card)

theorem fiveFamily_hypotheses : (univ : Finset (Fin 6)) ∈ fiveFamily ∧
    ((univ : Finset (Fin 6)).card = 1+5) ∧
    (∀ A ∈ fiveFamily, ∀ B ∈ fiveFamily, A ∪ B ∈ fiveFamily) ∧
    ({5} : Finset (Fin 6)) ∈ (univ : Finset (Fin 6)).powersetCard 1 := by decide +kernel

private theorem fiveValues :
    ((univ : Finset (Fin 6)) \ {5}) = {0,1,2,3,4} ∧
    coreType fiveClosed 0=(2,1) ∧ coreType fiveClosed 1=(2,1) ∧
    coreType fiveClosed 2=(1,1) ∧ coreType fiveClosed 3=(1,1) ∧ coreType fiveClosed 4=(1,1) ∧
    balance fiveFamily {5} 0=3 ∧ balance fiveFamily {5} 1= -3 ∧
    balance fiveFamily {5} 2=3 ∧ balance fiveFamily {5} 3=3 ∧ balance fiveFamily {5} 4= -7 := by
  decide +kernel

/-- Every positive rule depending only on core size and twin count fails on
one fixed family with greatest-member size six and positive degree one. -/
theorem five_type_obstruction (w : ℕ×ℕ → ℝ) (pos : 0 < w (1,1)) :
    (∑ k ∈ ((univ : Finset (Fin 6)) \ {5}), w (coreType fiveClosed k)*(balance fiveFamily {5} k : ℝ)) < 0 := by
  obtain ⟨s,t0,t1,t2,t3,t4,a,b,c,d,e⟩ := fiveValues
  have f : (0:Fin 6) ∉ ({1,2,3,4} : Finset (Fin 6)) := by decide
  have g : (1:Fin 6) ∉ ({2,3,4} : Finset (Fin 6)) := by decide
  have h : (2:Fin 6) ∉ ({3,4} : Finset (Fin 6)) := by decide
  have i : (3:Fin 6) ∉ ({4} : Finset (Fin 6)) := by decide
  rw [s,sum_insert f,sum_insert g,sum_insert h,sum_insert i,sum_singleton,t0,t1,t2,t3,t4,
    a,b,c,d,e]
  push_cast
  linarith

#print axioms five_type_obstruction
end OMA.PhanTransfer
