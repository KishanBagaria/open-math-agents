import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.ManinRuling

variable {K : Type*} [Field K]
abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K

def R : Mat K := !![1,0,0; 0,0,0; 0,0,0]
def S : Mat K := !![0,1,0; 0,0,0; 0,0,0]
def relations (A B C D : Mat K) := A*C=C*A ∧ B*D=D*B ∧ A*D-D*A=C*B-B*C

def first (u : Fin 8 → K) : Mat K := !![u 0,0,0; 0,u 1,u 2; 0,u 3,u 4]
def second (u : Fin 8 → K) : Mat K := !![u 5,u 0-u 1,-u 2; 0,u 5,0; 0,u 6,u 7]

theorem assembled (u : Fin 8 → K) : relations R S (first u) (second u) := by
  unfold relations
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [R,S,first,second,Matrix.mul_apply,Fin.sum_univ_succ]

def extract (C D : Mat K) : Fin 8 → K := ![C 0 0,C 1 1,C 1 2,C 2 1,C 2 2,D 0 0,D 2 1,D 2 2]

theorem recovered (C D : Mat K) (h : relations R S C D) :
    first (extract C D) = C ∧ second (extract C D) = D := by
  obtain ⟨a,b,c⟩ := h
  have ha (i j : Fin 3) := congrFun (congrFun a i) j
  have hb (i j : Fin 3) := congrFun (congrFun b i) j
  have hc (i j : Fin 3) := congrFun (congrFun c i) j
  have a01 := ha 0 1
  have a02 := ha 0 2
  have a10 := ha 1 0
  have a20 := ha 2 0
  have b00 := hb 0 0
  have b01 := hb 0 1
  have b02 := hb 0 2
  have b21 := hb 2 1
  have c01 := hc 0 1
  have c02 := hc 0 2
  simp [R,S,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] at a01 a02 a10 a20 b00 b01 b02 b21 c01 c02
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [first,second,extract] <;> first | assumption | symm; assumption

def rulingEquiv : (Fin 8 → K) ≃ {Y : Mat K × Mat K // relations R S Y.1 Y.2} where
  toFun u := ⟨(first u,second u),assembled u⟩
  invFun y := extract y.1.1 y.1.2
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv y := by
    obtain ⟨h₁,h₂⟩ := recovered _ _ y.2
    exact Subtype.ext (Prod.ext h₁ h₂)

theorem ruling_card [Fintype K] :
    Nat.card {Y : Mat K × Mat K // relations R S Y.1 Y.2} = (Fintype.card K)^8 := by
  rw [← Nat.card_congr rulingEquiv, Nat.card_eq_fintype_card]
  simp

end OMA.ManinRuling

#print axioms OMA.ManinRuling.ruling_card
