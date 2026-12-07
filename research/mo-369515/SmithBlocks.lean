import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Integral block certificates over the cyclic group of order three. -/
namespace OMA.BooleanSmith
open Matrix
open scoped Kronecker

def U : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;0,1]
def basis : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-1]
def eisenstein : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,-1]

theorem action_on_generator :
    basis * basis = 1 ∧ -(U*basis*eisenstein) = U.transpose * basis := by
  decide +kernel

def bits : Fin 4 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,0),(1,1)]
def frame : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,0,1; 0,0,0,1; 1,0,0,1; 1,0,1,1]
def inverse : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,-1,1,0; 1,0,-1,0; 0,0,-1,1; 0,1,0,0]
def regularAndFixed : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,0; 0,0,0,1; 0,1,0,0; 0,0,1,0]

/-- The integral tensor square is a fixed line and a three-cycle. -/
theorem integral_decomposition :
    Function.Bijective bits ∧ frame*inverse=1 ∧ inverse*frame=1 ∧
    (eisenstein ⊗ₖ eisenstein).submatrix bits bits * frame = frame*regularAndFixed := by
  decide +kernel

end OMA.BooleanSmith
