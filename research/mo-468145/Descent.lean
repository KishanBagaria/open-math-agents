import CyclicManin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace OMA.ManinCyclic
namespace ScalarExtension
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
   {n : ℕ} {ι : Type*} [Fintype ι]
abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K
abbrev liftMat (L : Type*) [Field L] [Algebra K L] (A : Mat n K) : Mat n L :=
  A.map (algebraMap K L)

private def coord (l : L →ₗ[K] K) (X : Mat n L) : Mat n K := fun i j => l (X i j)
private theorem left_coord (l : L →ₗ[K] K) (A : Mat n K) (X : Mat n L) :
    coord l (liftMat L A * X) = A * coord l X := by
  ext i j
  simp only [coord,Matrix.mul_apply,Matrix.map_apply,← Algebra.smul_def,map_sum,map_smul,smul_eq_mul]
private theorem right_coord (l : L →ₗ[K] K) (A : Mat n K) (X : Mat n L) :
    coord l (X*liftMat L A) = coord l X * A := by
  ext i j
  simp only [coord,Matrix.mul_apply,Matrix.map_apply,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm (X i t),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
private theorem minus_coord (l : L →ₗ[K] K) (X Y : Mat n L) :
    coord l (X-Y) = coord l X-coord l Y := by ext; simp [coord]

omit [Fintype ι] in
private theorem coords_inj (b : Module.Basis ι K L) {X Y : Mat n L}
    (h : ∀ j, coord (b.coord j) X=coord (b.coord j) Y) : X=Y := by
  ext r c
  apply b.repr.injective
  ext j
  exact congrFun (congrFun (h j) r) c

omit [Fintype ι] in
private theorem manin_iff (b : Module.Basis ι K L) (A B : Mat n K) (C D : Mat n L) :
    Manin (liftMat L A) (liftMat L B) (C,D) ↔
      ∀ j, Manin A B (coord (b.coord j) C,coord (b.coord j) D) := by
  constructor
  · rintro ⟨z,w,t⟩ j
    let f := coord (n:=n) (b.coord j)
    exact ⟨by simpa [f,left_coord,right_coord] using congrArg f z,
      by simpa [f,left_coord,right_coord] using congrArg f w,
      by simpa [f,left_coord,right_coord,minus_coord] using congrArg f t⟩
  · intro h
    exact ⟨coords_inj b fun j => by simpa [left_coord,right_coord] using (h j).1,
      coords_inj b fun j => by simpa [left_coord,right_coord] using (h j).2.1,
      coords_inj b fun j => by simpa [minus_coord,left_coord,right_coord] using (h j).2.2⟩

private noncomputable def pack (b : Module.Basis ι K L) (X : ι → Mat n K) : Mat n L :=
  fun r c => ∑ j, X j r c • b j

private theorem pack_coord (b : Module.Basis ι K L) (X : Mat n L) :
    pack b (fun i => coord (b.coord i) X) = X := by
  ext r c
  exact b.sum_repr _
private theorem coord_pack (b : Module.Basis ι K L) (X : ι → Mat n K) (i : ι) :
    coord (b.coord i) (pack b X) = X i := by
  classical
  ext r c
  simp [coord,pack,Module.Basis.coord_apply,Finsupp.single_apply]

noncomputable def coordinates (b : Module.Basis ι K L) (A B : Mat n K) :
    ((fiber L (liftMat L A) (liftMat L B)).restrictScalars K) ≃ₗ[K] (ι → fiber K A B) where
  toFun X i := ⟨(coord (b.coord i) X.val.1,coord (b.coord i) X.val.2),(manin_iff b A B ..).1 X.property i⟩
  invFun X := ⟨(pack b (fun i => (X i).val.1),pack b (fun i => (X i).val.2)),
    (manin_iff b A B ..).2 fun j => by rw [coord_pack,coord_pack]; exact (X j).property⟩
  left_inv X := Subtype.ext (Prod.ext (pack_coord b X.val.1) (pack_coord b X.val.2))
  right_inv X := funext fun i => Subtype.ext (Prod.ext (coord_pack b _ i) (coord_pack b _ i))
  map_add' X Y := by funext j; apply Subtype.ext; apply Prod.ext <;> ext r c <;> simp [coord]
  map_smul' k X := by funext j; apply Subtype.ext; apply Prod.ext <;> ext r c <;> simp [coord]

theorem finite_extension_finrank [FiniteDimensional K L] (A B : Mat n K) :
    Module.finrank L (fiber L (liftMat L A) (liftMat L B)) = Module.finrank K (fiber K A B) := by
  let b := Module.finBasis K L
  have eq := (coordinates b A B).finrank_eq
  change Module.finrank K (fiber L (liftMat L A) (liftMat L B))=_ at eq
  rw [← Module.finrank_mul_finrank K L, Module.finrank_pi_fintype] at eq
  simpa using Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R:=K) (M:=L)) (by simpa using eq)

open Matrix in
/-- The cyclic member and its cyclic vector may both be defined over a finite
extension of the ground field. The resulting rank criterion holds over K. -/
theorem geometric_rank_eq_iff [FiniteDimensional K L] (A B : Mat n K)
    (u v : L) (uv : u ≠ 0 ∨ v ≠ 0) (w : Fin n → L)
    (b : Module.Basis (Fin n) L (Fin n → L))
    (hb : ∀ i : Fin n, b i=((u•liftMat L A+v•liftMat L B)^i.val) *ᵥ w) :
    Module.finrank K (Submodule.span K {Y | Manin A B Y})=2*n ↔ A*B=B*A := by
  have commute_eq : liftMat L A * liftMat L B = liftMat L B * liftMat L A ↔ A*B=B*A := by
    let f := (algebraMap K L).mapMatrix (m:=Fin n)
    change f A * f B=f B*f A ↔ _
    rw [← map_mul,← map_mul]
    constructor
    · intro h; ext r c; exact (algebraMap K L).injective (congrFun (congrFun h r) c)
    · exact congrArg f
  have H := rank_eq_iff_commute (liftMat L A) (liftMat L B) u v uv w b hb
  change Module.finrank L (Submodule.span L {Y | Manin (liftMat L A) (liftMat L B) Y})=_ ↔ _ at H
  rw [span_fiber,finite_extension_finrank] at H
  rw [span_fiber]
  exact H.trans commute_eq

end ScalarExtension
end OMA.ManinCyclic
#print axioms OMA.ManinCyclic.ScalarExtension.finite_extension_finrank

#print axioms OMA.ManinCyclic.ScalarExtension.geometric_rank_eq_iff
