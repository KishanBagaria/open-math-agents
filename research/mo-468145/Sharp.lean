import Pencil
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OMA.ManinCyclic
variable {K M V : Type*} [Field K] [Ring M] [Algebra K M] [AddCommGroup V] [Module K V]

def fiber (K : Type*) [Field K] {M : Type*} [Ring M] [Algebra K M] (A B : M) :
    Submodule K (M×M) where
  carrier := {Y | Manin A B Y}
  zero_mem' := by simp [Manin]
  add_mem' := by
    rintro ⟨C,D⟩ ⟨E,F⟩ ⟨hC,hD,hm⟩ ⟨hE,hF,hn⟩
    change A*(C+E)=(C+E)*A ∧ B*(D+F)=(D+F)*B ∧ A*(D+F)-(D+F)*A=(C+E)*B-B*(C+E)
    change A*C=C*A at hC
    change A*E=E*A at hE
    change B*D=D*B at hD
    change B*F=F*B at hF
    simp only [mul_add,add_mul,hC,hD,hE,hF]
    exact ⟨trivial,trivial,by rw [add_sub_add_comm,hm,hn,← add_sub_add_comm]⟩
  smul_mem' := by
    rintro k ⟨C,D⟩ ⟨hC,hD,hm⟩
    change A*(k•C)=(k•C)*A ∧ B*(k•D)=(k•D)*B ∧ A*(k•D)-(k•D)*A=(k•C)*B-B*(k•C)
    change A*C=C*A at hC
    change B*D=D*B at hD
    change A*D-D*A=C*B-B*C at hm
    simp [hC,hD,← smul_sub,hm]

theorem span_fiber (A B : M) : Submodule.span K {Y | Manin A B Y} = fiber K A B :=
  Submodule.span_eq (fiber K A B)

variable (e : M ≃ₐ[K] Module.End K V) (A B : M) (w : V)
     {n : ℕ} (b : Module.Basis (Fin n) K V) (hb : ∀ i : Fin n, b i = e (A^i.val) w)

private def evPair : fiber K A B →ₗ[K] V×V where
  toFun Y := (e Y.val.1 w,e Y.val.2 w)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

include hb in
private theorem first_zero {C : M} (hC : Commute A C) (zero : e C w=0) : C=0 :=
  centralizer_ext e A w b hb hC (Commute.zero_right A) (by simpa using zero)

include hb in
private theorem pair_inj : Function.Injective (evPair e A B w) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨⟨C,D⟩,hC,hD,hm⟩ h
  change (e C w,e D w)=((0,0) : V×V) at h
  have c0 : C=0 := first_zero e A w b hb hC (congrArg Prod.fst h)
  subst C
  change A*D-D*A=0*B-B*0 at hm
  have d0 : D=0 := first_zero e A w b hb (sub_eq_zero.mp (by simpa using hm)) (congrArg Prod.snd h)
  subst D; rfl

include hb in
theorem cyclic_rank_bound (hne : ¬Commute A B) :
    Module.finrank K (Submodule.span K {Y | Manin A B Y}) < 2*n := by
  rw [span_fiber]
  let : Module.Finite K V := Module.Finite.of_basis b
  have : FiniteDimensional K (fiber K A B) :=
    FiniteDimensional.of_injective _ (pair_inj e A B w b hb)
  have dim : Module.finrank K (V×V) = 2*n := by
    simpa [two_mul] using Module.finrank_eq_card_basis (b.prod b)
  rw [← dim]
  have inj := pair_inj e A B w b hb
  apply lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective inj)
  intro eq
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  obtain ⟨⟨⟨C,D⟩,hC,hD,hm⟩,same⟩ := sur (0,e A w)
  change (e C w,e D w)=(0,e A w) at same
  have c0 : C=0 := first_zero e A w b hb hC (congrArg Prod.fst same)
  subst C
  change A*D-D*A=0*B-B*0 at hm
  have dA : D=A := centralizer_ext e A w b hb (sub_eq_zero.mp (by simpa using hm))
    (Commute.refl A) (congrArg Prod.snd same)
  subst D; exact hne (show Commute B A from hD).symm

open Matrix in
theorem matrix_pencil_count [Fintype K] {n : ℕ} (u v : K) (uv : u≠0 ∨ v≠0)
    (A B : Matrix (Fin n) (Fin n) K) (hAB : A*B=B*A)
    (w : Fin n → K) (basis : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i : Fin n, basis i=((u•A+v•B)^i.val) *ᵥ w) :
    Nat.card {Y : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K //
      A*Y.1=Y.1*A ∧ B*Y.2=Y.2*B ∧ A*Y.2-Y.2*A=Y.1*B-B*Y.1} =
      (Fintype.card K)^(2*n) := by
  change Nat.card (fiber K A B)=_
  rw [Module.natCard_eq_pow_finrank (K:=K),Nat.card_eq_fintype_card,← span_fiber]
  exact congrArg (fun j => Fintype.card K ^ j) (matrix_pencil_finrank u v uv A B hAB w basis hb)

end OMA.ManinCyclic
#print axioms OMA.ManinCyclic.cyclic_rank_bound

#print axioms OMA.ManinCyclic.matrix_pencil_count
