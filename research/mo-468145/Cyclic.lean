import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.ManinCyclic

variable {K M V : Type*} [Field K] [Ring M] [Algebra K M] [AddCommGroup V] [Module K V]

abbrev cent (K : Type*) [Field K] {M : Type*} [Ring M] [Algebra K M] (A : M) :=
  (Subalgebra.centralizer K ({A} : Set M)).toSubmodule

theorem cent_iff (A C : M) : C ∈ cent K A ↔ Commute A C := by
  change C ∈ Subalgebra.centralizer K {A} ↔ _
  simp [Subalgebra.mem_centralizer_iff,Commute,SemiconjBy]

def Manin (A B : M) (Y : M × M) : Prop :=
  A*Y.1=Y.1*A ∧ B*Y.2=Y.2*B ∧ A*Y.2-Y.2*A=Y.1*B-B*Y.1

theorem fiber_eq_prod (A B : M) (h : ∀ X : M, Commute A X → Commute B X) :
    {Y : M × M | Manin A B Y} = (cent K A).prod (cent K A) := by
  ext Y
  change Manin A B Y ↔ Y.1 ∈ cent K A ∧ Y.2 ∈ cent K A
  rw [cent_iff,cent_iff]
  constructor
  · rintro ⟨hC,_,hm⟩
    rw [(h _ hC).eq,sub_self] at hm
    exact ⟨hC,sub_eq_zero.mp hm⟩
  · rintro ⟨hC,hD⟩
    exact ⟨hC.eq,(h _ hD).eq,by rw [hD.eq,(h _ hC).eq,sub_self,sub_self]⟩

variable (e : M ≃ₐ[K] Module.End K V) {n : ℕ} (A : M)
    (v : V) (b : Module.Basis (Fin n) K V)
    (hb : ∀ i : Fin n, b i = e (A^i.val) v)

private noncomputable def interpolant (A : M) (b : Module.Basis (Fin n) K V) (x : V) : M :=
  ∑ i, b.repr x i • A^i.val

private theorem comm_interpolant {C : M} (h : Commute C A) (x : V) :
    Commute C (interpolant A b x) :=
  Commute.sum_right _ _ _ (fun i _ => (h.pow_right i.val).smul_right _)

include hb in
private theorem interpolant_apply (x : V) : e (interpolant A b x) v=x := by
  classical
  simp only [interpolant,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,← hb]
  exact b.sum_repr x

private theorem commute_apply {C D : M} (h : Commute C D) :
    e C (e D v) = e D (e C v) := by
  simpa only [map_mul,Module.End.mul_apply] using congrArg (fun T : M => e T v) h.eq

include hb in
theorem centralizer_ext {C D : M} (hC : Commute A C) (hD : Commute A D)
    (h : e C v=e D v) : C=D := by
  apply e.injective
  apply b.ext
  intro i
  rw [hb i,commute_apply e v (hC.symm.pow_right i.val),commute_apply e v (hD.symm.pow_right i.val),h]

include hb in
theorem interpolant_eq {C : M} (hC : Commute A C) : interpolant A b (e C v)=C :=
  centralizer_ext e A v b hb (comm_interpolant A b (Commute.refl A) _) hC
      (interpolant_apply e A v b hb _)

include hb in
theorem centralizer_commutative {B C : M} (hB : Commute A B) (hC : Commute A C) :
    Commute B C := by
  rw [← interpolant_eq e A v b hb hC]
  exact comm_interpolant A b hB.symm _

include hb in
noncomputable def centralizer_equiv : cent K A ≃ₗ[K] V :=
  LinearEquiv.ofBijective
    { toFun := fun C => e C.val v
      map_add' := by intro x y; simp
      map_smul' := by intro k x; simp } (by
      constructor
      · intro C D eq
        exact Subtype.ext (centralizer_ext e A v b hb ((cent_iff ..).1 C.property)
          ((cent_iff ..).1 D.property) eq)
      · intro x
        exact ⟨⟨interpolant A b x,(cent_iff ..).2 (comm_interpolant A b (Commute.refl A) _)⟩,
          interpolant_apply e A v b hb x⟩)

private def split (P : Submodule K M) : P.prod P ≃ₗ[K] P × P where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hb in
theorem cyclic_fiber_finrank (B : M) (hB : Commute A B) :
    Module.finrank K (Submodule.span K {Y : M × M | Manin A B Y})=2*n := by
  rw [fiber_eq_prod (K:=K) A B (fun _ h => centralizer_commutative e A v b hb hB h), Submodule.span_eq]
  let ev := centralizer_equiv e A v b hb
  rw [((split (cent K A)).trans (ev.prodCongr ev)).finrank_eq]
  simpa [two_mul] using Module.finrank_eq_card_basis (b.prod b)

end OMA.ManinCyclic
#print axioms OMA.ManinCyclic.cyclic_fiber_finrank
