import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Kernel dimension of a matrix pencil with a cyclic member

For the Manin relations in MO 468145, a pencil of n-by-n matrices with a
cyclic ground-field member has a 2n-dimensional space of compatible pencils
exactly when its two matrices commute. For a noncommuting pair, the dimension
is strictly smaller. The commuting fiber is the square of the centralizer of
the cyclic member. Over a finite field of order q it contains q^(2n) points.
-/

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

namespace OMA.ManinCyclic

variable {K M : Type*} [Field K] [Ring M] [Algebra K M]

private def br (A B : M) : M := A*B-B*A
private theorem br_z {A B : M} : br A B=0 ↔ Commute A B := sub_eq_zero
private theorem br_flip (A B : M) : br B A = -br A B := by simp [br]
private theorem br_l (u v : K) (A B X : M) :
    br (u•A+v•B) X=u•br A X+v•br B X := by
  simp only [br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
  abel
private theorem br_r (u v : K) (A B X : M) :
    br X (u•A+v•B)=u•br X A+v•br X B := by
  simp only [br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

/-- With a commutative centralizer at one pencil member, the fiber is the
square of that centralizer, as the literal subspace in the original coordinates. -/
theorem regular_member_fiber (u v : K) (uv : u ≠ 0 ∨ v ≠ 0) (A B : M)
    (hAB : Commute A B)
    (regular : ∀ X Y : M, Commute (u•A+v•B) X → Commute (u•A+v•B) Y → Commute X Y) :
    {Y : M × M | Manin A B Y} =
      ((cent K (u•A+v•B)).prod (cent K (u•A+v•B)) : Submodule K (M×M)) := by
  let T := u•A+v•B
  have tA : Commute T A := ((Commute.refl A).smul_left u).add_left (hAB.symm.smul_left v)
  have tB : Commute T B := (hAB.smul_left u).add_left ((Commute.refl B).smul_left v)
  ext ⟨C,D⟩
  change Manin A B (C,D) ↔ C ∈ cent K T ∧ D ∈ cent K T
  rw [cent_iff,cent_iff]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have ac : br A C=0 := br_z.mpr h₁
    have bd : br B D=0 := br_z.mpr h₂
    have ad : br A D= -br B C := h₃.trans (br_flip B C)
    have mixed : Commute T (u•C+v•D) := by
      apply br_z.mp
      rw [br_r,br_l,br_l,ac,bd,ad]
      simp [smul_smul,mul_comm u v]
    have cross : br B C=0 := by
      rcases uv with hu | hv
      · have eq := br_z.mpr (regular B _ tB mixed)
        rw [br_r,bd,smul_zero,add_zero] at eq
        exact (smul_eq_zero.mp eq).resolve_left hu
      · have eq := br_z.mpr (regular A _ tA mixed)
        rw [br_r,ac,smul_zero,zero_add] at eq
        have za := (smul_eq_zero.mp eq).resolve_left hv
        simpa [za] using ad.symm
    constructor <;> apply br_z.mp <;> simp [T,br_l,ac,bd,ad,cross]
  · intro ⟨hC,hD⟩
    have ac := regular A C tA hC
    have bd := regular B D tB hD
    have ad := regular A D tA hD
    have cb := regular C B hC tB
    exact ⟨ac.eq,bd.eq,by change A*D-D*A=C*B-B*C; rw [ad.eq,cb.eq,sub_self,sub_self]⟩

open Matrix in
theorem matrix_pencil_finrank {n : ℕ} (u v : K) (uv : u ≠ 0 ∨ v ≠ 0)
    (A B : Matrix (Fin n) (Fin n) K) (hAB : A*B=B*A)
    (w : Fin n → K) (basis : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i : Fin n, basis i = ((u•A+v•B)^i.val) *ᵥ w) :
    Module.finrank K (Submodule.span K {Y : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K |
      A*Y.1=Y.1*A ∧ B*Y.2=Y.2*B ∧ A*Y.2-Y.2*A=Y.1*B-B*Y.1}) = 2*n := by
  let T := u•A+v•B
  have eq := regular_member_fiber u v uv A B hAB (fun _ _ hx hy =>
    centralizer_commutative Matrix.toLinAlgEquiv' T w basis hb hx hy)
  change Module.finrank K (Submodule.span K {Y | Manin A B Y}) = _
  rw [eq]
  have same := cyclic_fiber_finrank Matrix.toLinAlgEquiv' T w basis hb T (Commute.refl T)
  rw [fiber_eq_prod (K:=K) T T (fun _ h => h)] at same
  exact same

end OMA.ManinCyclic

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

namespace OMA.ManinCyclic
variable {K M : Type*} [Field K] [Ring M] [Algebra K M]

namespace PencilAction

private def br (x y : M) := x*y-y*x
private theorem bz {x y : M} : br x y=0 ↔ Commute x y := sub_eq_zero
private theorem flip (x y : M) : br x y= -br y x := by simp [br]
private theorem lhs (u v : K) (x y z : M) :
    br (u•x+v•y) z = u•br x z+v•br y z := by
  simp only [br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]; abel
private theorem rhs (u v : K) (x y z : M) :
    br x (u•y+v•z) = u•br x y+v•br x z := by
  simp only [br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]; abel

theorem pencil_map {A B : M} {Y : M×M} (h : Manin A B Y) (u v : K) :
    Manin (u•A+v•B) B (u•Y.1+v•Y.2,Y.2) := by
  obtain ⟨ac,bd,eq⟩ := h
  have z := bz.mpr (show Commute A Y.1 from ac)
  have w := bz.mpr (show Commute B Y.2 from bd)
  have m : br A Y.2 = -br B Y.1 := eq.trans (flip _ _)
  refine ⟨bz.mp ?_,bd,?_⟩
  · rw [rhs,lhs,lhs,z,w,m]; simp [smul_smul,mul_comm u v]
  · change br (u•A+v•B) Y.2=br (u•Y.1+v•Y.2) B
    rw [lhs,lhs,show br A Y.2=br Y.1 B from eq,w,bz.mpr (show Commute Y.2 B from bd.symm)]

private def changeMap (A B : M) (u v : K) : fiber K A B →ₗ[K] fiber K (u•A+v•B) B where
  toFun Y := ⟨(u•Y.val.1+v•Y.val.2,Y.val.2),pencil_map Y.property u v⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Prod.ext
    · simp [smul_add,add_add_add_comm]
    · rfl
  map_smul' k _ := by
    apply Subtype.ext; apply Prod.ext
    · simp [smul_add,smul_smul,mul_comm k]
    · rfl

private theorem change_inj (A B : M) (u v : K) (hu : u≠0) : Function.Injective (changeMap A B u v) := by
  rintro ⟨⟨C,D⟩,h⟩ ⟨⟨E,F⟩,j⟩ eq
  have pair := congrArg Subtype.val eq
  change (u•C+v•D,D)=(u•E+v•F,F) at pair
  obtain ⟨first,second⟩ := Prod.ext_iff.mp pair
  dsimp only at first second
  subst F
  have e : u•(C-E)=0 := by rw [smul_sub,add_right_cancel first,sub_self]
  have ce := sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left hu)
  subst E; rfl

private theorem swap {A B : M} {Y : M×M} (h : Manin A B Y) : Manin B A (Y.2,Y.1) := by
  obtain ⟨ac,bd,eq⟩ := h
  refine ⟨bd,ac,?_⟩
  change br B Y.1=br Y.2 A
  rw [flip B Y.1,flip Y.2 A,show br Y.1 B=br A Y.2 from eq.symm]

private def swapEquiv (A B : M) : fiber K A B ≃ₗ[K] fiber K B A where
  toFun Y := ⟨(Y.val.2,Y.val.1),swap Y.property⟩
  invFun Y := ⟨(Y.val.2,Y.val.1),swap Y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ}
private theorem sharp_left (A B : Matrix (Fin n) (Fin n) K) (bad : ¬Commute A B)
    (u v : K) (hu : u≠0) (w : Fin n → K) (basis : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i : Fin n, basis i=Matrix.toLinAlgEquiv' ((u•A+v•B)^i.val) w) :
    Module.finrank K (fiber K A B) < 2*n := by
  have bad' : ¬Commute (u•A+v•B) B := by
    intro eq
    have h := bz.mpr eq
    rw [lhs,bz.mpr (Commute.refl B),smul_zero,add_zero] at h
    exact bad (bz.mp ((smul_eq_zero.mp h).resolve_left hu))
  have lt := cyclic_rank_bound Matrix.toLinAlgEquiv' (u•A+v•B) B w basis hb bad'
  rw [span_fiber] at lt
  exact (LinearMap.finrank_le_finrank_of_injective (change_inj A B u v hu)).trans_lt lt

open Matrix in
/-- Any pencil with a cyclic ground-field member attains the maximum
dimension 2n precisely on the commuting locus. Off this locus the dimension
of its compatible pencils is strictly smaller. -/
theorem matrix_noncommuting_pencil (A B : Matrix (Fin n) (Fin n) K) (bad : A*B≠B*A)
    (u v : K) (uv : u≠0 ∨ v≠0) (w : Fin n → K) (basis : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i : Fin n, basis i=((u•A+v•B)^i.val) *ᵥ w) :
    Module.finrank K (Submodule.span K {Y : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K |
      A*Y.1=Y.1*A ∧ B*Y.2=Y.2*B ∧ A*Y.2-Y.2*A=Y.1*B-B*Y.1}) < 2*n := by
  change Module.finrank K (Submodule.span K {Y | Manin A B Y}) < 2*n
  rw [span_fiber]
  rcases uv with hu | hv
  · exact sharp_left A B bad u v hu w basis hb
  · rw [(swapEquiv (K:=K) A B).finrank_eq]
    exact sharp_left B A (fun h => bad h.symm) v u hv w basis (by rw [add_comm]; exact hb)

end PencilAction
end OMA.ManinCyclic

namespace OMA.ManinCyclic
open Matrix
variable {K : Type*} [Field K] {n : ℕ}

theorem rank_eq_iff_commute (A B : Matrix (Fin n) (Fin n) K)
    (u v : K) (uv : u≠0 ∨ v≠0) (w : Fin n → K) (basis : Module.Basis (Fin n) K (Fin n → K))
    (hb : ∀ i : Fin n, basis i=((u•A+v•B)^i.val) *ᵥ w) :
    Module.finrank K (Submodule.span K {Y : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K |
      A*Y.1=Y.1*A ∧ B*Y.2=Y.2*B ∧ A*Y.2-Y.2*A=Y.1*B-B*Y.1}) = 2*n ↔ A*B=B*A := by
  constructor
  · intro eq; by_contra h
    exact (PencilAction.matrix_noncommuting_pencil A B h u v uv w basis hb).ne eq
  · intro h; exact matrix_pencil_finrank u v uv A B h w basis hb

end OMA.ManinCyclic
#print axioms OMA.ManinCyclic.regular_member_fiber
#print axioms OMA.ManinCyclic.matrix_pencil_count
#print axioms OMA.ManinCyclic.PencilAction.matrix_noncommuting_pencil
#print axioms OMA.ManinCyclic.rank_eq_iff_commute
