import Cyclic
import Mathlib.Tactic.Abel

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
#print axioms OMA.ManinCyclic.matrix_pencil_finrank
