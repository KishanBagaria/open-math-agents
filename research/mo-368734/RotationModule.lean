import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp

namespace OMA.PeriodThree

private def unitVec {K I : Type*} [Field K] [DecidableEq I] (a : I) (b : I) : K :=
  if b=a then 1 else 0

/-- A permutation-invariant rotation space containing a nonconstant vector with
nonzero coordinate sum contains every rotation. -/
theorem full_rotation_module {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (M : Submodule K (I → K)) (swap_mem : ∀ v ∈ M, ∀ a b : I, v ∘ Equiv.swap a b ∈ M)
    (v : I → K) (hv : v ∈ M) (i j : I) (hij : v i ≠ v j) (hsum : ∑ k, v k ≠ 0) :
    M = ⊤ := by
  classical
  let δ : I → I → K := unitVec
  have unequal (a b : I) (hab : v a ≠ v b) : δ a - δ b ∈ M := by
    have hne : a ≠ b := fun e => hab (congrArg v e)
    have scaled : (v a - v b) • (δ a - δ b) = v - v ∘ Equiv.swap a b := by
      ext k
      by_cases ha : k=a
      · subst k; simp [δ, unitVec, hne]
      by_cases hb : k=b
      · subst k; simp [δ, unitVec, Ne.symm hne, neg_sub]
      simp [δ, unitVec, ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
    have h := M.smul_mem (v a - v b)⁻¹ (scaled.symm ▸ M.sub_mem hv (swap_mem v hv a b))
    simpa [smul_smul, sub_ne_zero.mpr hab] using h
  have diff (a b : I) : δ a - δ b ∈ M := by
    by_cases e : v a=v b
    · obtain ⟨c,hc⟩ : ∃ c, v a ≠ v c := by
        by_cases f : v a = v i
        · exact ⟨j, f ▸ hij⟩
        · exact ⟨i,f⟩
      have hb : v c ≠ v b := by rw [←e]; exact Ne.symm hc
      simpa only [sub_add_sub_cancel] using M.add_mem (unequal a c hc) (unequal c b hb)
    · exact unequal a b e
  have identity (x : I → K) : ∑ k, x k • (δ k - δ i) = x - (∑ k, x k) • δ i := by
    funext t
    simp [δ, unitVec, Finset.sum_sub_distrib, mul_sub, Pi.sub_apply,
      smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  have part (x : I → K) : x - (∑ k, x k) • δ i ∈ M :=
    identity x ▸ M.sum_mem fun k _ => M.smul_mem (x k) (diff k i)
  have base : (∑ k, v k) • δ i ∈ M := by
    simpa only [sub_sub_cancel] using M.sub_mem hv (part v)
  have root : δ i ∈ M := by simpa [smul_smul, hsum] using M.smul_mem (∑ k, v k)⁻¹ base
  apply top_unique
  intro x _
  simpa using M.add_mem (part x) (M.smul_mem (∑ k, x k) root)

#print axioms full_rotation_module
end OMA.PeriodThree
