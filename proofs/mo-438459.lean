import OMAStatements.S_mo_438459
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_438459.main := by
  intro n R H _ hinj m b ψ
  have hr : ∀ u : OMA.S_mo_438459.Global n, (OMA.S_mo_438459.restrict R u : OMA.S_mo_438459.Ambient n → ℂ)
      =ᵐ[(volume : Measure (OMA.S_mo_438459.Ambient n)).restrict (Metric.ball 0 R)] u :=
    fun u => MemLp.coeFn_toLp _
  let L : H →ₗ[ℂ] OMA.S_mo_438459.Local n R :=
    { toFun := fun u => OMA.S_mo_438459.restrict R (u : OMA.S_mo_438459.Global n)
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hr ((u : OMA.S_mo_438459.Global n) + v), ae_restrict_of_ae (Lp.coeFn_add (u : OMA.S_mo_438459.Global n) v),
          Lp.coeFn_add (OMA.S_mo_438459.restrict R (u : OMA.S_mo_438459.Global n)) (OMA.S_mo_438459.restrict R (v : OMA.S_mo_438459.Global n)),
          hr u, hr v] with x h1 h2 h3 h4 h5
        simp only [Submodule.coe_add] at h1 ⊢
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hr (c • (u : OMA.S_mo_438459.Global n)), ae_restrict_of_ae (Lp.coeFn_smul c (u : OMA.S_mo_438459.Global n)),
          Lp.coeFn_smul c (OMA.S_mo_438459.restrict R (u : OMA.S_mo_438459.Global n)), hr u] with x h1 h2 h3 h4
        simp only [Submodule.coe_smul, RingHom.id_apply] at h1 ⊢
        rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4] }
  have hL : Function.Injective L := hinj
  have hw : LinearIndependent ℂ (fun j => OMA.S_mo_438459.restrict R (b j : OMA.S_mo_438459.Global n)) :=
    b.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL)
  have hspan : Submodule.span ℂ (Set.range fun j => OMA.S_mo_438459.restrict R (b j : OMA.S_mo_438459.Global n)) =
      LinearMap.range L := by
    have : (Set.range fun j => OMA.S_mo_438459.restrict R (b j : OMA.S_mo_438459.Global n)) = L '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top]
  rw [← not_iff_not, ← ne_eq, Matrix.det_gram_ne_zero_iff_linearIndependent, linearIndependent_fin_cons, hspan]
  simp only [hw, true_and, LinearMap.mem_range]
  rfl
