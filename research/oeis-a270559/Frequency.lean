import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.QuarticWitness

open Finset
open scoped Classical

/-- A finite union bound for any list of allowed nonnegative shifts. -/
theorem shifted_count_bound (N : ℕ) (S : Finset ℕ) :
    ((range (N+1)).filter (fun n => ∃ s ∈ S, ∃ y z : ℕ,
      n = s + y^2 + z*(z+1)/2)).card ≤ S.card *
    ((range (8*N+2)).filter (fun m => ∃ a b : ℕ, m = a^2+2*b^2)).card := by
  let V := (range (8*N+2)).filter (fun m => ∃ a b : ℕ, m = a^2+2*b^2)
  have inc : ((range (N+1)).filter (fun n => ∃ s ∈ S, ∃ y z : ℕ,
      n = s + y^2 + z*(z+1)/2)) ⊆
      (S.product V).image (fun t => t.1 + t.2 / 8) := by
    intro n hn
    obtain ⟨nb,s,hs,y,z,h⟩ := mem_filter.mp hn
    have hm := Nat.mul_div_cancel' (Nat.even_mul_succ_self z).two_dvd
    have ident : 8*(y^2+z*(z+1)/2)+1 = (2*z+1)^2+2*(2*y)^2 := by nlinarith only [hm]
    have mem : 8*(y^2+z*(z+1)/2)+1 ∈ V := by
      exact mem_filter.mpr ⟨mem_range.mpr (by have b := mem_range.mp nb; omega),2*z+1,2*y,ident⟩
    exact mem_image.mpr ⟨⟨s,_⟩,mem_product.mpr ⟨hs,mem⟩,by dsimp; omega⟩
  exact (card_le_card inc).trans (card_image_le.trans (le_of_eq (card_product _ _)))

/-- Uniform in the witness bound B and height N. The binary form on the right
has discriminant -8, so Bernays' bound applies with an absolute constant. -/
theorem small_quartic_inputs (N B : ℕ) :
    ((range (N+1)).filter (fun (n : ℕ) => ∃ x : ℤ, x.natAbs ≤ B ∧
      ∃ y z : ℕ, (n : ℤ) = x^4+x^3+(y:ℤ)^2+(z*(z+1)/2:ℕ))).card ≤
    (2*B+1) * ((range (8*N+2)).filter (fun m => ∃ a b : ℕ, m=a^2+2*b^2)).card := by
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S := I.image (fun x => (x^4+x^3).toNat)
  have countS : S.card ≤ 2*B+1 := by
    apply card_image_le.trans
    simp [I,Int.card_Icc]
    omega
  apply le_trans (b := S.card * _)
  · apply le_trans _ (shifted_count_bound N S)
    apply card_le_card
    intro n h
    obtain ⟨hn,x,hx,y,z,eq⟩ := mem_filter.mp h
    have ha : -(B:ℤ) ≤ x ∧ x ≤ (B:ℤ) := by omega
    have hnonneg : 0≤x^4+x^3 := by
      have hprod : 0 ≤ x*(x+1) := by
        by_cases h : 0 ≤ x
        · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      rw [show x^4+x^3=x^2*(x*(x+1)) by ring]
      exact mul_nonneg (sq_nonneg _) hprod
    refine mem_filter.mpr ⟨hn,(x^4+x^3).toNat,mem_image_of_mem _ (mem_Icc.mpr ha),y,z,?_⟩
    exact_mod_cast (by simpa only [Int.toNat_of_nonneg hnonneg] using eq :
      (n:ℤ) = ((x^4+x^3).toNat:ℤ) + (y:ℤ)^2 + (z*(z+1)/2:ℕ))
  · exact Nat.mul_le_mul_right _ countS

end OMA.QuarticWitness
