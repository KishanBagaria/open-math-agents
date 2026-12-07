import ArbitraryLayer31
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

namespace OMA.PhanSidon
open Finset

def goodWindows : Finset (Finset P) := (univ : Finset P).powersetCard 6 \ univ.image block
noncomputable def windowWeight (x : P → ℝ) (C : Finset P) : ℝ := ∏ i ∈ univ \ C,x i

/-- Exchange the first private point of each of two distinct blocks. -/
private def pick (i j : P) := if i∈block j then i+1 else i
def swap (i j : P) := insert (pick j i) ((block i).erase (pick i j))

/-- The unique distance-one center can be read from the resulting six-set alone. -/
def center (C : Finset P) : Option P :=
  (List.finRange 31).find? (fun i => decide (5 ≤ (C ∩ block i).card))

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem point_spec : ∀ i j : P, i≠j → pick i j∈block i ∧ pick i j∉block j := by decide +kernel
private theorem swap_size : ∀ i j : P, i≠j → (swap i j).card=6 := by decide +kernel
theorem centered : ∀ i j : P, i≠j → center (swap i j)=some i := by decide +kernel
private theorem other : ∀ i j k : P, i≠j → swap i j≠block k := by decide +kernel

theorem good {i j : P} (h : i≠j) : swap i j∈goodWindows := by
  apply mem_sdiff.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,swap_size i j h⟩,?_⟩
  rintro h';obtain ⟨k,_,e⟩ := mem_image.mp h';exact other _ _ _ h e.symm

theorem exchanged (i j : P) (h : i≠j) (x : P→ℝ) :
    windowWeight x (swap i j)*windowWeight x (swap j i)=
      windowWeight x (block i)*windowWeight x (block j) := by
  have swapcomp (a b : P) (ne : a≠b) : univ \ swap a b =
      insert (pick a b) (((univ : Finset P) \ block a).erase (pick b a)) := by
    have aa := (point_spec a b ne).1
    have ab := (point_spec b a ne.symm).2
    have neq : pick a b ≠ pick b a := by intro e;exact ab (e ▸ aa)
    ext t
    simp only [swap,mem_sdiff,mem_univ,true_and,mem_insert,mem_erase]
    by_cases ha : t=pick a b
    · subst t;simp [neq]
    by_cases hb : t=pick b a
    · subst t;simp [ha]
    simp [ha,hb]
  have outside (a b : P) (ne : a≠b) : pick a b∉((univ \ block a).erase (pick b a)) := by
    intro q;exact (mem_sdiff.mp (mem_erase.mp q).2).2 (point_spec a b ne).1
  have inside (a b : P) (ne : a≠b) : pick b a ∈ univ \ block a := mem_sdiff.mpr ⟨mem_univ _,(point_spec b a ne.symm).2⟩
  unfold windowWeight
  rw [swapcomp i j h,swapcomp j i h.symm,prod_insert (outside i j h),prod_insert (outside j i h.symm)]
  conv_rhs => rw [←insert_erase (inside i j h),prod_insert (notMem_erase _ _),
    ←insert_erase (inside j i h.symm),prod_insert (notMem_erase _ _)]
  ring

end OMA.PhanSidon


namespace OMA.PhanSidon
open Finset
attribute [local irreducible] goodWindows block swap center
set_option maxRecDepth 20000

/-- Ordered distinct exceptional windows inject, with preservation of the product weight,
into ordered pairs of ordinary windows. -/
theorem product_swap_bound (x : P→ℝ) (hx : ∀i,0≤x i) :
    (∑ ij ∈ ((univ : Finset (P×P)).filter (fun ij => ij.1≠ij.2)),
      windowWeight x (block ij.1)*windowWeight x (block ij.2)) ≤
      (∑ C∈goodWindows,windowWeight x C)^2 := by
  let domain := (univ : Finset (P×P)).filter (fun ij => ij.1≠ij.2)
  let f (ij : P×P) := (swap ij.1 ij.2,swap ij.2 ij.1)
  let w (cd : Finset P × Finset P) := windowWeight x cd.1*windowWeight x cd.2
  have inj : Set.InjOn f ↑domain := by
    rintro ⟨i,j⟩ hij ⟨a,b⟩ hab e
    have hij := (mem_filter.mp hij).2
    have hab := (mem_filter.mp hab).2
    have l := congrArg (fun s => center s.1) e
    have r := congrArg (fun s => center s.2) e
    simp only [f,centered i j hij,centered a b hab,Option.some.injEq] at l
    simp only [f,centered j i hij.symm,centered b a hab.symm,Option.some.injEq] at r
    exact Prod.ext l r
  have sub : domain.image f ⊆ goodWindows ×ˢ goodWindows := by
    refine (Finset.image_subset_iff (s:=domain) (f:=f) (t:=goodWindows ×ˢ goodWindows)).mpr ?_
    intro ij hi
    have ne := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨good ne,good ne.symm⟩
  have positive (C : Finset P) : 0≤windowWeight x C := prod_nonneg (fun i _ => hx i)
  calc
    _ = ∑ ij∈domain,w (f ij) := by
      apply sum_congr rfl;intro ij hi
      exact (exchanged _ _ (mem_filter.mp hi).2 x).symm
    _ = ∑ cd∈domain.image f,w cd := (sum_image inj).symm
    _ ≤ ∑ cd∈goodWindows ×ˢ goodWindows,w cd :=
      sum_le_sum_of_subset_of_nonneg sub (fun cd _ _ => mul_nonneg (positive _) (positive _))
    _ = _ := by rw [sum_product];simp only [w,←mul_sum,←sum_mul,pow_two]

end OMA.PhanSidon


namespace OMA.PhanSidon
open Finset

private theorem off_diagonal (z : P→ℝ) :
    (∑ i : P,z i)^2 - ∑ i : P, (z i)^2 =
      ∑ ij ∈ ((univ : Finset (P×P)).filter (fun ij => ij.1≠ij.2)), z ij.1*z ij.2 := by
  rw [pow_two,sum_mul,←sum_sub_distrib,sum_filter,←univ_product_univ,sum_product]
  apply sum_congr rfl;intro i _
  have diag : ∑ j : P, (if i=j then z i*z j else 0)=z i^2 := by simp [pow_two]
  rw [mul_sum,←diag,←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  by_cases e : i=j <;> simp [e]

theorem bad_square_bound (x : P→ℝ) (hx : ∀i,0≤x i) :
    (∑ i : P,windowWeight x (block i))^2 - ∑ i : P, (windowWeight x (block i))^2 ≤
      (∑ C∈goodWindows,windowWeight x C)^2 := by
  rw [off_diagonal]
  exact product_swap_bound x hx

#print axioms bad_square_bound
end OMA.PhanSidon

namespace OMA.PhanSidon
open Finset OMA.PhanSupport OMA.PhanTransfer

def windowScore (C : Finset P) (i : P) : ℤ :=
  if i∈C then score (trace allRows C) i else 0

private theorem invcomp (C : Finset P) : univ \ (univ \ C)=C := by
  simp [sdiff_sdiff_eq_sdiff_union (subset_univ C)]

private theorem six_layer : (univ : Finset P).powersetCard 25 =
    ((univ : Finset P).powersetCard 6).image (fun C => univ \ C) := by
  ext B
  constructor
  · intro hb
    have cb := (mem_powersetCard.mp hb).2
    exact mem_image.mpr ⟨univ \ B,mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin,cb]⟩,invcomp B⟩
  · intro hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    exact mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_sdiff_of_subset (subset_univ C),card_univ,Fintype.card_fin,(mem_powersetCard.mp hc).2]⟩

/-- Express the actual monomial coordinate difference as a weighted sum on six-windows. -/
theorem coordinate_as_windows (x : P→ℝ) (i : P) :
    (∑ A ∈ family.filter (i∈·),∑ B∈(A.erase i).powersetCard 25,∏ j∈B,x j) -
    (∑ A ∈ family.filter (i∉·),∑ B∈A.powersetCard 25,∏ j∈B,x j) =
    ∑ C∈(univ : Finset P).powersetCard 6,windowWeight x C*(windowScore C i : ℝ) := by
  rw [point_excess (U:=univ) family (fun A _ => subset_univ A) 25 (fun B => ∏ j∈B,x j) i]
  have inj : Set.InjOn (fun C : Finset P => univ \ C) ↑((univ : Finset P).powersetCard 6) := by
    intro a _ b _ e
    simpa [invcomp] using congrArg (fun C : Finset P => univ \ C) e
  rw [six_layer,sum_image inj]
  apply sum_congr rfl;intro C _
  by_cases h : i∈C
  · have q := complement_score (U:=univ) (F:=family) (fun A _ => subset_univ A)
      (subset_univ (univ \ C)) (mem_univ i)
    rw [uncomplement,invcomp] at q
    simp only [mem_sdiff,mem_univ,true_and,h,not_true_eq_false,if_false,windowScore,if_true,windowWeight,q]
  · simp [windowWeight,windowScore,h]

#print axioms coordinate_as_windows
end OMA.PhanSidon
