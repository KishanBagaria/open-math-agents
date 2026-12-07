import WindowMass
import Margin

namespace OMA.PhanSidon
open Finset OMA.PhanSupport
private abbrev layer6 := (univ : Finset P).powersetCard 6

private theorem block_size : ∀ j : P, (block j).card=6 := by decide +kernel

private theorem selected_sum (f : Finset P → ℝ) :
    ∑ C∈layer6,f C = (∑ C∈goodWindows,f C) + ∑ j : P,f (block j) := by
  have sub : univ.image block ⊆ layer6 := by
    intro C h;obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,block_size j⟩
  have inj : Function.Injective block := by decide +kernel
  rw [←sum_image (f:=f) (g:=block) (s:=univ) (fun _ _ _ _ h => inj h)]
  exact (sum_sdiff sub).symm

private theorem point_in_block (j i : P) : windowScore (block j) i =
    if i∈block j then (if i∈pair j then -11 else 5) else 0 := by
  by_cases hi : i∈block j
  · simp only [windowScore,if_pos hi,window,local_scores j i hi]
  · simp [windowScore,hi]

private theorem row_sum (j : P) : (∑ i : P,windowScore (block j) i) = -2 := by
  simp_rw [point_in_block]
  exact (show ∀ k : P, (∑ i : P,(if i∈block k then (if i∈pair k then -11 else 5) else 0 : ℤ)) = -2 by decide +kernel) j

theorem product_margin
    (x : P → ℝ) (hx : ∀ i, 0≤x i) :
    ∃ i : P, 2*(∑ C∈layer6,windowWeight x C) ≤ 93*(
      (∑ A ∈ family.filter (i∈·),∑ B∈(A.erase i).powersetCard 25,∏ j∈B,x j) -
      (∑ A ∈ family.filter (i∉·),∑ B∈A.powersetCard 25,∏ j∈B,x j)) := by
  classical
  let w := windowWeight x
  let B := ∑ j : P,w (block j)
  let G := ∑ C∈goodWindows,w C
  let R (i : P) := ∑ C∈layer6,w C*(windowScore C i : ℝ)
  have pos (C) : 0≤w C := prod_nonneg (fun j _ => hx j)
  have total : (∑ C∈layer6,w C)=B+G := (selected_sum w).trans (add_comm _ _)
  obtain ⟨i,_,best⟩ := Finset.exists_max_image univ R (show (univ : Finset P).Nonempty from ⟨0,mem_univ _⟩)
  obtain ⟨j,_,heaviest⟩ := Finset.exists_max_image univ (fun k => w (block k)) (show (univ : Finset P).Nonempty from ⟨0,mem_univ _⟩)
  let M := w (block j)
  have ex : B*(B-M)≤G^2 := by
    have bd : (∑ k : P,(w (block k))^2) ≤ B*M := by
      rw [show B*M = ∑ k : P,w (block k)*M from Finset.sum_mul _ _ _]
      exact sum_le_sum (fun k _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (heaviest k (mem_univ _)) (pos _))
    have sw := bad_square_bound x hx
    change B^2-_≤G^2 at sw
    nlinarith only [sw,bd]
  have head : (∑ k : P,R k) ≤ 31*R i := by
    have h := sum_le_sum (s:=univ) (fun k _ => best k (mem_univ _))
    simpa using h
  let level (C : Finset P) := ∑ k : P,(windowScore C k : ℝ)
  have swapSum : (∑ k : P,R k) = ∑ C∈layer6,w C*level C := by
    simp only [R,level,Finset.mul_sum];rw [sum_comm]
  have gm : 22*G ≤ ∑ C∈goodWindows,w C*level C := by
    rw [mul_comm];change (∑ C∈goodWindows,w C)*22 ≤ _
    rw [Finset.sum_mul]
    exact sum_le_sum (fun C h => mul_le_mul_of_nonneg_left (by dsimp [level];exact_mod_cast good_score_total h) (pos _))
  have bm : (∑ k : P,w (block k)*level (block k)) = -2*B := by
    have rs (k:P) : level (block k) = -2 := by dsimp [level];exact_mod_cast row_sum k
    simp_rw [rs];rw [←sum_mul,mul_comm]
  have mean : 22*G-2*B ≤ 31*R i := by
    rw [swapSum,selected_sum,bm] at head
    linarith
  let a := j+3
  have five : windowScore (block j) a=5 := by
    rw [point_in_block];exact (show ∀ j : P, (if j+3∈block j then (if j+3∈pair j then -11 else 5) else 0 : ℤ)=5 by decide +kernel) j
  have memj : block j∈layer6 := mem_powersetCard.mpr ⟨subset_univ _,block_size j⟩
  have low : ∑ C∈layer6.erase (block j),w C*(-26) ≤ ∑ C∈layer6.erase (block j),w C*(windowScore C a : ℝ) :=
    sum_le_sum (fun C h => mul_le_mul_of_nonneg_left (by exact_mod_cast score_floor (mem_powersetCard.mp (mem_of_mem_erase h)).2 a) (pos _))
  have drop := sum_erase_add _ w memj
  rw [total] at drop
  have split := sum_erase_add _ (fun C => w C*(windowScore C a : ℝ)) memj
  rw [←sum_mul] at low
  change _ + w (block j)*(windowScore (block j) a : ℝ)=R a at split
  rw [five] at split
  norm_num only [Int.cast_ofNat] at split
  have atomb : 5*M-26*(B+G-M) ≤ R i := by
    dsimp [M]
    linarith only [split,low,drop,best a (mem_univ _)]
  refine ⟨i,?_⟩
  rw [coordinate_as_windows]
  change 2*(∑ C∈layer6,w C) ≤ 93*R i
  rw [total]
  exact OMA.PhanMargin.mixture_margin B G M (R i)
    (sum_nonneg (fun k _ => pos _)) (sum_nonneg (fun C _ => pos C)) mean atomb ex

/-- Phan's original product-coefficient inequality holds for the 31-point family. -/
theorem original_product_inequality (x : P → ℝ) (hx : ∀ i, 0≤x i) :
    ∃ i : P, (∑ A ∈ family.filter (i∉·),∑ B∈A.powersetCard 25,∏ j∈B,x j) ≤
      (∑ A ∈ family.filter (i∈·),∑ B∈(A.erase i).powersetCard 25,∏ j∈B,x j) := by
  obtain ⟨i,hi⟩ := product_margin x hx
  refine ⟨i,?_⟩
  have nn : 0 ≤ ∑ C∈layer6,windowWeight x C := sum_nonneg (fun _ _ => prod_nonneg (fun j _ => hx j))
  linarith only [hi,nn]

#print axioms product_margin
#print axioms original_product_inequality
end OMA.PhanSidon
