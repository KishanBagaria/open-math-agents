import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Tactic.NormNum



namespace OMA.PhanTransfer
open Finset

variable {α : Type*} [DecidableEq α]

/-- Transpose the member–monomial incidence matrix. This identity is also used
in the official ancestor's proof of `coordinate_of_extension_counts`. -/
private theorem transpose_layer {U : Finset α} (S : Finset (Finset α))
    (f : Finset α → Finset α) (hf : ∀ A ∈ S, f A ⊆ U) (m : ℕ) (c : Finset α → ℝ) :
    (∑ A ∈ S, ∑ B ∈ (f A).powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, ((S.filter (fun A => B ⊆ f A)).card : ℝ) * c B := by
  classical
  calc
    _ = ∑ A ∈ S, ∑ B ∈ U.powersetCard m, if B ⊆ f A then c B else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter]
      congr 1
      ext B
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun ⟨h,hm⟩ => ⟨⟨h.trans (hf A hA),hm⟩,h⟩, fun ⟨⟨_,hm⟩,h⟩ => ⟨h,hm⟩⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro B _
      rw [← sum_filter]
      simp

def balance (F : Finset (Finset α)) (B : Finset α) (k : α) : ℤ :=
  ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)

theorem point_excess {U : Finset α} (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) (k : α) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
    ∑ B ∈ U.powersetCard m, c B * (if k ∈ B then 0 else (balance F B k : ℝ)) := by
  classical
  rw [transpose_layer (F.filter (k ∈ ·)) (fun A => A.erase k)
        (fun A hA => (erase_subset k A).trans (hsub A (mem_filter.mp hA).1)) m c,
      transpose_layer (F.filter (k ∉ ·)) (fun A => A)
        (fun A hA => hsub A (mem_filter.mp hA).1) m c,← sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  by_cases hk : k ∈ B
  · have hl : ((F.filter (k ∈ ·)).filter fun A => B ⊆ A.erase k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha => notMem_erase k A ((mem_filter.mp ha).2 hk)
    have hr : ((F.filter (k ∉ ·)).filter fun A => B ⊆ A) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun A ha =>
        (mem_filter.mp (mem_filter.mp ha).1).2 ((mem_filter.mp ha).2 hk)
    simp [hl,hr,hk]
  · have cnt := card_filter_add_card_filter_not (s := F.filter (B ⊆ ·)) (fun A => k ∈ A)
    simp only [filter_filter] at cnt
    have ce : (((F.filter (fun A => B ⊆ A ∧ k ∈ A)).card : ℝ) +
                ((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℝ)) =
                ((F.filter (B ⊆ ·)).card : ℝ) := by exact_mod_cast cnt
    simp only [filter_filter,subset_erase,hk,not_false_eq_true,and_true,
      if_false,balance,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    simp only [and_comm (a := k ∈ _) (b := B ⊆ _),and_comm (a := k ∉ _) (b := B ⊆ _)]
    rw [← ce]
    ring
end OMA.PhanTransfer



namespace OMA.PhanSupport
open Finset

variable {α : Type*} [DecidableEq α]

def column (D : Finset (Finset α)) (i : α) := D.filter (i ∈ ·)

def trace (D : Finset (Finset α)) (C : Finset α) := D.filter (· ⊆ C)

def score (D : Finset (Finset α)) (i : α) : ℤ :=
  (D.card : ℤ) - 2*((column D i).card : ℤ)

end OMA.PhanSupport



/-! Fiber balances under relative complementation of a union-closed family. -/
namespace OMA.PhanSupport
open Finset

variable {α : Type*} [DecidableEq α]

def complementFamily (U : Finset α) (F : Finset (Finset α)) : Finset (Finset α) :=
  F.image (fun A => U \ A)

theorem complement_empty {U : Finset α} {F : Finset (Finset α)} (hU : U ∈ F) :
    ∅ ∈ complementFamily U F := mem_image.mpr ⟨U,hU,by simp⟩

theorem complement_closed {U : Finset α} {F : Finset (Finset α)}
    (union : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ A ∈ complementFamily U F, ∀ B ∈ complementFamily U F, A ∩ B ∈ complementFamily U F := by
  intro A ha B hb
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨X∪Y,union _ hX _ hY,sdiff_union_distrib _ _ _⟩

private theorem reverse_subset {U B A : Finset α} (hb : B ⊆ U) :
    U \ A ⊆ U \ B ↔ B ⊆ A := by
  constructor
  · intro h x hx
    by_contra n
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hb hx,n⟩))).2 hx
  · intro h x hx
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hu,fun hx => hn (h hx)⟩

private theorem comp_card (U : Finset α) (S : Finset (Finset α))
    (hs : ∀ A ∈ S, A ⊆ U) : (complementFamily U S).card = S.card := by
  apply card_image_of_injOn
  intro A ha B hb h
  have eq := congrArg (fun X : Finset α => U \ X) h
  simpa [sdiff_sdiff_eq_sdiff_union (hs A ha),sdiff_sdiff_eq_sdiff_union (hs B hb)] using eq

private theorem trace_complement {U B : Finset α} {F : Finset (Finset α)} (hb : B ⊆ U) :
    trace (complementFamily U F) (U \ B) = complementFamily U (F.filter (B ⊆ ·)) := by
  ext Y
  simp only [trace,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(reverse_subset hb).mp hY⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,(reverse_subset hb).mpr hY⟩

private theorem column_complement {U : Finset α} {F : Finset (Finset α)} {i : α} (hi : i∈U) :
    column (complementFamily U F) i = complementFamily U (F.filter (i ∉ ·)) := by
  ext Y
  simp only [column,complementFamily,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨A,hA,rfl⟩,hY⟩
    exact ⟨A,⟨hA,(mem_sdiff.mp hY).2⟩,rfl⟩
  · rintro ⟨A,⟨hA,hY⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,mem_sdiff.mpr ⟨hi,hY⟩⟩

theorem complement_score {U B : Finset α} {F : Finset (Finset α)} {i : α}
    (hsub : ∀ A ∈ F, A ⊆ U) (hB : B ⊆ U) (hi : i ∈ U) :
    score (trace (complementFamily U F) (U \ B)) i = OMA.PhanTransfer.balance F B i := by
  rw [score,trace_complement hB,column_complement hi]
  have h₁ : ∀ A ∈ F.filter (B ⊆ ·), A ⊆ U := fun A h => hsub A (mem_filter.mp h).1
  rw [comp_card U _ h₁,comp_card U _ (fun A h => h₁ A (mem_filter.mp h).1)]
  simp [OMA.PhanTransfer.balance,filter_filter]

end OMA.PhanSupport



namespace OMA.PhanSidon
open Finset OMA.PhanSupport OMA.PhanTransfer
abbrev P := Fin 31

def block (j : P) : Finset P := {j,j+1,j+3,j+8,j+12,j+18}
def pair (j : P) : Finset P := {j,j+1}
def rows (j : P) : Finset (Finset P) :=
  (block j).powerset.filter (fun A => A.card≤1 ∨ pair j⊆A)
def allRows : Finset (Finset P) := univ.biUnion rows
def family : Finset (Finset P) := complementFamily univ allRows
def event (j : P) : Finset P := univ \ block j
def events : Finset (Finset P) := univ.image event
noncomputable def coefficient (B : Finset P) : ℝ := if B∈events then 1 else 0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem design : ∀ i j : P, i≠j → ((block i)∩(block j)).card ≤ 1 := by decide +kernel
theorem layer : ∀ j : P, (event j).card=25 := by decide +kernel
theorem event_injective : Function.Injective event := by decide +kernel

private theorem row_sub {A : Finset P} {j : P} (h : A∈rows j) : A⊆block j :=
  mem_powerset.mp (mem_filter.mp h).1

private theorem small_row {A : Finset P} {j : P} (h : A⊆block j) (c : A.card≤1) :
    A∈rows j := mem_filter.mpr ⟨mem_powerset.mpr h,Or.inl c⟩

theorem all_closed (A : Finset P) (hA : A∈allRows) (B : Finset P) (hB : B∈allRows) :
    A∩B∈allRows := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hA
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hB
  apply mem_biUnion.mpr
  refine ⟨i,mem_univ _,?_⟩
  have sub := (inter_subset_left (s₁:=A) (s₂:=B)).trans (row_sub hi)
  by_cases eq : i=j
  · subst j
    rcases (mem_filter.mp hi).2 with a|a
    · exact small_row sub ((card_le_card inter_subset_left).trans a)
    rcases (mem_filter.mp hj).2 with b|b
    · exact small_row sub ((card_le_card inter_subset_right).trans b)
    exact mem_filter.mpr ⟨mem_powerset.mpr sub,Or.inr (subset_inter a b)⟩
  · exact small_row sub ((card_le_card (inter_subset_inter (row_sub hi) (row_sub hj))).trans (design i j eq))

theorem window (j : P) : trace allRows (block j)=rows j := by
  ext A
  constructor
  · intro h
    obtain ⟨ha,sub⟩ := mem_filter.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    by_cases e : i=j
    · exact e ▸ hi
    · exact small_row sub ((card_le_card (subset_inter (row_sub hi) sub)).trans (design i j e))
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,h⟩,row_sub h⟩

theorem local_scores : ∀ j i : P, i∈block j →
    score (rows j) i = if i∈pair j then -11 else 5 := by decide +kernel

theorem cycle_scores : ∀ i : P, (∑ j : P, (if i∈block j then
    (if i∈pair j then -11 else 5) else 0 : ℤ)) = -2 := by decide +kernel

end OMA.PhanSidon


namespace OMA.PhanSidon
open Finset OMA.PhanSupport OMA.PhanTransfer

theorem top_mem : (univ : Finset P)∈family := by
  apply mem_image.mpr
  refine ⟨∅,mem_biUnion.mpr ⟨0,mem_univ _,?_⟩,by simp⟩
  simp [rows]

theorem family_closed (A : Finset P) (ha : A∈family) (B : Finset P) (hb : B∈family) :
    A∪B∈family := by
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨X∩Y,all_closed _ hX _ hY,sdiff_inter_distrib_right univ X Y⟩

theorem uncomplement : complementFamily univ family=allRows := by
  ext A
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hB
    simpa [sdiff_sdiff_eq_sdiff_union (subset_univ A)] using hA
  · intro h
    exact mem_image.mpr ⟨univ \ A,mem_image.mpr ⟨A,h,rfl⟩,by simp [sdiff_sdiff_eq_sdiff_union (subset_univ A)]⟩

theorem event_score (j i : P) (hi : i∈block j) :
    balance family (event j) i = if i∈pair j then -11 else 5 := by
  have c := complement_score (U:=univ) (F:=family) (fun A _ => subset_univ A)
    (subset_univ (event j)) (mem_univ i)
  rw [uncomplement,show univ \ event j=block j by
    unfold event;simp [sdiff_sdiff_eq_sdiff_union (subset_univ (block j))],window,local_scores j i hi] at c
  exact c.symm

private theorem event_sum (f : Finset P → ℝ) :
    (∑ B∈(univ : Finset P).powersetCard 25, coefficient B*f B) = ∑ j : P, f (event j) := by
  have sub : events⊆(univ : Finset P).powersetCard 25 := by
    intro B h;obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,layer j⟩
  have eq : ((univ : Finset P).powersetCard 25).filter (·∈events)=events := by
    ext B;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  calc
    _ = ∑ B∈(univ : Finset P).powersetCard 25, if B∈events then f B else 0 := by
      apply sum_congr rfl;intro B _;by_cases h : B∈events <;> simp [coefficient,h]
    _ = ∑ B∈events,f B := by rw [←sum_filter,eq]
    _ = _ := sum_image (fun _ _ _ _ h => event_injective h)

theorem exact_excess (i : P) :
    (∑ A∈family.filter (i∈·),∑ B∈(A.erase i).powersetCard 25,coefficient B) -
    (∑ A∈family.filter (i∉·),∑ B∈A.powersetCard 25,coefficient B) = -2 := by
  rw [point_excess (U:=univ) family (fun A _ => subset_univ A) 25 coefficient i,event_sum]
  have sums :
      (∑ j : P, if i∈event j then 0 else (balance family (event j) i:ℝ)) =
      ∑ j : P, ((if i∈block j then (if i∈pair j then -11 else 5) else 0 : ℤ) : ℝ) := by
    apply sum_congr rfl;intro j _
    by_cases h : i∈block j
    · simp only [event,mem_sdiff,mem_univ,true_and,h,not_true_eq_false,if_false,if_true]
      rw [show balance family (univ \ block j) i = _ from event_score j i h]
    · simp [event,h]
  rw [sums,←Int.cast_sum,cycle_scores];norm_num

theorem arbitrary_layer_counterexample :
    (∀ B, 0 ≤ coefficient B) ∧
    ¬ ∃ i : P, (∑ A∈family.filter (i∉·),∑ B∈A.powersetCard 25,coefficient B) ≤
      ∑ A∈family.filter (i∈·),∑ B∈(A.erase i).powersetCard 25,coefficient B := by
  constructor
  · intro B;by_cases h : B∈events <;> simp [coefficient,h]
  · rintro ⟨i,h⟩;have e := exact_excess i;linarith

end OMA.PhanSidon


namespace OMA.PhanSidon
open Finset

private def alternative : Finset P := univ \ {0,1,2,3,4,5}

private theorem alt_size : alternative.card=25 := by decide +kernel
private theorem alt_missing : alternative∉events := by decide +kernel
private theorem seen : ∀ i : P,∃ j : P,i∈event j := by decide +kernel

/-- All counterexample coefficients are taken on the same 25-subset layer.
Even over all real coordinate values they cannot be products of one common vector. -/
theorem not_product :
    ¬ ∃ x : P→ℝ, ∀ B ∈ (univ : Finset P).powersetCard 25, coefficient B=∏ i∈B,x i := by
  rintro ⟨x,hx⟩
  have nz (i : P) : x i≠0 := by
    obtain ⟨j,hj⟩ := seen i
    have e := hx (event j) (mem_powersetCard.mpr ⟨subset_univ _,layer j⟩)
    have h1 : event j∈events := mem_image.mpr ⟨j,mem_univ _,rfl⟩
    simp only [coefficient,h1,if_true] at e
    exact (prod_ne_zero_iff.mp (show (∏ k∈event j,x k)≠0 by rw [←e];norm_num)) i hj
  have e := hx alternative (mem_powersetCard.mpr ⟨subset_univ _,alt_size⟩)
  simp only [coefficient,alt_missing,if_false] at e
  exact (prod_ne_zero_iff.mpr (fun i _ => nz i)) e.symm

theorem minimum_member_size (A : Finset P) (ha : A∈family) : 25≤A.card := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,hS⟩ := mem_biUnion.mp hS
  have ss := mem_powerset.mp (mem_filter.mp hS).1
  have c : ∀ j:P,(block j).card=6 := by decide +kernel
  have hle := card_le_card ss
  rw [c j] at hle
  rw [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin];omega

end OMA.PhanSidon

#print axioms OMA.PhanSidon.family_closed
#print axioms OMA.PhanSidon.top_mem
#print axioms OMA.PhanSidon.minimum_member_size
#print axioms OMA.PhanSidon.exact_excess
#print axioms OMA.PhanSidon.arbitrary_layer_counterexample
#print axioms OMA.PhanSidon.not_product
