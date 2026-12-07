import Mathlib
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Data.Fintype.Prod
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




namespace OMA.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]
theorem score_as_sum (D : Finset (Finset α)) (i : α) :
  score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1) := by
  have signed (T : Finset α) : (if i∈T then (-1:ℤ) else 1) = 1 - 2*(if i∈T then 1 else 0) := by
    split <;> decide
  simp_rw [signed]
  rw [sum_sub_distrib,←mul_sum]
  simp [score,column]


end OMA.PhanSupport
-- Reduction mo-514705.R1.H2.R1.H2.R1.H2.R2 of step mo-514705.R1.H2.R1.H2.R1.H2
-- Credit: @JJYYY-JJY

/-! The codimension-five case of the weighted union-closed inequality when all coatoms occur. -/

namespace OMA.CommonSink.Previous

open Finset

private theorem rank_subset {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hG : ∀ D ∈ G, D ⊆ T) (r : ℕ) :
    G.filter (fun D => D.card = r) ⊆ T.powersetCard r := by
  intro D hD
  obtain ⟨hD, hr⟩ := Finset.mem_filter.mp hD
  exact Finset.mem_powersetCard.mpr ⟨hG D hD, hr⟩

private theorem triple_extensions {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) {P : Finset α} (hP : P ∈ T.powersetCard 2) :
    ((G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)).card ≤
      if P ∈ G then 3 else 1 := by
  obtain ⟨hPT, hp⟩ := Finset.mem_powersetCard.mp hP
  let E := (G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)
  have hD (D : Finset α) (h : D ∈ E) : D ∈ G ∧ D.card = 3 ∧ P ⊆ D := by
    simpa [E, Finset.mem_filter, and_assoc] using h
  by_cases hg : P ∈ G
  · rw [if_pos hg]
    calc E.card ≤ ((T \ P).powersetCard 1).card := by
          refine Finset.card_le_card_of_injOn (fun D => D \ P) ?_ ?_
          · intro D hd
            obtain ⟨hdG, hdc, hpd⟩ := hD D hd
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left P (hG D hdG), by
              rw [Finset.card_sdiff_of_subset hpd, hdc, hp]⟩
          · intro D hd D' hd' he
            change D \ P = D' \ P at he
            rw [← Finset.union_sdiff_of_subset (hD D hd).2.2,
              ← Finset.union_sdiff_of_subset (hD D' hd').2.2, he]
      _ = 3 := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hPT, hT, hp]; decide
  · rw [if_neg hg]
    by_contra! hbig
    obtain ⟨D, hd, D', hd', hneq⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨hdG, hdc, hpd⟩ := hD D hd
    obtain ⟨hdG', hdc', hpd'⟩ := hD D' hd'
    have hlt : (D ∩ D').card < 3 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₂ := D') (s₁ := D))
      by_contra! hge
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := D') (s₁ := D)) (by omega)
      have hsub : D ⊆ D' := heq ▸ Finset.inter_subset_right
      exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_inter hpd hpd') (by omega)
    exact hg (he ▸ hclosed D hdG D' hdG')

private theorem triple_pair_bound {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) :
    3 * (G.filter (fun D => D.card = 3)).card ≤
      10 + 2 * (G.filter (fun D => D.card = 2)).card := by
  classical
  let Tr := G.filter (fun D => D.card = 3)
  let Pairs := T.powersetCard 2
  have hpairs : Pairs.card = 10 := by simp [Pairs, Finset.card_powersetCard, hT]; decide
  have hin (P : Finset α) :
      (P ∈ Pairs.filter (· ∈ G)) ↔ P ∈ G.filter (fun D => D.card = 2) := by
    simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hG P h.1, h.2⟩, h.1⟩⟩
  have hcount (D : Finset α) (hD : D ∈ Tr) :
      (Pairs.filter fun P => P ⊆ D).card = 3 := by
    obtain ⟨hdG, hdc⟩ := Finset.mem_filter.mp hD
    have he : (Pairs.filter fun P => P ⊆ D) = D.powersetCard 2 := by
      ext P
      simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hG D hdG), h.2⟩, h.1⟩⟩
    rw [he, Finset.card_powersetCard, hdc]
    decide
  calc
    3 * Tr.card = (∑ D ∈ Tr, ∑ P ∈ Pairs, (if P ⊆ D then 1 else 0)) := by
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      rw [Finset.sum_congr rfl hcount]
      simp [mul_comm]
    _ = (∑ P ∈ Pairs, (Tr.filter fun D => P ⊆ D).card) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ (∑ P ∈ Pairs, (if P ∈ G then 3 else 1)) :=
      Finset.sum_le_sum (fun P hP => triple_extensions hT hG hclosed hP)
    _ = 10 + 2 * (G.filter (fun D => D.card = 2)).card := by
      have hsum : (∑ P ∈ Pairs, if P ∈ G then 3 else 1) =
          ∑ P ∈ Pairs, (1 + (if P ∈ G then 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro P _
        split <;> simp_all
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, hpairs, Finset.ext hin, mul_comm]
      simp

theorem five_point_complement_average {α : Type*} [DecidableEq α] {T : Finset α}
    (G : Finset (Finset α)) (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) (h0 : ∅ ∈ G)
    (h1 : ∀ i ∈ T, ({i} : Finset α) ∈ G) :
    0 ≤ ∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ)) := by
  classical
  let L (r : ℕ) := G.filter (fun D => D.card = r)
  have hk (r : ℕ) : (L r).card ≤ (5 : ℕ).choose r := by
    simpa [Finset.card_powersetCard, hT] using Finset.card_le_card (rank_subset hG r)
  have hc0 : (L 0).card = 1 := by
    have hzero : L 0 = {∅} := by
      ext D
      rcases eq_or_ne D ∅ with rfl | hn
      · simp [L, h0]
      · simp [L, hn, Finset.card_eq_zero]
    simp [hzero]
  have hc1 : (L 1).card = 5 := by
    have hL1 : L 1 = T.powersetCard 1 := by
      refine le_antisymm (rank_subset hG 1) ?_
      intro D hD
      obtain ⟨hDT, hd⟩ := Finset.mem_powersetCard.mp hD
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
      exact Finset.mem_filter.mpr ⟨h1 i (hDT (Finset.mem_singleton_self i)), by simp⟩
    simp [hL1, Finset.card_powersetCard, hT]
  have hc5 : (L 5).card ≤ 1 := by simpa using hk 5
  have hc4 : (L 4).card ≤ 5 := by simpa using hk 4
  have hc3 : (L 3).card ≤ 10 := (hk 3).trans (by decide)
  have h23 : 3 * (L 3).card ≤ 10 + 2 * (L 2).card := triple_pair_bound hT hG hclosed
  have h6 : ∀ D ∈ G, D.card ∈ Finset.range 6 := by
    intro D hD
    have := Finset.card_le_card (hG D hD)
    rw [hT] at this
    exact Finset.mem_range.mpr (by omega)
  have hexpand : (∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ))) =
      ∑ r ∈ Finset.range 6, ((L r).card : ℤ) * (5 - 2 * (r : ℤ)) := by
    symm
    calc _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (r : ℤ)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (D.card : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_filter.mp hD).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to h6 _
  rw [hexpand]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1]
  push_cast
  norm_num
  by_cases heq : (L 4).card = 5
  · have hfull : L 4 = T.powersetCard 4 :=
      Finset.eq_of_subset_of_card_le (rank_subset hG 4) (by simp [heq, Finset.card_powersetCard, hT])
    have hdel : ∀ i ∈ T, T.erase i ∈ G := by
      intro i hi
      have hm : T.erase i ∈ T.powersetCard 4 := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i T, by rw [Finset.card_erase_of_mem hi, hT]⟩
      exact (Finset.mem_filter.mp (hfull ▸ hm)).1
    have hcomp : ∀ E ⊆ T, E.Nonempty → T \ E ∈ G := by
      intro E
      induction E using Finset.induction_on with
      | empty => simp
      | @insert i E hi ih =>
        intro hET _
        have hiT := hET (Finset.mem_insert_self i E)
        by_cases hn : E.Nonempty
        · have hE := ih ((Finset.subset_insert i E).trans hET) hn
          have he : T \ insert i E = T.erase i ∩ (T \ E) := by
            ext x
            simp [and_left_comm]
          rw [he]
          exact hclosed _ (hdel i hiT) _ hE
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simpa [Finset.sdiff_singleton_eq_erase] using hdel i hiT
    have hL2 : T.powersetCard 2 ⊆ L 2 := by
      intro D hD
      obtain ⟨hd, hdc⟩ := Finset.mem_powersetCard.mp hD
      have hDcomp : (T \ D).card = 3 := by rw [Finset.card_sdiff_of_subset hd, hT, hdc]
      have hg := hcomp (T \ D) Finset.sdiff_subset (Finset.card_pos.mp (by omega))
      rw [Finset.sdiff_sdiff_eq_self hd] at hg
      exact Finset.mem_filter.mpr ⟨hg, hdc⟩
    have hc2 : 10 ≤ (L 2).card := by
      have hle := Finset.card_le_card hL2
      rwa [Finset.card_powersetCard, hT, show (5 : ℕ).choose 2 = 10 by decide] at hle
    omega
  · omega

end OMA.CommonSink.Previous

namespace OMA.CommonSink
open Finset OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]
theorem weighted_transfer_nonzero {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∃ k∈U,0<w k)
    (hscore : ∀ B ∈ U.powersetCard m, 0 ≤ ∑ k ∈ U \ B, (w k : ℤ)*balance F B k)
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    ∃ k ∈ U, (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  by_contra! neg
  let f (k : α) := (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ))))
  have bad (k) (hk : k∈U) : f k≤0 := by
    dsimp only [f];rw [←mul_sum,←point_excess F hsub];exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_neg.mpr (neg k hk)).le
  have serious : ∃ k ∈ U,
      (∑ B ∈ U.powersetCard m, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) < 0 := by
    obtain ⟨k,hk,pos⟩ := hw
    refine ⟨k,hk,?_⟩
    rw [← mul_sum,← point_excess F hsub]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast pos) (sub_neg.mpr (neg k hk))
  have hneg := sum_neg' bad serious
  dsimp only [f] at hneg
  rw [sum_comm] at hneg
  refine (not_lt_of_ge (sum_nonneg fun B hB => ?_)) hneg
  have eq : (∑ k ∈ U, (w k : ℝ)*(c B*(if k ∈ B then 0 else (balance F B k:ℝ)))) =
       c B * (∑ k ∈ U \ B, (w k : ℝ)*(balance F B k:ℝ)) := by
    rw [mul_sum,sdiff_eq_filter, sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases h : k ∈ B
    · simp [h]
    · simp [h]; ring
  rw [eq]
  apply mul_nonneg (hc B)
  exact_mod_cast hscore B hB

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Count high rows by the distinct principal cores visible outside the chosen core. -/
theorem core_count (D : Finset (Finset α)) (W : Finset α) (a : α) (K : α→Finset α)
    (extensive : ∀z,z∈K z) (least : ∀X∈D,∀z∈X,K z⊆X)
    (realized : ∀X∈D,∀z∈X,K z∈D) (maximal : ∀X∈D,∀z∈X,K a⊆K z → K z=K a)
    (base : Finset (Finset α)) (hb : ∀Y∈base,Y∈D ∧ Y⊆K a ∧ a∉Y)
    (active : (column (trace D W) a).Nonempty) :
    ∃t≤(W\K a).card, (column (trace D W) a).card≤2^t ∧
      base.card+t≤((trace D W).filter (a∉·)).card := by
  classical
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  let V := (W\K a).filter (fun i => ∃X∈H,i∈X)
  let T := V.image K
  have hsub (X) (hX:X∈H) : X⊆W := (mem_filter.mp (mem_filter.mp hX).1).2
  have hD (X) (hX:X∈H) : X∈D := (mem_filter.mp (mem_filter.mp hX).1).1
  have contains (X) (hX:X∈H) : K a⊆X := least X (hD _ hX) a (mem_filter.mp hX).2
  obtain ⟨X₀,h₀⟩ := active
  have kw : K a⊆W := (contains X₀ h₀).trans (hsub X₀ h₀)
  have tv : T.card≤(W\K a).card := card_image_le.trans (card_le_card (filter_subset _ _))
  have inT (X) (hx:X∈H) : (X\K a).image K⊆T := by
    apply image_subset_image
    intro i hi
    obtain ⟨ix,nk⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub _ hx ix,nk⟩,X,hx,ix⟩
  have incl (X) (hx:X∈H) (Y) (hy:Y∈H) (eq : (X\K a).image K=(Y\K a).image K) : X⊆Y := by
    intro i ix
    by_cases ik : i∈K a
    · exact contains _ hy ik
    · have hit : K i∈(Y\K a).image K := eq ▸ mem_image_of_mem _ (mem_sdiff.mpr ⟨ix,ik⟩)
      obtain ⟨j,jy,e⟩ := mem_image.mp hit
      exact (least Y (hD _ hy) j (mem_sdiff.mp jy).1) (e ▸ extensive i)
  have hc : H.card≤T.powerset.card := by
    apply card_le_card_of_injOn (fun X => (X\K a).image K)
    · exact fun X hx => mem_powerset.mpr (inT _ hx)
    · intro X hx Y hy h
      exact Subset.antisymm (incl _ hx _ hy h) (incl _ hy _ hx h.symm)
  rw [card_powerset] at hc
  have outside (Y) (hy:Y∈T) : ∃i∈Y,i∉K a := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    exact ⟨i,extensive i,(mem_sdiff.mp (mem_filter.mp hi).1).2⟩
  have lowT : T⊆L := by
    intro Y hy
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    obtain ⟨outside,⟨X,hX,ix⟩⟩:=mem_filter.mp hi
    have d := realized X (hD _ hX) i ix
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨d,(least X (hD _ hX) i ix).trans (hsub _ hX)⟩,?_⟩
    intro ak
    have same := maximal X (hD _ hX) i ix (least _ d a ak)
    exact (mem_sdiff.mp outside).2 (same ▸ extensive i)
  have lowB : base⊆L := fun Y hy => mem_filter.mpr ⟨mem_filter.mpr ⟨(hb Y hy).1,(hb Y hy).2.1.trans kw⟩,(hb Y hy).2.2⟩
  have dis : Disjoint base T := disjoint_left.mpr (by
    intro Y hY yT
    obtain ⟨i,iy,no⟩:=outside Y yT
    exact no ((hb _ hY).2.1 iy))
  have lo := card_le_card (union_subset lowB lowT)
  rw [card_union_of_disjoint dis] at lo
  exact ⟨T.card,tv,hc,lo⟩

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- The least row through an active point, with a singleton convention at inactive points. -/
noncomputable def principal (D : Finset (Finset α)) (a : α) : Finset α :=
  if h : (column D a).Nonempty then
    Classical.choose ((column D a).exists_min_image Finset.card h)
  else {a}

lemma properties (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (a : α) :
    a∈principal D a ∧ ∀X∈D,a∈X → principal D a∈D ∧ principal D a⊆X := by
  classical
  by_cases hit : (column D a).Nonempty
  · let E := (column D a).exists_min_image Finset.card hit
    have min := Classical.choose_spec E
    have p : principal D a=Classical.choose E := dif_pos hit
    rw [p]
    obtain ⟨eD,ae⟩ := mem_filter.mp min.1
    refine ⟨ae,?_⟩
    intro X hX ax
    have h : Classical.choose E ∩ X∈column D a := mem_filter.mpr ⟨meet _ eD _ hX,mem_inter.mpr ⟨ae,ax⟩⟩
    have eq := eq_of_subset_of_card_le inter_subset_left (min.2 _ h)
    exact ⟨eD,eq ▸ inter_subset_right⟩
  · rw [principal,dif_neg hit]
    exact ⟨mem_singleton_self _,fun X hX ax => (hit ⟨X,mem_filter.mpr ⟨hX,ax⟩⟩).elim⟩

/-- A maximal core with four points, or a non-atomic maximal core with three,
makes its coordinate good separately on every five-window. -/
theorem maximal_core_score (D : Finset (Finset α)) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) (bot : ∅∈D)
    (a : α) (maximal : ∀X∈D,∀z∈X,principal D a⊆principal D z → principal D z=principal D a)
    (shape : 4≤(principal D a).card ∨ 3≤(principal D a).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂principal D a)
    (W : Finset α) (size : W.card=5) : 0≤score (trace D W) a := by
  classical
  let K := principal D
  let H := column (trace D W) a
  let L := (trace D W).filter (a∉·)
  have tot : H.card+L.card=(trace D W).card := card_filter_add_card_filter_not _
  change 0≤((trace D W).card:ℤ)-2*(H.card:ℤ)
  by_cases nh : H.Nonempty
  · obtain ⟨X,hX⟩:=nh
    have nh : H.Nonempty := ⟨X,hX⟩
    obtain ⟨xl,xin⟩ := mem_filter.mp hX
    obtain ⟨xd,xw⟩ := mem_filter.mp xl
    have least (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i⊆Y := ((properties D meet i).2 Y hy iy).2
    have real (Y) (hy:Y∈D) (i) (iy:i∈Y) : K i∈D := ((properties D meet i).2 Y hy iy).1
    have eng := core_count D W a K (fun z => (properties D meet z).1) least real maximal
    have c : (W\K a).card=5-(K a).card := by rw [card_sdiff_of_subset ((least _ xd _ xin).trans xw),size]
    rcases shape with large|⟨medium,Y,yD,yne,ss⟩
    · obtain ⟨t,ht,hp,hl⟩ := eng {∅} (fun T h => by
        obtain rfl:=mem_singleton.mp h;exact ⟨bot,empty_subset _,notMem_empty _⟩) nh
      change 4≤(K a).card at large
      rw [c] at ht; simp only [card_singleton] at hl
      change H.card≤2^t at hp;change 1+t≤L.card at hl
      have small : t≤1 := by omega
      interval_cases t <;> omega
    · have away : a∉Y := fun ay => (ss.not_ge (least Y yD a ay))
      obtain ⟨t,ht,hp,hl⟩ := eng {∅,Y} (fun T h => by
        rcases mem_insert.mp h with e|e
        · subst T;exact ⟨bot,empty_subset _,notMem_empty _⟩
        · obtain rfl := mem_singleton.mp e;exact ⟨yD,ss.le,away⟩) nh
      change 3≤(K a).card at medium
      have two : ({∅,Y}:Finset (Finset α)).card=2 := by simp [yne.ne_empty.symm]
      rw [c] at ht;rw [two] at hl
      change H.card≤2^t at hp;change 2+t≤L.card at hl
      have small : t≤2 := by omega
      interval_cases t <;> omega
  · have cz : H.card=0 := by simp [Finset.not_nonempty_iff_eq_empty.mp nh]
    omega
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

private theorem mass_by_level (W : Finset α) (G : Finset (Finset α)) (wu : W.card ≤4)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G) :
    0 ≤ ∑X∈G,((W.card:ℤ)-2*(X.card:ℤ)) := by
  classical
  let lvl (k:ℕ) := G.filter (fun X => X.card=k)
  have hk (k) : (lvl k).card≤W.card.choose k := by
    rw [←card_powersetCard]
    refine card_le_card (fun X hx => mem_powersetCard.mpr ⟨sub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have z : lvl 0={∅} := by ext X;by_cases e:X=∅ <;> simp [lvl,e,bot]
  have o : lvl 1=W.powersetCard 1 := by
    ext X;constructor
    · intro h;exact mem_powersetCard.mpr ⟨sub X (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    · intro h
      obtain ⟨xw,xd⟩:=mem_powersetCard.mp h
      obtain ⟨i,rfl⟩:=card_eq_one.mp xd
      exact mem_filter.mpr ⟨sing _ (xw (mem_singleton_self _)),card_singleton _⟩
  have sum := sum_fiberwise_of_maps_to (s:=G) (g:=fun X:Finset α => X.card)
    (f:=fun X:Finset α => (W.card:ℤ)-2*(X.card:ℤ)) (t:=range 5)
    (fun X hX => mem_range.mpr (by have := card_le_card (sub _ hX);omega))
  have eq : ∑ X∈G,((W.card:ℤ)-2*(X.card:ℤ)) =
      ∑k∈range 5,((lvl k).card:ℤ)*((W.card:ℤ)-2*(k:ℤ)) := by
    rw [←sum]
    apply sum_congr rfl;intro k _
    trans ∑ _X∈lvl k, ((W.card:ℤ)-2*(k:ℤ))
    · apply sum_congr rfl;intro X hx;rw [(mem_filter.mp hx).2]
    · simp [mul_sub]
  rw [eq]
  have zero : (lvl 0).card=1 := by rw [z,card_singleton]
  have one : (lvl 1).card=W.card := by rw [o,card_powersetCard,Nat.choose_one_right]
  have two:=hk 2;have three:=hk 3;have four:=hk 4
  simp only [sum_range_succ,sum_range_zero,zero_add,zero,one]
  generalize hw : W.card=t at wu two three four ⊢
  interval_cases t
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤0 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤1 at two
    change (lvl 3).card≤0 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤3 at two
    change (lvl 3).card≤1 at three
    change (lvl 4).card≤0 at four
    norm_num;omega
  · change (lvl 2).card≤6 at two
    change (lvl 3).card≤4 at three
    change (lvl 4).card≤1 at four
    norm_num;omega

theorem small_scores (W : Finset α) (G : Finset (Finset α)) (wc : W.card≤5)
    (sub : ∀X∈G,X⊆W) (bot : ∅∈G) (sing : ∀i∈W,{i}∈G)
    (meet : ∀X∈G,∀Y∈G,X∩Y∈G) :
    0≤∑i∈W, score G i := by
  have row (i) : ((column G i).card:ℤ) = ∑X∈G,(if i∈X then (1:ℤ) else 0) := by rw [←sum_filter];simp [column]
  have col (X) (hX:X∈G) : (∑i∈W,(if i∈X then (1:ℤ) else 0))=(X.card:ℤ) := by
    rw [←sum_filter]
    have eq : W.filter (·∈X)=X := by ext j;simp only [mem_filter];exact ⟨And.right,fun h=>⟨sub _ hX h,h⟩⟩
    simp [eq]
  simp_rw [score,row]
  rw [sum_sub_distrib,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul]
  have mass : 0≤∑X∈G,((W.card:ℤ)-2*(X.card:ℤ)) := by
    by_cases five : W.card=5
    · simpa [five] using Previous.five_point_complement_average G five sub meet bot sing
    · exact mass_by_level W G (by omega) sub bot sing
  rw [sum_sub_distrib,←mul_sum] at mass
  simp only [sum_const,nsmul_eq_mul] at mass
  rwa [sum_congr rfl col,mul_comm (W.card:ℤ)]
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Collapse disjoint atoms to representatives. Only atoms completely visible
in the window can occur; all other visible representatives have positive score. -/
theorem atom_window (U : Finset α) (D : Finset (Finset α)) (r : α→α)
    (rep : ∀i∈U,r i∈U ∧ r (r i)=r i)
    (saturated : ∀X∈D,∀i∈U,i∈X ↔ r i∈X)
    (atoms : ∀i∈U,U.filter (fun j => r j=r i)∈D)
    (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (W : Finset α) (wu : W⊆U) (wc : W.card≤5) :
    0≤∑i∈W, (if r i=i then (1:ℤ) else 0)*score (trace D W) i := by
  classical
  let G := trace D W
  let L := G.image (fun X => X.image r)
  let J := W.filter (fun i => r i=i)
  let T := J.filter (fun i => ∃X∈G,i∈X)
  have gu (X) (hx:X∈G) : X⊆U := (mem_filter.mp hx).2.trans wu
  have member (X) (hx:X∈G) (i) (iu:i∈U) : r i∈X.image r ↔ i∈X := by
    constructor
    · intro h;obtain ⟨j,jx,eq⟩:=mem_image.mp h
      exact (saturated _ (mem_filter.mp hx).1 _ iu).mpr (eq ▸ (saturated _ (mem_filter.mp hx).1 _ (gu X hx jx)).mp jx)
    · exact mem_image_of_mem _
  have inj : Set.InjOn (fun X : Finset α => X.image r) ↑G := by
    intro X hx Y hy eq
    change X.image r=Y.image r at eq
    ext i
    by_cases iu : i∈U
    · rw [←member X hx i iu,←member Y hy i iu,eq]
    · exact ⟨fun h => (iu (gu _ hx h)).elim,fun h => (iu (gu _ hy h)).elim⟩
  have su (A) (ha:A∈L) : A⊆T := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    intro i hi
    obtain ⟨j,jx,rfl⟩:=mem_image.mp hi
    have ju := gu X hX jx
    have x := (saturated _ (mem_filter.mp hX).1 _ ju).mp jx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hX).2 x,(rep _ ju).2⟩,X,hX,x⟩
  have tl : T.card≤5 := (card_le_card ((filter_subset _ _).trans (filter_subset _ _):T⊆W)).trans wc
  have zero : ∅∈G := mem_filter.mpr ⟨bot,empty_subset _⟩
  have zero' : ∅∈L := mem_image.mpr ⟨∅,zero,image_empty _⟩
  have sing (i) (it:i∈T) : {i}∈L := by
    obtain ⟨ij,⟨X,hX,ix⟩⟩:=mem_filter.mp it
    obtain ⟨iw,ri⟩:=mem_filter.mp ij
    let A := U.filter (fun j => r j=r i)
    have hit : A⊆X := by
      intro j hj
      obtain ⟨ju,e⟩:=mem_filter.mp hj
      exact (saturated _ (mem_filter.mp hX).1 _ ju).mpr (e ▸ ri.symm ▸ ix)
    refine mem_image.mpr ⟨A,mem_filter.mpr ⟨atoms i (wu iw),hit.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_singleton.mpr ((mem_filter.mp hy).2.trans ri)
    · intro h
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨wu iw,rfl⟩,ri.trans (mem_singleton.mp h).symm⟩
  have closed (A) (ha:A∈L) (B) (hb:B∈L) : A∩B∈L := by
    obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩:=mem_image.mp hb
    refine mem_image.mpr ⟨X∩Y,mem_filter.mpr ⟨meet _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1,
      inter_subset_left.trans (mem_filter.mp hX).2⟩,?_⟩
    ext j;constructor
    · intro h;obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hy).1,mem_image_of_mem _ (mem_inter.mp hy).2⟩
    · intro h;obtain ⟨y,yx,rfl⟩:=mem_image.mp (mem_inter.mp h).1
      exact mem_image_of_mem _ (mem_inter.mpr ⟨yx,(member Y hY y (gu X hX yx)).mp (mem_inter.mp h).2⟩)
  have sc (i) (it:i∈T) : score L i=score G i := by
    obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp it).1
    rw [score_as_sum,score_as_sum]
    dsimp only [L]
    rw [sum_image inj]
    apply sum_congr rfl;intro X hX
    have e : i∈X.image r ↔ i∈X := by simpa only [ri] using member X hX i (wu iw)
    simp only [e]
  have good := small_scores T L tl su zero' sing closed
  have trg : ∑i∈W,(if r i=i then (1:ℤ) else 0)*score (trace D W) i=∑i∈J,score G i := by
    dsimp only [J];rw [sum_filter];apply sum_congr rfl;intro i _;by_cases e:r i=i <;> simp [e,G]
  rw [trg]
  apply good.trans
  rw [sum_congr rfl sc]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro i ij no
  have zeroCol : column G i=∅ := eq_empty_iff_forall_notMem.mpr
    (fun X h => no (mem_filter.mpr ⟨ij,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩))
  simp [score,zeroCol]
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [LinearOrder α]

/-- Common witnesses for all independent coefficients when the complement
system contains no forced singleton point. -/
theorem no_sink_weights (U : Finset α) (D : Finset (Finset α)) (ne : U.Nonempty)
    (sub : ∀X∈D,X⊆U) (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (free : ∀i∈U,∀j∈U,i≠j → {j}∈D → ¬(∀X∈D,i∈X → j∈X)) :
    ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 →
      0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
  classical
  let K := principal D
  have ext' (i) : i∈K i := (properties D meet i).1
  have least (X) (hx:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 X hx ix).2
  have realized (X) (hx:X∈D) (i) (ix:i∈X) : K i∈D := ((properties D meet i).2 X hx ix).1
  have singleWeight (i) (iu:i∈U) (win : ∀W⊆U,W.card=5 → 0≤score (trace D W) i) :
      ∃w:α→ℕ,(∃i∈U,0<w i) ∧ ∀W⊆U,W.card=5 → 0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
    refine ⟨fun j => if j=i then 1 else 0,⟨i,iu,by simp⟩,?_⟩
    intro W wu wc
    by_cases iw:i∈W <;> simp [Nat.cast_ite,ite_mul,iw,win W wu wc]
  by_cases full : ∀i∈U,∃X∈D,i∈X
  swap
  · push Not at full
    obtain ⟨i,iu,abs⟩:=full
    apply singleWeight i iu
    intro W _ _
    have col : column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h => abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,col]
  have kd (i) (iu:i∈U) : K i∈D := by obtain ⟨X,xd,ix⟩:=full i iu;exact realized _ xd _ ix
  let Max (i:α) := ∀X∈D,∀z∈X,K i⊆K z → K z=K i
  let Shape (i:α) := 4≤(K i).card ∨ 3≤(K i).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K i
  by_cases ready : ∃i∈U,Max i ∧ Shape i
  · obtain ⟨i,iu,mx,sh⟩:=ready
    exact singleWeight i iu (fun W _ wc => maximal_core_score D meet bot i mx sh W wc)
  have atom (i) (iu:i∈U) (Y) (yD:Y∈D) (ypos:Y.Nonempty) (yk:Y⊆K i) : Y=K i := by
    let A := U.filter (fun j => K i⊆K j)
    have ai : i∈A := mem_filter.mpr ⟨iu,Subset.rfl⟩
    obtain ⟨z,za,big⟩ := A.exists_max_image (fun j => (K j).card) ⟨i,ai⟩
    obtain ⟨zu,iz⟩ := mem_filter.mp za
    have mz : Max z := by
      intro X xd j jx zj
      exact eq_of_subset_of_card_le zj (big j (mem_filter.mpr ⟨sub X xd jx,iz.trans zj⟩)) |>.symm
    have no : ¬Shape z := fun sh => ready ⟨z,zu,mz,sh⟩
    have yz := yk.trans iz
    by_contra neq
    have yz' : Y⊂K z := ssubset_of_subset_of_ne yz (fun eq => neq (Subset.antisymm yk (eq.symm ▸ iz)))
    have small : (K z).card≤2 := by
      by_contra! hi
      exact no (Or.inr ⟨hi,Y,yD,ypos,yz'⟩)
    have ones : Y.card=1 := by have := card_lt_card yz';have := card_pos.mpr ypos;omega
    obtain ⟨j,rfl⟩:=card_eq_one.mp ones
    have jz : j∈K z := yz (mem_singleton_self _)
    have zj : z≠j := by
      intro e;subst z
      exact yz'.not_ge (least _ yD _ (mem_singleton_self _))
    exact (free z zu j (sub _ (kd _ zu) jz) zj yD) (fun X xd zx => least _ xd _ zx jz)
  have same (i) (iu:i∈U) (j) (ji:j∈K i) : K j=K i :=
    atom i iu (K j) (kd _ (sub _ (kd i iu) ji)) ⟨j,ext' j⟩ (least _ (kd i iu) _ ji)
  let r (i:α) := (K i).min' ⟨i,ext' i⟩
  have inK (i) : r i∈K i := min'_mem _ _
  have congrK (i j) (h:K i=K j) : r i=r j := by dsimp [r];congr 1
  have repr (i) (iu:i∈U) : r i∈U ∧ r (r i)=r i :=
    ⟨sub _ (kd i iu) (inK i),congrK _ _ (same _ iu _ (inK i))⟩
  have eqcore (i j) (iu:i∈U) (ju:j∈U) : r i=r j ↔ K i=K j := by
    refine ⟨?_,congrK i j⟩
    intro e
    exact (same _ iu _ (inK i)).symm.trans ((congrArg K e).trans (same _ ju _ (inK j)))
  have sat (X) (xD:X∈D) (i) (iu:i∈U) : i∈X ↔ r i∈X := by
    refine ⟨fun h => least _ xD _ h (inK i),?_⟩
    intro h
    exact least _ xD _ h ((same i iu _ (inK i)).symm ▸ ext' i)
  have atomD (i) (iu:i∈U) : U.filter (fun j => r j=r i)∈D := by
    have eq : U.filter (fun j => r j=r i)=K i := by
      ext j;constructor
      · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h;exact (eqcore j i ju iu).mp e ▸ ext' j
      · intro h;exact mem_filter.mpr ⟨sub _ (kd i iu) h,congrK _ _ (same _ iu _ h)⟩
    exact eq ▸ kd _ iu
  obtain ⟨i,iu⟩:=ne
  refine ⟨fun j => if r j=j then 1 else 0,⟨r i,(repr i iu).1,by simp [(repr i iu).2]⟩,?_⟩
  intro W wu wc
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
    atom_window U D r repr sat atomD bot meet W wu wc.le

end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [LinearOrder α]

/-- In codimension five, if no present coatom is forced by any other coordinate,
one coordinate works for each independently nonnegative layer-coefficient assignment. -/
theorem no_forced_coatom (U : Finset α) (F : Finset (Finset α)) (m : ℕ)
    (size : U.card=m+5) (top : U∈F) (sub : ∀A∈F,A⊆U)
    (union : ∀A∈F,∀B∈F,A∪B∈F)
    (free : ∀i∈U,∀j∈U,i≠j → U.erase j∈F → ¬(∀A∈F,i∉A → j∉A))
    (c : Finset α→ℝ) (hc : ∀B,0≤c B) :
    ∃k∈U,(∑A∈F.filter (k∉·),∑B∈A.powersetCard m,c B) ≤
      ∑A∈F.filter (k∈·),∑B∈(A.erase k).powersetCard m,c B := by
  let D := complementFamily U F
  have dd (X) (hX:X∈D) : X⊆U := by obtain ⟨A,_,rfl⟩:=mem_image.mp hX;exact sdiff_subset
  have dn (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (sg:{j}∈D) :
      ¬(∀X∈D,i∈X→j∈X) := by
    intro link
    obtain ⟨A,hA,eq⟩:=mem_image.mp sg
    have r := congrArg (fun T:Finset α => U\T) eq
    simp [sdiff_sdiff_eq_sdiff_union (sub A hA),sdiff_singleton_eq_erase] at r
    exact free i iu j ju ij (r ▸ hA) (fun A hA ai =>
      (mem_sdiff.mp (link (U\A) (mem_image.mpr ⟨_,hA,rfl⟩) (mem_sdiff.mpr ⟨iu,ai⟩))).2)
  obtain ⟨w,pos,score⟩ := no_sink_weights U D (card_pos.mp (by omega)) dd (complement_empty top) (complement_closed union) dn
  apply weighted_transfer_nonzero F sub m w pos _ c hc
  intro B hB
  obtain ⟨bu,bc⟩:=mem_powersetCard.mp hB
  apply (score (U\B) sdiff_subset (by rw [card_sdiff_of_subset bu,size,bc];omega)).trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z:ℤ => (w i:ℤ)*z) (complement_score sub bu (mem_sdiff.mp hi).1)
end OMA.CommonSink
#print axioms OMA.CommonSink.no_forced_coatom
