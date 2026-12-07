import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.EquivFin
/-!
# A single forced coatom in codimension five

The theorem applies to an arbitrary assignment of nonnegative coefficients to
the subsets of size m. In the intersection-closed complement family a maximal
principal intersection first yields either one good coordinate in every window,
or a quotient by inseparable coordinates. In that quotient, each non-atomic
site forces the same center. One set of coordinate weights works on all
five-point windows. The 91 layouts use 92 finite linear certificates.
The final incidence transpose turns these local inequalities into the global claim.
-/
namespace OMA.OneSinkProof.PhanTransfer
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
end OMA.OneSinkProof.PhanTransfer



namespace OMA.OneSinkProof.PhanSupport
open Finset

variable {α : Type*} [DecidableEq α]

def column (D : Finset (Finset α)) (i : α) := D.filter (i ∈ ·)

def trace (D : Finset (Finset α)) (C : Finset α) := D.filter (· ⊆ C)

def score (D : Finset (Finset α)) (i : α) : ℤ :=
  (D.card : ℤ) - 2*((column D i).card : ℤ)

end OMA.OneSinkProof.PhanSupport



/-! Fiber balances under relative complementation of a union-closed family. -/
namespace OMA.OneSinkProof.PhanSupport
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
    score (trace (complementFamily U F) (U \ B)) i = OMA.OneSinkProof.PhanTransfer.balance F B i := by
  rw [score,trace_complement hB,column_complement hi]
  have h₁ : ∀ A ∈ F.filter (B ⊆ ·), A ⊆ U := fun A h => hsub A (mem_filter.mp h).1
  rw [comp_card U _ h₁,comp_card U _ (fun A h => h₁ A (mem_filter.mp h).1)]
  simp [OMA.OneSinkProof.PhanTransfer.balance,filter_filter]

end OMA.OneSinkProof.PhanSupport




namespace OMA.OneSinkProof.PhanSupport
open Finset
variable {α : Type*} [DecidableEq α]
theorem score_as_sum (D : Finset (Finset α)) (i : α) :
  score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1) := by
  have signed (T : Finset α) : (if i∈T then (-1:ℤ) else 1) = 1 - 2*(if i∈T then 1 else 0) := by
    split <;> decide
  simp_rw [signed]
  rw [sum_sub_distrib,←mul_sum]
  simp [score,column]


end OMA.OneSinkProof.PhanSupport
namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanTransfer
variable {α : Type*} [DecidableEq α]
theorem weighted_transfer_nonzero {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (w : α → ℕ) (hw : ∃ k∈U,0 < w k)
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

end OMA.OneSinkProof.CommonSink

namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanSupport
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

end OMA.OneSinkProof.CommonSink

namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanSupport OMA.OneSinkProof.PhanTransfer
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
end OMA.OneSinkProof.CommonSink

namespace OMA.OneSinkProof.PhanSupport
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
lemma column_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    column (D.map (mapEmbedding f).toEmbedding) (f i) =
    (column D i).map (mapEmbedding f).toEmbedding := by
  simp [column, filter_map, Function.comp_def]

lemma score_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    score (D.map (mapEmbedding f).toEmbedding) (f i) = score D i := by
  simp [score,column_map]

end OMA.OneSinkProof.PhanSupport

/-! Exact five-point star trace inequalities for at most one named forced sink. 
The 91 layouts use one membership split and 92 affine certificates. The
arithmetic checker is the same one used in the earlier three-missing cases. -/

namespace OMA.OneSinkProof.FivePartner
open Finset

def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
def v (D : Finset (Finset (Fin 5))) (s : ℕ) : ℤ := if mask s∈D then 1 else 0
theorem vlo (D : Finset (Finset (Fin 5))) (s : ℕ) : 0 ≤ v D s := by unfold v; split <;> decide
theorem vhi (D : Finset (Finset (Fin 5))) (s : ℕ) : v D s ≤ 1 := by unfold v; split <;> decide
theorem vmeet (D : Finset (Finset (Fin 5))) (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (s t : ℕ) :
    v D s + v D t ≤ 1 + v D (s &&& t) := by
  have e : mask (s &&& t)= mask s ∩ mask t := by
    ext i; simp [mask,Nat.testBit_and]
  by_cases hs : mask s∈D
  · by_cases ht : mask t∈D
    · simp [v,hs,ht,e,closed _ hs _ ht]
    · have := vlo D (s &&& t); simpa [v,hs,ht] using this
  · have h1 := vlo D (s &&& t)
    have h2 := vhi D t
    simp only [v,hs,if_false] at *
    omega
end OMA.OneSinkProof.FivePartner

namespace OMA.OneSinkProof.ThreeReplay
open Finset OMA.OneSinkProof.FivePartner
abbrev I := Fin 32
/-- Each row is an affine inequality in the 32 membership indicators. -/
inductive Row where
  | const | lo (i : I) | hi (i : I) | yes (i : I) | no (i : I) | meet (i j k : I)
  deriving DecidableEq, Repr

def Row.c : Row → ℤ
  | .const | .hi _ | .meet .. => 1
  | .yes _ => -1
  | _ => 0

def delta (i j : I) : ℤ := if j=i then 1 else 0
def Row.a (r : Row) (j : I) : ℤ := match r with
  | .const => 0
  | .lo i | .yes i => delta i j
  | .hi i | .no i => -delta i j
  | .meet i l k => delta k j - delta i j - delta l j

def Row.ok (yes no : ℕ) : Row → Bool
  | .yes i => yes.testBit i.val
  | .no i => no.testBit i.val
  | .meet i j k => k.val == (i.val &&& j.val)
  | _ => true

def Aff (c : ℤ) (a : I → ℤ) (x : I → ℤ) : ℤ := c + ∑ j, a j * x j
theorem delta_sum (i : I) (x : I → ℤ) : (∑ j,delta i j * x j)=x i := by
  simp [delta,ite_mul]
theorem row_sound (yes no : ℕ) (D : Finset (Finset (Fin 5)))
    (py : ∀ i : I, yes.testBit i.val=true → mask i.val ∈ D)
    (pn : ∀ i : I, no.testBit i.val=true → mask i.val ∉ D)
    (meet : ∀ X∈D,∀Y∈D,X∩Y∈D) (r : Row) (ok : r.ok yes no) :
    0 ≤ Aff r.c r.a (fun j => v D j.val) := by
  cases r with
  | const => simp [Aff,Row.c,Row.a]
  | lo i => simpa [Aff, Row.c, Row.a,delta_sum] using vlo D i.val
  | hi i =>
    simp [Aff, Row.c,Row.a, neg_mul,sum_neg_distrib,delta_sum]
    have := vhi D i.val
    omega
  | yes i =>
    change yes.testBit i.val = true at ok
    simp only [Aff,Row.c,Row.a,delta_sum]
    simp [v,py i ok]
  | no i =>
    change no.testBit i.val = true at ok
    simp only [Aff,Row.c,Row.a,neg_mul,sum_neg_distrib,delta_sum]
    simp [v,pn i ok]
  | meet i j k =>
    have hk : k.val = (i.val &&& j.val) := beq_iff_eq.mp ok
    simp only [Aff,Row.c,Row.a,sub_mul,sum_sub_distrib,delta_sum]
    rw [hk]
    have := vmeet D meet i.val j.val
    omega

abbrev Terms := List (ℕ × Row)
def total (ts : Terms) (f : Row → ℤ) : ℤ :=
  (ts.map (fun t => (t.1 : ℤ)* f t.2)).sum

theorem total_eval (ts : Terms) (x : I → ℤ) :
    Aff (total ts Row.c) (fun j => total ts (fun r => r.a j)) x =
      total ts (fun r => Aff r.c r.a x) := by
  induction ts with
  | nil => simp [total,Aff]
  | cons t ts ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    unfold Aff at ih ⊢
    simp only [add_mul, sum_add_distrib, mul_add, mul_sum, mul_assoc] at ih ⊢
    linarith

theorem from_certificate (yes no : ℕ) (D : Finset (Finset (Fin 5)))
    (py : ∀ i : I, yes.testBit i.val=true → mask i.val ∈ D)
    (pn : ∀ i : I, no.testBit i.val=true → mask i.val ∉ D)
    (meet : ∀ X∈D,∀Y∈D,X∩Y∈D) (score : I → ℤ) (scale : ℕ) (ts : Terms)
    (pos : 0 < scale) (valid : ts.all (fun t => t.2.ok yes no))
    (hc : total ts Row.c = 0)
    (ha : ∀ j, total ts (fun r => r.a j)=(scale : ℤ)*score j) :
    0 ≤ ∑ j,score j*v D j.val := by
  have nn : 0 ≤ total ts (fun r => Aff r.c r.a (fun j => v D j.val)) := by
    clear hc ha
    induction ts with
    | nil => simp [total]
    | cons t ts ih =>
      simp only [List.all_cons,Bool.and_eq_true] at valid
      simp only [total,List.map_cons,List.sum_cons]
      exact add_nonneg (mul_nonneg (by positivity) (row_sound yes no D py pn meet t.2 valid.1)) (ih valid.2)
  rw [←total_eval,hc] at nn
  simp only [Aff,zero_add,ha,mul_assoc,← mul_sum] at nn
  exact nonneg_of_mul_nonneg_right nn (by exact_mod_cast pos)

end OMA.OneSinkProof.ThreeReplay

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
inductive Role where | source | center | low | high | unused deriving DecidableEq, Repr, BEq

def role (s c l h i : ℕ) : Role :=
  if i < s then .source else if i < s+c then .center else if i < s+c+l then .low else if i < s+c+l+h then .high else .unused

def wt : Role → ℤ
  | .source => 23 | .center => 6 | .low => 12 | .high => 11 | .unused => 0

def forceYes (r : Fin 5→Role) (z : ℕ) : Bool :=
  z==0 || (List.finRange 5).any (fun i => (r i==.center || r i==.low || r i==.high) && z==2^i.val)
  || (List.finRange 5).any (fun i => r i==.center && (List.finRange 5).any
      (fun j => (r j==.source || r j==.high) && z==(2^i.val+2^j.val)))

def forceNo (r : Fin 5→Role) (z : ℕ) : Bool :=
  (List.finRange 5).any (fun i => z.testBit i.val && (r i==.unused ||
    (r i==.source && ! (List.finRange 5).any (fun j => r j==.center && z.testBit j.val))))
  || (List.finRange 5).any (fun i => r i==.center && (List.finRange 5).any
      (fun j => r j==.low && z==(2^i.val+2^j.val)))

def coeff (r : Fin 5→Role) (z : ℕ) := ∑i:Fin 5, wt (r i)*(if z.testBit i.val then (-1:ℤ) else 1)

def Result (s c l h : ℕ) : Prop :=
  let r := fun i : Fin 5 => role s c l h i.val
  ∀ D:Finset (Finset (Fin 5)), (∀j:I,forceYes r j.val=true → mask j.val∈D) →
      (∀j:I,forceNo r j.val=true → mask j.val∉D) →
      (∀X∈D,∀Y∈D,X∩Y∈D) → 0≤∑j:I,coeff r j.val*v D j.val
end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window0 : Result 0 0 0 0 := by
  let r := fun i : Fin 5 => role 0 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∈D := by
    intro j hj
    simp at hj
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := []
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window7 : Result 0 0 1 1 := by
  let r := fun i : Fin 5 => role 0 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23,23,-1,1,-23]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311520:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311520:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(23,.yes 0),(1,.hi 1),(1,.yes 2),(23,.hi 3),(23,.lo 4),(1,.no 5),(1,.lo 6),(23,.no 7),(23,.lo 8),(1,.no 9),(1,.lo 10),(23,.no 11),(23,.lo 12),(1,.no 13),(1,.lo 14),(23,.no 15),(23,.lo 16),(1,.no 17),(1,.lo 18),(23,.no 19),(23,.lo 20),(1,.no 21),(1,.lo 22),(23,.no 23),(23,.lo 24),(1,.no 25),(1,.lo 26),(23,.no 27),(23,.lo 28),(1,.no 29),(1,.lo 30),(23,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window14 : Result 0 0 2 3 := by
  let r := fun i : Fin 5 => role 0 0 2 3 i.val
  intro D py pn meet
  let co : List ℤ := [57,33,33,9,35,11,11,-13,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,13,-11,-11,-35,-9,-33,-33,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(57,.yes 0),(33,.yes 1),(33,.yes 2),(8,.hi 3),(35,.yes 4),(1,.hi 6),(35,.yes 8),(8,.hi 15),(35,.yes 16),(8,.meet 22 21 20),(27,.meet 23 15 7),(9,.meet 26 25 24),(17,.meet 27 7 3),(9,.meet 27 13 9),(3,.meet 27 21 17),(3,.meet 27 22 18),(3,.meet 27 23 19),(5,.meet 28 23 20),(2,.meet 28 25 24),(2,.meet 28 26 24),(1,.hi 29),(11,.meet 29 7 5),(2,.meet 29 11 9),(11,.meet 29 14 12),(8,.meet 29 19 17),(12,.meet 30 7 6),(11,.meet 30 11 10),(2,.meet 30 13 12),(8,.meet 30 19 18),(57,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window21 : Result 0 1 0 0 := by
  let r := fun i : Fin 5 => role 0 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6,6,-6]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(6,.yes 0),(6,.hi 1),(6,.lo 2),(6,.no 3),(6,.lo 4),(6,.no 5),(6,.lo 6),(6,.no 7),(6,.lo 8),(6,.no 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(6,.lo 14),(6,.no 15),(6,.lo 16),(6,.no 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(6,.lo 22),(6,.no 23),(6,.lo 24),(6,.no 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(6,.lo 30),(6,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window28 : Result 0 1 1 2 := by
  let r := fun i : Fin 5 => role 0 1 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [40,28,16,4,18,6,-6,-18,18,6,-6,-18,-4,-16,-28,-40,40,28,16,4,18,6,-6,-18,18,6,-6,-18,-4,-16,-28,-40]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (823:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (823:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441352:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441352:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(40,.yes 0),(28,.yes 1),(16,.yes 2),(14,.no 3),(18,.yes 4),(6,.yes 5),(6,.hi 6),(18,.yes 8),(6,.yes 9),(6,.hi 10),(18,.meet 11 7 3),(4,.hi 12),(16,.hi 13),(28,.hi 14),(40,.hi 15),(40,.lo 16),(28,.lo 17),(16,.lo 18),(4,.lo 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(4,.no 28),(16,.no 29),(28,.no 30),(40,.no 31),(14,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window35 : Result 0 1 4 0 := by
  let r := fun i : Fin 5 => role 0 1 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [54,42,30,18,30,18,6,-6,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,6,-6,-18,-30,-18,-30,-42,-54]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  by_cases hb7 : mask 7∈D
  ·
    have hY : ∀ j:I, (65943:ℕ).testBit j.val=true → mask j.val∈D := by
      have h : ∀ j:I, (65943:ℕ).testBit j.val=true → forceYes r j.val=true ∨ j.val=7 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact py j h
      · simpa only [h] using (show mask 7 ∈ D from hb7)
    have hN : ∀ j:I, (40:ℕ).testBit j.val=true → mask j.val∉D := by
      have h : ∀ j:I, (40:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
      intro j hj
      exact pn j (h j hj)
    let ts : Terms := [(54,.yes 0),(42,.yes 1),(30,.yes 2),(24,.no 3),(30,.yes 4),(24,.no 5),(12,.hi 6),(30,.yes 8),(18,.lo 9),(6,.hi 10),(6,.meet 11 7 3),(12,.hi 12),(6,.meet 13 7 5),(18,.hi 15),(30,.yes 16),(12,.lo 17),(6,.meet 19 7 3),(6,.lo 20),(6,.meet 21 7 5),(18,.meet 22 7 6),(18,.hi 23),(6,.lo 24),(6,.meet 25 23 17),(12,.meet 26 15 10),(6,.meet 26 23 18),(30,.meet 27 7 3),(18,.meet 28 14 12),(30,.meet 29 7 5),(42,.hi 30),(54,.hi 31),(96,.yes 7),(6,.const)]
    apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel
  ·
    have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
      have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
      intro j hj
      exact py j (h j hj)
    have hN : ∀ j:I, (131712:ℕ).testBit j.val=true → mask j.val∉D := by
      have h : ∀ j:I, (131712:ℕ).testBit j.val=true → forceNo r j.val=true ∨ j.val=7 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact pn j h
      · simpa only [h] using (show mask 7 ∉ D from hb7)
    let ts : Terms := [(54,.yes 0),(42,.yes 1),(30,.yes 2),(18,.lo 3),(30,.yes 4),(18,.lo 5),(30,.yes 8),(6,.no 9),(30,.yes 16),(6,.no 17),(6,.meet 22 14 6),(18,.meet 23 15 7),(6,.meet 25 23 17),(6,.meet 26 14 10),(6,.meet 26 22 18),(6,.meet 27 13 9),(12,.meet 27 15 11),(6,.meet 27 21 17),(6,.meet 27 23 19),(6,.meet 28 14 12),(6,.meet 28 22 20),(6,.meet 28 26 24),(18,.meet 29 11 9),(12,.meet 29 19 17),(42,.hi 30),(54,.hi 31),(24,.no 7)]
    apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window42 : Result 1 0 1 1 := by
  let r := fun i : Fin 5 => role 1 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2829625512:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2829625512:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(22,.yes 2),(24,.no 3),(24,.yes 4),(22,.no 5),(46,.no 7),(46,.lo 8),(22,.lo 10),(24,.no 11),(24,.lo 12),(22,.no 13),(46,.no 15),(46,.lo 16),(22,.lo 18),(24,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(46,.lo 24),(22,.lo 26),(24,.no 27),(24,.lo 28),(22,.no 29),(46,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window49 : Result 1 0 3 1 := by
  let r := fun i : Fin 5 => role 1 0 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [70,24,46,0,46,0,22,-24,46,0,22,-24,22,-24,-2,-48,48,2,24,-22,24,-22,0,-46,24,-22,0,-46,0,-46,-24,-70]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179904:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179904:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(70,.yes 0),(24,.lo 1),(46,.yes 2),(46,.yes 4),(22,.lo 6),(24,.no 7),(46,.yes 8),(22,.lo 10),(24,.no 11),(22,.lo 12),(24,.no 13),(2,.hi 14),(48,.no 15),(48,.yes 16),(2,.lo 17),(24,.lo 18),(22,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(24,.lo 24),(22,.no 25),(46,.no 27),(46,.no 29),(24,.hi 30),(70,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window56 : Result 1 1 1 1 := by
  let r := fun i : Fin 5 => role 1 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [52,6,40,-6,28,-18,16,-30,30,-16,18,-28,6,-40,-6,-52,52,6,40,-6,28,-18,16,-30,30,-16,18,-28,6,-40,-6,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1301:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1301:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(6,.lo 1),(40,.yes 2),(6,.hi 3),(28,.yes 4),(18,.no 5),(16,.lo 6),(30,.hi 7),(30,.yes 8),(16,.no 9),(18,.yes 10),(28,.hi 11),(6,.lo 12),(40,.no 13),(6,.hi 14),(52,.hi 15),(52,.lo 16),(6,.lo 17),(40,.lo 18),(6,.no 19),(28,.lo 20),(18,.no 21),(16,.lo 22),(30,.no 23),(30,.lo 24),(16,.no 25),(18,.lo 26),(28,.no 27),(6,.lo 28),(40,.no 29),(6,.no 30),(52,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window63 : Result 2 0 0 2 := by
  let r := fun i : Fin 5 => role 2 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [68,22,22,-24,46,0,0,-46,46,0,0,-46,24,-22,-22,-68,68,22,22,-24,46,0,0,-46,46,0,0,-46,24,-22,-22,-68]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901286536:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901286536:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(68,.yes 0),(22,.lo 1),(22,.lo 2),(24,.no 3),(46,.yes 4),(46,.no 7),(46,.yes 8),(46,.no 11),(24,.lo 12),(22,.no 13),(22,.no 14),(68,.no 15),(68,.lo 16),(22,.lo 17),(22,.lo 18),(24,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(24,.lo 28),(22,.no 29),(22,.no 30),(68,.no 31),(160,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window70 : Result 2 0 3 0 := by
  let r := fun i : Fin 5 => role 2 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [82,36,36,-10,58,12,12,-34,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,34,-12,-12,-58,10,-36,-36,-82]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(82,.yes 0),(36,.lo 1),(36,.lo 2),(10,.no 3),(58,.yes 4),(12,.lo 5),(12,.lo 6),(34,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.yes 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(34,.lo 24),(12,.no 25),(12,.no 26),(58,.no 27),(10,.lo 28),(36,.no 29),(36,.no 30),(82,.no 31),(256,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window77 : Result 3 0 0 0 := by
  let r := fun i : Fin 5 => role 3 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(23,.lo 2),(23,.no 3),(23,.lo 4),(23,.no 5),(23,.no 6),(69,.no 7),(69,.lo 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(69,.lo 24),(23,.lo 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(23,.no 30),(69,.no 31),(69,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window84 : Result 3 1 0 1 := by
  let r := fun i : Fin 5 => role 3 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [86,40,40,-6,40,-6,-6,-52,74,28,28,-18,28,-18,-18,-64,64,18,18,-28,18,-28,-28,-74,52,6,6,-40,6,-40,-40,-86]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (16848641:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (16848641:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (15204584:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (15204584:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(86,.yes 0),(40,.lo 1),(40,.lo 2),(6,.no 3),(40,.lo 4),(6,.no 5),(6,.no 6),(52,.no 7),(74,.yes 8),(28,.yes 9),(28,.yes 10),(18,.hi 11),(28,.yes 12),(18,.hi 13),(18,.hi 14),(64,.hi 15),(64,.yes 16),(18,.lo 17),(18,.lo 18),(28,.no 19),(18,.lo 20),(28,.no 21),(28,.no 22),(74,.no 23),(52,.yes 24),(6,.lo 25),(6,.lo 26),(40,.hi 27),(6,.lo 28),(40,.hi 29),(40,.hi 30),(86,.hi 31),(36,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window1 : Result 0 0 0 1 := by
  let r := fun i : Fin 5 => role 0 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11,11,-11]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(11,.yes 0),(11,.hi 1),(11,.lo 2),(11,.no 3),(11,.lo 4),(11,.no 5),(11,.lo 6),(11,.no 7),(11,.lo 8),(11,.no 9),(11,.lo 10),(11,.no 11),(11,.lo 12),(11,.no 13),(11,.lo 14),(11,.no 15),(11,.lo 16),(11,.no 17),(11,.lo 18),(11,.no 19),(11,.lo 20),(11,.no 21),(11,.lo 22),(11,.no 23),(11,.lo 24),(11,.no 25),(11,.lo 26),(11,.no 27),(11,.lo 28),(11,.no 29),(11,.lo 30),(11,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window8 : Result 0 0 1 2 := by
  let r := fun i : Fin 5 => role 0 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(34,.yes 0),(10,.yes 1),(12,.yes 2),(12,.hi 3),(12,.yes 4),(12,.hi 5),(10,.hi 6),(34,.hi 7),(34,.lo 8),(10,.lo 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(10,.no 14),(34,.no 15),(34,.lo 16),(10,.lo 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(10,.no 22),(34,.no 23),(34,.lo 24),(10,.lo 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(10,.no 30),(34,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window15 : Result 0 0 3 0 := by
  let r := fun i : Fin 5 => role 0 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(36,.yes 0),(12,.yes 1),(12,.yes 2),(12,.hi 3),(12,.yes 4),(12,.hi 5),(12,.hi 6),(36,.hi 7),(36,.lo 8),(12,.lo 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(12,.no 14),(36,.no 15),(36,.lo 16),(12,.lo 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(12,.no 22),(36,.no 23),(36,.lo 24),(12,.lo 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(12,.no 30),(36,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window22 : Result 0 1 0 1 := by
  let r := fun i : Fin 5 => role 0 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17,17,5,-5,-17]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (3:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (3:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3435973824:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3435973824:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(17,.yes 0),(5,.yes 1),(5,.hi 2),(17,.hi 3),(17,.lo 4),(5,.lo 5),(5,.no 6),(17,.no 7),(17,.lo 8),(5,.lo 9),(5,.no 10),(17,.no 11),(17,.lo 12),(5,.lo 13),(5,.no 14),(17,.no 15),(17,.lo 16),(5,.lo 17),(5,.no 18),(17,.no 19),(17,.lo 20),(5,.lo 21),(5,.no 22),(17,.no 23),(17,.lo 24),(5,.lo 25),(5,.no 26),(17,.no 27),(17,.lo 28),(5,.lo 29),(5,.no 30),(17,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window29 : Result 0 1 1 3 := by
  let r := fun i : Fin 5 => role 0 1 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [51,39,27,15,29,17,5,-7,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,7,-5,-17,-29,-15,-27,-39,-51]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197431:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197431:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (8:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (8:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(51,.yes 0),(39,.yes 1),(27,.yes 2),(21,.no 3),(29,.yes 4),(17,.yes 5),(5,.lo 6),(7,.hi 7),(29,.yes 8),(17,.yes 9),(5,.lo 10),(2,.lo 12),(12,.hi 14),(5,.meet 14 13 12),(29,.yes 16),(17,.yes 17),(5,.lo 18),(7,.meet 19 11 3),(29,.meet 19 15 3),(2,.lo 20),(12,.hi 22),(5,.meet 22 21 20),(2,.lo 24),(12,.hi 26),(5,.meet 26 25 24),(29,.meet 27 23 19),(15,.hi 28),(27,.hi 29),(39,.hi 30),(51,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window36 : Result 1 0 0 0 := by
  let r := fun i : Fin 5 => role 1 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23,23,-23]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(23,.yes 0),(23,.no 1),(23,.lo 2),(23,.no 3),(23,.lo 4),(23,.no 5),(23,.lo 6),(23,.no 7),(23,.lo 8),(23,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.lo 14),(23,.no 15),(23,.lo 16),(23,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.lo 22),(23,.no 23),(23,.lo 24),(23,.no 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(23,.lo 30),(23,.no 31),(23,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window43 : Result 1 0 1 2 := by
  let r := fun i : Fin 5 => role 1 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [57,11,33,-13,35,-11,11,-35,35,-11,11,-35,13,-33,-11,-57,57,11,33,-13,35,-11,11,-35,35,-11,11,-35,13,-33,-11,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(57,.yes 0),(11,.lo 1),(33,.yes 2),(13,.no 3),(35,.yes 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.yes 8),(11,.no 9),(11,.lo 10),(35,.no 11),(13,.lo 12),(33,.no 13),(11,.hi 14),(57,.no 15),(57,.lo 16),(11,.lo 17),(33,.lo 18),(13,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(13,.lo 28),(33,.no 29),(11,.no 30),(57,.no 31),(149,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window50 : Result 1 0 4 0 := by
  let r := fun i : Fin 5 => role 1 0 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [71,25,47,1,47,1,23,-23,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,23,-23,-1,-47,-1,-47,-25,-71]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179904:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179904:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(71,.yes 0),(25,.lo 1),(47,.yes 2),(1,.lo 3),(47,.yes 4),(1,.lo 5),(23,.lo 6),(23,.no 7),(47,.yes 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.hi 14),(47,.no 15),(47,.yes 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.hi 22),(47,.no 23),(23,.lo 24),(23,.no 25),(1,.hi 26),(47,.no 27),(1,.hi 28),(47,.no 29),(25,.hi 30),(71,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window57 : Result 1 1 1 2 := by
  let r := fun i : Fin 5 => role 1 1 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [63,17,51,5,39,-7,27,-19,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,19,-27,7,-39,-5,-51,-17,-63]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (328989:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (328989:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(63,.yes 0),(17,.lo 1),(51,.yes 2),(5,.yes 3),(39,.yes 4),(7,.no 5),(27,.lo 6),(60,.hi 7),(41,.yes 8),(5,.no 9),(29,.yes 10),(17,.hi 11),(17,.lo 12),(29,.no 13),(5,.lo 14),(41,.yes 16),(5,.no 17),(29,.yes 18),(17,.hi 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(41,.meet 23 15 7),(19,.lo 24),(27,.no 25),(7,.lo 26),(39,.hi 27),(5,.hi 28),(51,.no 29),(17,.hi 30),(63,.hi 31),(39,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window64 : Result 2 0 0 3 := by
  let r := fun i : Fin 5 => role 2 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [79,33,33,-13,57,11,11,-35,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,35,-11,-11,-57,13,-33,-33,-79]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(79,.yes 0),(33,.lo 1),(33,.lo 2),(13,.no 3),(57,.yes 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.no 14),(57,.no 15),(57,.yes 16),(11,.lo 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(13,.lo 28),(33,.no 29),(33,.no 30),(79,.no 31),(250,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window71 : Result 2 1 0 0 := by
  let r := fun i : Fin 5 => role 2 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577864:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577864:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(6,.lo 1),(6,.lo 2),(40,.no 3),(40,.yes 4),(6,.hi 5),(6,.hi 6),(52,.hi 7),(52,.lo 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(40,.lo 12),(6,.no 13),(6,.no 14),(52,.no 15),(52,.lo 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(40,.lo 20),(6,.no 21),(6,.no 22),(52,.no 23),(52,.lo 24),(6,.lo 25),(6,.lo 26),(40,.no 27),(40,.lo 28),(6,.no 29),(6,.no 30),(52,.no 31),(28,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window78 : Result 3 0 0 1 := by
  let r := fun i : Fin 5 => role 3 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [80,34,34,-12,34,-12,-12,-58,58,12,12,-34,12,-34,-34,-80,80,34,34,-12,34,-12,-12,-58,58,12,12,-34,12,-34,-34,-80]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (257:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (257:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(80,.yes 0),(34,.lo 1),(34,.lo 2),(12,.no 3),(34,.lo 4),(12,.no 5),(12,.no 6),(58,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(34,.no 14),(80,.no 15),(80,.lo 16),(34,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(58,.lo 24),(12,.lo 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(34,.no 30),(80,.no 31),(138,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window85 : Result 3 1 1 0 := by
  let r := fun i : Fin 5 => role 3 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [87,41,41,-5,41,-5,-5,-51,75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75,51,5,5,-41,5,-41,-41,-87]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (71425:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (71425:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (15204584:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (15204584:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(87,.yes 0),(41,.lo 1),(41,.lo 2),(5,.no 3),(41,.lo 4),(5,.no 5),(5,.no 6),(51,.no 7),(75,.yes 8),(29,.yes 9),(29,.yes 10),(17,.hi 11),(29,.yes 12),(17,.hi 13),(17,.hi 14),(63,.hi 15),(63,.yes 16),(17,.lo 17),(17,.lo 18),(29,.no 19),(17,.lo 20),(29,.no 21),(29,.no 22),(75,.no 23),(15,.lo 24),(5,.lo 25),(5,.lo 26),(5,.hi 27),(36,.meet 28 27 24),(41,.meet 30 29 28),(87,.hi 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window2 : Result 0 0 0 2 := by
  let r := fun i : Fin 5 => role 0 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22,22,0,0,-22]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649216:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649216:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(22,.yes 0),(22,.hi 3),(22,.lo 4),(22,.no 7),(22,.lo 8),(22,.no 11),(22,.lo 12),(22,.no 15),(22,.lo 16),(22,.no 19),(22,.lo 20),(22,.no 23),(22,.lo 24),(22,.no 27),(22,.lo 28),(22,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window9 : Result 0 0 1 3 := by
  let r := fun i : Fin 5 => role 0 0 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [45,21,23,-1,23,-1,1,-23,23,-1,1,-23,1,-23,-21,-45,45,21,23,-1,23,-1,1,-23,23,-1,1,-23,1,-23,-21,-45]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936878592:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936878592:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(45,.yes 0),(21,.yes 1),(23,.yes 2),(1,.hi 3),(23,.yes 4),(1,.hi 5),(18,.hi 6),(4,.hi 7),(23,.yes 8),(23,.hi 9),(22,.meet 13 11 9),(19,.meet 14 7 6),(1,.meet 14 11 10),(1,.meet 14 13 12),(45,.hi 15),(45,.lo 16),(21,.lo 17),(23,.lo 18),(1,.no 19),(23,.lo 20),(1,.no 21),(1,.lo 22),(23,.no 23),(23,.lo 24),(1,.no 25),(1,.lo 26),(23,.no 27),(1,.lo 28),(23,.no 29),(21,.no 30),(45,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window16 : Result 0 0 3 1 := by
  let r := fun i : Fin 5 => role 0 0 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [47,23,23,-1,23,-1,-1,-25,25,1,1,-23,1,-23,-23,-47,47,23,23,-1,23,-1,-1,-25,25,1,1,-23,1,-23,-23,-47]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907518464:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907518464:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(47,.yes 0),(23,.yes 1),(23,.yes 2),(1,.hi 3),(23,.yes 4),(1,.hi 5),(22,.hi 6),(4,.hi 7),(25,.yes 8),(21,.hi 9),(22,.meet 13 11 9),(21,.meet 14 7 6),(1,.meet 14 11 10),(1,.meet 14 13 12),(47,.hi 15),(47,.lo 16),(23,.lo 17),(23,.lo 18),(1,.no 19),(23,.lo 20),(1,.no 21),(1,.no 22),(25,.no 23),(25,.lo 24),(1,.lo 25),(1,.lo 26),(23,.no 27),(1,.lo 28),(23,.no 29),(23,.no 30),(47,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window23 : Result 0 1 0 2 := by
  let r := fun i : Fin 5 => role 0 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(28,.yes 0),(16,.yes 1),(6,.yes 2),(6,.hi 3),(6,.yes 4),(6,.hi 5),(16,.hi 6),(28,.hi 7),(28,.lo 8),(16,.lo 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(16,.no 14),(28,.no 15),(28,.lo 16),(16,.lo 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(16,.no 22),(28,.no 23),(28,.lo 24),(16,.lo 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(16,.no 30),(28,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window30 : Result 0 1 2 0 := by
  let r := fun i : Fin 5 => role 0 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(30,.yes 0),(18,.yes 1),(6,.yes 2),(6,.no 3),(6,.yes 4),(6,.no 5),(18,.hi 6),(30,.hi 7),(30,.lo 8),(18,.lo 9),(6,.lo 10),(6,.no 11),(6,.lo 12),(6,.no 13),(18,.no 14),(30,.no 15),(30,.lo 16),(18,.lo 17),(6,.lo 18),(6,.no 19),(6,.lo 20),(6,.no 21),(18,.no 22),(30,.no 23),(30,.lo 24),(18,.lo 25),(6,.lo 26),(6,.no 27),(6,.lo 28),(6,.no 29),(18,.no 30),(30,.no 31),(12,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window37 : Result 1 0 0 1 := by
  let r := fun i : Fin 5 => role 1 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34,34,-12,12,-34]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(34,.yes 0),(12,.no 1),(12,.yes 2),(34,.no 3),(34,.lo 4),(12,.no 5),(12,.lo 6),(34,.no 7),(34,.lo 8),(12,.no 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.lo 14),(34,.no 15),(34,.lo 16),(12,.no 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.lo 22),(34,.no 23),(34,.lo 24),(12,.no 25),(12,.lo 26),(34,.no 27),(34,.lo 28),(12,.no 29),(12,.lo 30),(34,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window44 : Result 1 0 1 3 := by
  let r := fun i : Fin 5 => role 1 0 1 3 i.val
  intro D py pn meet
  let co : List ℤ := [68,22,44,-2,46,0,22,-24,46,0,22,-24,24,-22,0,-46,46,0,22,-24,24,-22,0,-46,24,-22,0,-46,2,-44,-22,-68]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179912:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179912:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(68,.yes 0),(22,.lo 1),(44,.yes 2),(2,.no 3),(46,.yes 4),(22,.lo 6),(24,.no 7),(46,.yes 8),(22,.lo 10),(24,.no 11),(24,.lo 12),(22,.no 13),(46,.no 15),(46,.yes 16),(22,.lo 18),(24,.no 19),(24,.lo 20),(22,.no 21),(46,.no 23),(24,.lo 24),(22,.no 25),(46,.no 27),(2,.lo 28),(44,.no 29),(22,.hi 30),(68,.no 31),(228,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window51 : Result 1 1 0 0 := by
  let r := fun i : Fin 5 => role 1 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29,29,-17,17,-29]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311522:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311522:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(29,.yes 0),(17,.no 1),(17,.yes 2),(29,.hi 3),(29,.lo 4),(17,.no 5),(17,.lo 6),(29,.no 7),(29,.lo 8),(17,.no 9),(17,.lo 10),(29,.no 11),(29,.lo 12),(17,.no 13),(17,.lo 14),(29,.no 15),(29,.lo 16),(17,.no 17),(17,.lo 18),(29,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(29,.lo 28),(17,.no 29),(17,.lo 30),(29,.no 31),(17,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window58 : Result 1 1 2 0 := by
  let r := fun i : Fin 5 => role 1 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [53,7,41,-5,29,-17,17,-29,29,-17,17,-29,5,-41,-7,-53,53,7,41,-5,29,-17,17,-29,29,-17,17,-29,5,-41,-7,-53]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(53,.yes 0),(7,.lo 1),(41,.yes 2),(5,.hi 3),(29,.yes 4),(17,.no 5),(17,.lo 6),(29,.hi 7),(29,.yes 8),(17,.no 9),(17,.lo 10),(29,.hi 11),(5,.lo 12),(41,.no 13),(7,.hi 14),(53,.hi 15),(53,.lo 16),(7,.lo 17),(41,.lo 18),(5,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(5,.lo 28),(41,.no 29),(7,.no 30),(53,.no 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window65 : Result 2 0 1 0 := by
  let r := fun i : Fin 5 => role 2 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(58,.yes 0),(12,.lo 1),(12,.lo 2),(34,.no 3),(34,.yes 4),(12,.no 5),(12,.no 6),(58,.no 7),(58,.lo 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.lo 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(58,.lo 24),(12,.lo 25),(12,.lo 26),(34,.no 27),(34,.lo 28),(12,.no 29),(12,.no 30),(58,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window72 : Result 2 1 0 1 := by
  let r := fun i : Fin 5 => role 2 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [63,17,17,-29,51,5,5,-41,41,-5,-5,-51,29,-17,-17,-63,63,17,17,-29,51,5,5,-41,41,-5,-5,-51,29,-17,-17,-63]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (4465:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (4465:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4001893896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4001893896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(63,.yes 0),(17,.lo 1),(17,.lo 2),(29,.no 3),(51,.yes 4),(5,.yes 5),(5,.yes 6),(41,.hi 7),(41,.yes 8),(5,.no 9),(5,.no 10),(51,.no 11),(29,.yes 12),(17,.hi 13),(17,.hi 14),(63,.hi 15),(63,.lo 16),(17,.lo 17),(17,.lo 18),(29,.no 19),(51,.lo 20),(5,.lo 21),(5,.lo 22),(41,.no 23),(41,.lo 24),(5,.no 25),(5,.no 26),(51,.no 27),(29,.lo 28),(17,.no 29),(17,.no 30),(63,.no 31),(56,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window79 : Result 3 0 0 2 := by
  let r := fun i : Fin 5 => role 3 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [91,45,45,-1,45,-1,-1,-47,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,47,1,1,-45,1,-45,-45,-91]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(91,.yes 0),(45,.lo 1),(45,.lo 2),(1,.no 3),(45,.lo 4),(1,.no 5),(1,.no 6),(47,.no 7),(69,.yes 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.yes 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(47,.lo 24),(1,.lo 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(45,.no 30),(91,.no 31),(229,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window86 : Result 4 0 0 0 := by
  let r := fun i : Fin 5 => role 4 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [92,46,46,0,46,0,0,-46,46,0,0,-46,0,-46,-46,-92,92,46,46,0,46,0,0,-46,46,0,0,-46,0,-46,-46,-92]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900762240:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900762240:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(92,.yes 0),(46,.lo 1),(46,.lo 2),(46,.lo 4),(46,.no 7),(46,.lo 8),(46,.no 11),(46,.no 13),(46,.no 14),(92,.no 15),(92,.lo 16),(46,.lo 17),(46,.lo 18),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(46,.no 29),(46,.no 30),(92,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window3 : Result 0 0 0 3 := by
  let r := fun i : Fin 5 => role 0 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(33,.yes 0),(11,.yes 1),(11,.yes 2),(11,.hi 3),(11,.yes 4),(11,.hi 5),(11,.hi 6),(33,.hi 7),(33,.lo 8),(11,.lo 9),(11,.lo 10),(11,.no 11),(11,.lo 12),(11,.no 13),(11,.no 14),(33,.no 15),(33,.lo 16),(11,.lo 17),(11,.lo 18),(11,.no 19),(11,.lo 20),(11,.no 21),(11,.no 22),(33,.no 23),(33,.lo 24),(11,.lo 25),(11,.lo 26),(11,.no 27),(11,.lo 28),(11,.no 29),(11,.no 30),(33,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window10 : Result 0 0 1 4 := by
  let r := fun i : Fin 5 => role 0 0 1 4 i.val
  intro D py pn meet
  let co : List ℤ := [56,32,34,10,34,10,12,-12,34,10,12,-12,12,-12,-10,-34,34,10,12,-12,12,-12,-10,-34,12,-12,-10,-34,-10,-34,-32,-56]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(56,.yes 0),(32,.yes 1),(34,.yes 2),(34,.yes 4),(34,.yes 8),(2,.meet 14 7 6),(4,.meet 14 11 10),(8,.hi 15),(34,.yes 16),(6,.meet 22 15 6),(4,.meet 22 21 20),(10,.hi 23),(10,.meet 23 13 5),(4,.meet 23 14 6),(2,.meet 25 23 17),(10,.meet 26 25 24),(4,.hi 27),(10,.meet 27 7 3),(10,.meet 27 13 9),(8,.meet 27 21 17),(8,.meet 28 23 20),(2,.meet 28 27 24),(14,.hi 29),(20,.meet 29 15 13),(8,.meet 30 11 10),(12,.meet 30 13 12),(12,.meet 30 19 18),(56,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window17 : Result 0 0 3 2 := by
  let r := fun i : Fin 5 => role 0 0 3 2 i.val
  intro D py pn meet
  let co : List ℤ := [58,34,34,10,34,10,10,-14,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,14,-10,-10,-34,-10,-34,-34,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(58,.yes 0),(34,.yes 1),(34,.yes 2),(34,.yes 4),(4,.hi 5),(36,.yes 8),(6,.meet 14 11 10),(10,.hi 15),(36,.yes 16),(2,.hi 17),(2,.meet 19 7 3),(8,.meet 19 15 3),(12,.meet 22 21 20),(12,.meet 23 15 7),(6,.meet 25 15 9),(6,.meet 26 14 10),(4,.meet 26 25 24),(24,.meet 27 23 19),(10,.meet 28 27 24),(14,.meet 29 7 5),(6,.meet 29 11 9),(14,.meet 29 19 17),(10,.meet 30 7 6),(12,.meet 30 13 12),(12,.meet 30 19 18),(58,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window24 : Result 0 1 0 3 := by
  let r := fun i : Fin 5 => role 0 1 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [39,27,17,5,17,5,-5,-17,17,5,-5,-17,-5,-17,-27,-39,39,27,17,5,17,5,-5,-17,17,5,-5,-17,-5,-17,-27,-39]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (831:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (831:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441344:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441344:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(39,.yes 0),(27,.yes 1),(17,.yes 2),(5,.yes 3),(17,.yes 4),(5,.yes 5),(5,.hi 6),(17,.hi 7),(17,.yes 8),(5,.yes 9),(5,.hi 10),(17,.hi 11),(5,.hi 12),(17,.hi 13),(27,.hi 14),(39,.hi 15),(39,.lo 16),(27,.lo 17),(17,.lo 18),(5,.lo 19),(17,.lo 20),(5,.lo 21),(5,.no 22),(17,.no 23),(17,.lo 24),(5,.lo 25),(5,.no 26),(17,.no 27),(5,.no 28),(17,.no 29),(27,.no 30),(39,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window31 : Result 0 1 2 1 := by
  let r := fun i : Fin 5 => role 0 1 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [41,29,17,5,17,5,-7,-19,19,7,-5,-17,-5,-17,-29,-41,41,29,17,5,17,5,-7,-19,19,7,-5,-17,-5,-17,-29,-41]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (791:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (791:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441352:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441352:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(41,.yes 0),(29,.yes 1),(17,.yes 2),(12,.no 3),(17,.yes 4),(5,.lo 5),(7,.hi 6),(2,.hi 7),(19,.yes 8),(7,.yes 9),(5,.hi 10),(17,.meet 11 7 3),(5,.hi 12),(17,.hi 13),(29,.hi 14),(41,.hi 15),(41,.lo 16),(29,.lo 17),(17,.lo 18),(5,.lo 19),(17,.lo 20),(5,.lo 21),(7,.no 22),(19,.no 23),(19,.lo 24),(7,.lo 25),(5,.no 26),(17,.no 27),(5,.no 28),(17,.no 29),(29,.no 30),(41,.no 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window38 : Result 1 0 0 2 := by
  let r := fun i : Fin 5 => role 1 0 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(45,.yes 0),(1,.no 1),(23,.yes 2),(23,.no 3),(23,.yes 4),(23,.no 5),(1,.lo 6),(45,.no 7),(45,.lo 8),(1,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.lo 14),(45,.no 15),(45,.lo 16),(1,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.lo 22),(45,.no 23),(45,.lo 24),(1,.no 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(1,.lo 30),(45,.no 31),(91,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window45 : Result 1 0 2 0 := by
  let r := fun i : Fin 5 => role 1 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578024:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578024:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(47,.yes 0),(1,.lo 1),(23,.yes 2),(23,.no 3),(23,.yes 4),(23,.no 5),(1,.hi 6),(47,.no 7),(47,.lo 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.no 14),(47,.no 15),(47,.lo 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.no 22),(47,.no 23),(47,.lo 24),(1,.lo 25),(23,.lo 26),(23,.no 27),(23,.lo 28),(23,.no 29),(1,.no 30),(47,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window52 : Result 1 1 0 1 := by
  let r := fun i : Fin 5 => role 1 1 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (85:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (85:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311394:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311394:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(40,.yes 0),(6,.no 1),(28,.yes 2),(18,.hi 3),(18,.yes 4),(28,.no 5),(6,.yes 6),(40,.hi 7),(40,.lo 8),(6,.no 9),(28,.lo 10),(18,.no 11),(18,.lo 12),(28,.no 13),(6,.lo 14),(40,.no 15),(40,.lo 16),(6,.no 17),(28,.lo 18),(18,.no 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(40,.no 23),(40,.lo 24),(6,.no 25),(28,.lo 26),(18,.no 27),(18,.lo 28),(28,.no 29),(6,.lo 30),(40,.no 31),(34,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window59 : Result 1 1 2 1 := by
  let r := fun i : Fin 5 => role 1 1 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [64,18,52,6,40,-6,28,-18,40,-6,28,-18,16,-30,4,-42,42,-4,30,-16,18,-28,6,-40,18,-28,6,-40,-6,-52,-18,-64]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (327965:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (327965:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(64,.yes 0),(18,.lo 1),(52,.yes 2),(6,.yes 3),(40,.yes 4),(6,.no 5),(28,.lo 6),(18,.hi 7),(40,.yes 8),(6,.no 9),(28,.lo 10),(58,.hi 11),(16,.lo 12),(30,.no 13),(4,.lo 14),(2,.hi 15),(42,.yes 16),(4,.no 17),(30,.yes 18),(16,.hi 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(40,.hi 23),(18,.lo 24),(28,.no 25),(6,.lo 26),(40,.meet 27 15 11),(6,.hi 28),(52,.no 29),(18,.hi 30),(64,.hi 31),(12,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window66 : Result 2 0 1 1 := by
  let r := fun i : Fin 5 => role 2 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,23,-23,45,-1,-1,-47,47,1,1,-45,23,-23,-23,-69,69,23,23,-23,45,-1,-1,-47,47,1,1,-45,23,-23,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(23,.lo 2),(23,.no 3),(45,.yes 4),(1,.no 5),(1,.no 6),(47,.no 7),(47,.yes 8),(1,.lo 9),(1,.lo 10),(45,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(45,.lo 20),(1,.no 21),(1,.no 22),(47,.no 23),(47,.lo 24),(1,.lo 25),(1,.lo 26),(45,.no 27),(23,.lo 28),(23,.no 29),(23,.no 30),(69,.no 31),(161,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window73 : Result 2 1 0 2 := by
  let r := fun i : Fin 5 => role 2 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [74,28,28,-18,62,16,16,-30,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,30,-16,-16,-62,18,-28,-28,-74]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1118577:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1118577:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(74,.yes 0),(28,.lo 1),(28,.lo 2),(18,.no 3),(62,.yes 4),(16,.yes 5),(16,.yes 6),(30,.hi 7),(52,.yes 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(40,.yes 12),(6,.hi 13),(6,.hi 14),(52,.hi 15),(52,.yes 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(40,.yes 20),(6,.hi 21),(6,.hi 22),(52,.hi 23),(30,.lo 24),(16,.no 25),(16,.no 26),(62,.no 27),(18,.lo 28),(28,.hi 29),(28,.hi 30),(74,.hi 31),(64,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window80 : Result 3 0 1 0 := by
  let r := fun i : Fin 5 => role 3 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [81,35,35,-11,35,-11,-11,-57,57,11,11,-35,11,-35,-35,-81,81,35,35,-11,35,-11,-11,-57,57,11,11,-35,11,-35,-35,-81]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (257:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (257:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(81,.yes 0),(35,.lo 1),(35,.lo 2),(11,.no 3),(35,.lo 4),(11,.no 5),(11,.no 6),(57,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(35,.no 14),(81,.no 15),(81,.lo 16),(35,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(57,.lo 24),(11,.lo 25),(11,.lo 26),(35,.no 27),(11,.lo 28),(35,.no 29),(35,.no 30),(81,.no 31),(138,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window87 : Result 4 0 0 1 := by
  let r := fun i : Fin 5 => role 4 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [103,57,57,11,57,11,11,-35,57,11,11,-35,11,-35,-35,-81,81,35,35,-11,35,-11,-11,-57,35,-11,-11,-57,-11,-57,-57,-103]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65537:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65537:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(103,.yes 0),(57,.lo 1),(57,.lo 2),(11,.lo 3),(57,.lo 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.lo 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(35,.no 14),(81,.no 15),(81,.yes 16),(35,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(11,.no 28),(57,.no 29),(57,.no 30),(103,.no 31),(184,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window4 : Result 0 0 0 4 := by
  let r := fun i : Fin 5 => role 0 0 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [44,22,22,0,22,0,0,-22,22,0,0,-22,0,-22,-22,-44,44,22,22,0,22,0,0,-22,22,0,0,-22,0,-22,-22,-44]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900702720:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900702720:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(44,.yes 0),(22,.yes 1),(22,.yes 2),(22,.yes 4),(22,.hi 7),(22,.yes 8),(22,.hi 11),(22,.hi 13),(22,.hi 14),(44,.hi 15),(44,.lo 16),(22,.lo 17),(22,.lo 18),(22,.lo 20),(22,.no 23),(22,.lo 24),(22,.no 27),(22,.no 29),(22,.no 30),(44,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window11 : Result 0 0 2 0 := by
  let r := fun i : Fin 5 => role 0 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24,24,0,0,-24]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649216:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649216:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(24,.yes 0),(24,.hi 3),(24,.lo 4),(24,.no 7),(24,.lo 8),(24,.no 11),(24,.lo 12),(24,.no 15),(24,.lo 16),(24,.no 19),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(24,.lo 28),(24,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window18 : Result 0 0 4 0 := by
  let r := fun i : Fin 5 => role 0 0 4 0 i.val
  intro D py pn meet
  let co : List ℤ := [48,24,24,0,24,0,0,-24,24,0,0,-24,0,-24,-24,-48,48,24,24,0,24,0,0,-24,24,0,0,-24,0,-24,-24,-48]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3900702720:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3900702720:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(48,.yes 0),(24,.yes 1),(24,.yes 2),(24,.yes 4),(24,.hi 7),(24,.yes 8),(24,.hi 11),(24,.hi 13),(24,.hi 14),(48,.hi 15),(48,.lo 16),(24,.lo 17),(24,.lo 18),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(24,.no 29),(24,.no 30),(48,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window25 : Result 0 1 0 4 := by
  let r := fun i : Fin 5 => role 0 1 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [50,38,28,16,28,16,6,-6,28,16,6,-6,6,-6,-16,-28,28,16,6,-6,6,-6,-16,-28,6,-6,-16,-28,-16,-28,-38,-50]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197439:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197439:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(50,.yes 0),(38,.yes 1),(28,.yes 2),(16,.yes 3),(28,.yes 4),(16,.yes 5),(28,.hi 7),(28,.yes 8),(16,.yes 9),(4,.hi 14),(6,.meet 14 7 6),(6,.meet 14 13 12),(28,.yes 16),(16,.yes 17),(4,.hi 18),(6,.hi 19),(6,.meet 22 21 20),(28,.meet 23 15 7),(4,.hi 26),(6,.meet 26 11 10),(6,.meet 26 25 24),(18,.hi 27),(10,.meet 27 22 18),(16,.hi 28),(28,.hi 29),(38,.hi 30),(50,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window32 : Result 0 1 2 2 := by
  let r := fun i : Fin 5 => role 0 1 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [52,40,28,16,28,16,4,-8,30,18,6,-6,6,-6,-18,-30,30,18,6,-6,6,-6,-18,-30,8,-4,-16,-28,-16,-28,-40,-52]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (197399:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (197399:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (8:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (8:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(52,.yes 0),(40,.yes 1),(28,.yes 2),(22,.no 3),(28,.yes 4),(10,.lo 5),(2,.hi 6),(2,.hi 7),(30,.yes 8),(18,.yes 9),(2,.lo 11),(6,.meet 14 13 12),(30,.yes 16),(18,.yes 17),(2,.meet 19 15 3),(6,.lo 20),(6,.meet 21 15 5),(6,.hi 22),(6,.meet 22 14 6),(4,.meet 22 19 18),(8,.meet 23 11 3),(22,.meet 23 15 7),(4,.lo 25),(6,.meet 26 14 10),(2,.meet 26 22 18),(8,.meet 26 25 24),(28,.meet 27 7 3),(16,.hi 28),(28,.hi 29),(40,.hi 30),(52,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window39 : Result 1 0 0 3 := by
  let r := fun i : Fin 5 => role 1 0 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [56,10,34,-12,34,-12,12,-34,34,-12,12,-34,12,-34,-10,-56,56,10,34,-12,34,-12,12,-34,34,-12,12,-34,12,-34,-10,-56]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(56,.yes 0),(10,.lo 1),(34,.yes 2),(12,.no 3),(34,.yes 4),(12,.no 5),(12,.lo 6),(34,.no 7),(34,.yes 8),(12,.no 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(10,.hi 14),(56,.no 15),(56,.lo 16),(10,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.lo 22),(34,.no 23),(34,.lo 24),(12,.no 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(10,.no 30),(56,.no 31),(148,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window46 : Result 1 0 2 1 := by
  let r := fun i : Fin 5 => role 1 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [58,12,34,-12,34,-12,10,-36,36,-10,12,-34,12,-34,-12,-58,58,12,34,-12,34,-12,10,-36,36,-10,12,-34,12,-34,-12,-58]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(58,.yes 0),(12,.lo 1),(34,.yes 2),(12,.no 3),(34,.yes 4),(12,.no 5),(10,.lo 6),(36,.no 7),(36,.yes 8),(10,.no 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(12,.hi 14),(58,.no 15),(58,.lo 16),(12,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(10,.lo 22),(36,.no 23),(36,.lo 24),(10,.no 25),(12,.lo 26),(34,.no 27),(12,.lo 28),(34,.no 29),(12,.no 30),(58,.no 31),(150,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window53 : Result 1 1 0 2 := by
  let r := fun i : Fin 5 => role 1 1 0 2 i.val
  intro D py pn meet
  let co : List ℤ := [51,5,39,-7,29,-17,17,-29,29,-17,17,-29,7,-39,-5,-51,51,5,39,-7,29,-17,17,-29,29,-17,17,-29,7,-39,-5,-51]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1365:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1365:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936887328:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936887328:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(51,.yes 0),(5,.lo 1),(39,.yes 2),(7,.hi 3),(29,.yes 4),(17,.no 5),(17,.yes 6),(29,.hi 7),(29,.yes 8),(17,.no 9),(17,.yes 10),(29,.hi 11),(7,.lo 12),(39,.no 13),(5,.hi 14),(51,.hi 15),(51,.lo 16),(5,.lo 17),(39,.lo 18),(7,.no 19),(29,.lo 20),(17,.no 21),(17,.lo 22),(29,.no 23),(29,.lo 24),(17,.no 25),(17,.lo 26),(29,.no 27),(7,.lo 28),(39,.no 29),(5,.no 30),(51,.no 31),(61,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window60 : Result 1 1 3 0 := by
  let r := fun i : Fin 5 => role 1 1 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [65,19,53,7,41,-5,29,-17,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,17,-29,5,-41,-7,-53,-19,-65]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65821:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65821:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(65,.yes 0),(19,.lo 1),(53,.yes 2),(7,.yes 3),(41,.yes 4),(5,.no 5),(10,.lo 6),(2,.lo 7),(41,.yes 8),(5,.no 9),(29,.lo 10),(17,.hi 11),(10,.lo 12),(29,.no 13),(5,.lo 14),(34,.hi 15),(41,.yes 16),(5,.no 17),(29,.lo 18),(58,.hi 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(17,.lo 24),(29,.no 25),(5,.lo 26),(41,.meet 27 23 19),(7,.meet 28 15 12),(53,.no 29),(19,.meet 30 7 6),(65,.hi 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window67 : Result 2 0 1 2 := by
  let r := fun i : Fin 5 => role 2 0 1 2 i.val
  intro D py pn meet
  let co : List ℤ := [80,34,34,-12,56,10,10,-36,58,12,12,-34,34,-12,-12,-58,58,12,12,-34,34,-12,-12,-58,36,-10,-10,-56,12,-34,-34,-80]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(80,.yes 0),(34,.lo 1),(34,.lo 2),(12,.no 3),(56,.yes 4),(10,.lo 5),(10,.lo 6),(36,.no 7),(58,.yes 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(34,.lo 12),(12,.no 13),(12,.no 14),(58,.no 15),(58,.yes 16),(12,.lo 17),(12,.lo 18),(34,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(36,.lo 24),(10,.no 25),(10,.no 26),(56,.no 27),(12,.lo 28),(34,.no 29),(34,.no 30),(80,.no 31),(252,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window74 : Result 2 1 1 0 := by
  let r := fun i : Fin 5 => role 2 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [64,18,18,-28,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64,64,18,18,-28,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (369:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (369:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4001893896:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4001893896:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(64,.yes 0),(18,.lo 1),(18,.lo 2),(28,.no 3),(52,.yes 4),(6,.yes 5),(6,.yes 6),(40,.hi 7),(40,.yes 8),(6,.no 9),(6,.no 10),(52,.no 11),(28,.lo 12),(18,.hi 13),(18,.hi 14),(64,.hi 15),(64,.lo 16),(18,.lo 17),(18,.lo 18),(28,.no 19),(52,.lo 20),(6,.lo 21),(6,.lo 22),(40,.no 23),(40,.lo 24),(6,.no 25),(6,.no 26),(52,.no 27),(28,.lo 28),(18,.no 29),(18,.no 30),(64,.no 31),(28,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window81 : Result 3 0 1 1 := by
  let r := fun i : Fin 5 => role 3 0 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [92,46,46,0,46,0,0,-46,68,22,22,-24,22,-24,-24,-70,70,24,24,-22,24,-22,-22,-68,46,0,0,-46,0,-46,-46,-92]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577984:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577984:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(92,.yes 0),(46,.lo 1),(46,.lo 2),(46,.lo 4),(46,.no 7),(68,.yes 8),(22,.lo 9),(22,.lo 10),(24,.no 11),(22,.lo 12),(24,.no 13),(24,.no 14),(70,.no 15),(70,.yes 16),(24,.lo 17),(24,.lo 18),(22,.no 19),(24,.lo 20),(22,.no 21),(22,.no 22),(68,.no 23),(46,.lo 24),(46,.no 27),(46,.no 29),(46,.no 30),(92,.no 31),(230,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window88 : Result 4 0 1 0 := by
  let r := fun i : Fin 5 => role 4 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [104,58,58,12,58,12,12,-34,58,12,12,-34,12,-34,-34,-80,80,34,34,-12,34,-12,-12,-58,34,-12,-12,-58,-12,-58,-58,-104]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65537:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65537:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(104,.yes 0),(58,.lo 1),(58,.lo 2),(12,.lo 3),(58,.lo 4),(12,.lo 5),(12,.lo 6),(34,.no 7),(58,.lo 8),(12,.lo 9),(12,.lo 10),(34,.no 11),(12,.lo 12),(34,.no 13),(34,.no 14),(80,.no 15),(80,.yes 16),(34,.lo 17),(34,.lo 18),(12,.no 19),(34,.lo 20),(12,.no 21),(12,.no 22),(58,.no 23),(34,.lo 24),(12,.no 25),(12,.no 26),(58,.no 27),(12,.no 28),(58,.no 29),(58,.no 30),(104,.no 31),(184,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window5 : Result 0 0 0 5 := by
  let r := fun i : Fin 5 => role 0 0 0 5 i.val
  intro D py pn meet
  let co : List ℤ := [55,33,33,11,33,11,11,-11,33,11,11,-11,11,-11,-11,-33,33,11,11,-11,11,-11,-11,-33,11,-11,-11,-33,-11,-33,-33,-55]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(55,.yes 0),(33,.yes 1),(33,.yes 2),(33,.yes 4),(33,.yes 8),(11,.hi 13),(33,.yes 16),(11,.meet 19 7 3),(22,.meet 23 15 7),(11,.meet 26 25 24),(11,.meet 27 15 11),(11,.meet 27 21 17),(11,.meet 27 22 18),(11,.meet 28 23 20),(11,.meet 29 7 5),(11,.meet 29 11 9),(11,.meet 29 14 12),(11,.hi 30),(11,.meet 30 7 6),(11,.meet 30 11 10),(55,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window12 : Result 0 0 2 1 := by
  let r := fun i : Fin 5 => role 0 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35,35,11,11,-13,13,-11,-11,-35]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(35,.yes 0),(11,.yes 1),(11,.yes 2),(13,.hi 3),(13,.yes 4),(11,.hi 5),(11,.hi 6),(35,.hi 7),(35,.lo 8),(11,.lo 9),(11,.lo 10),(13,.no 11),(13,.lo 12),(11,.no 13),(11,.no 14),(35,.no 15),(35,.lo 16),(11,.lo 17),(11,.lo 18),(13,.no 19),(13,.lo 20),(11,.no 21),(11,.no 22),(35,.no 23),(35,.lo 24),(11,.lo 25),(11,.lo 26),(13,.no 27),(13,.lo 28),(11,.no 29),(11,.no 30),(35,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window19 : Result 0 0 4 1 := by
  let r := fun i : Fin 5 => role 0 0 4 1 i.val
  intro D py pn meet
  let co : List ℤ := [59,35,35,11,35,11,11,-13,35,11,11,-13,11,-13,-13,-37,37,13,13,-11,13,-11,-11,-35,13,-11,-11,-35,-11,-35,-35,-59]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(59,.yes 0),(35,.yes 1),(35,.yes 2),(35,.yes 4),(35,.yes 8),(2,.hi 14),(8,.meet 14 13 12),(13,.hi 15),(37,.yes 16),(11,.meet 19 15 3),(9,.meet 22 21 20),(9,.meet 23 15 7),(2,.meet 25 15 9),(9,.meet 26 25 24),(5,.meet 27 13 9),(2,.meet 27 15 11),(26,.meet 27 23 19),(3,.meet 28 14 12),(2,.meet 28 21 20),(2,.meet 28 22 20),(2,.meet 28 26 24),(2,.meet 28 27 24),(7,.hi 29),(11,.meet 29 7 5),(4,.meet 29 11 9),(13,.meet 29 19 17),(11,.meet 30 7 6),(11,.meet 30 11 10),(13,.meet 30 19 18),(59,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window26 : Result 0 1 1 0 := by
  let r := fun i : Fin 5 => role 0 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18,18,6,-6,-18]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (3:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (3:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3435973832:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3435973832:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(18,.yes 0),(6,.yes 1),(6,.hi 2),(18,.no 3),(18,.lo 4),(6,.lo 5),(6,.no 6),(18,.no 7),(18,.lo 8),(6,.lo 9),(6,.no 10),(18,.no 11),(18,.lo 12),(6,.lo 13),(6,.no 14),(18,.no 15),(18,.lo 16),(6,.lo 17),(6,.no 18),(18,.no 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(18,.lo 28),(6,.lo 29),(6,.no 30),(18,.no 31),(18,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window33 : Result 0 1 3 0 := by
  let r := fun i : Fin 5 => role 0 1 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [42,30,18,6,18,6,-6,-18,18,6,-6,-18,-6,-18,-30,-42,42,30,18,6,18,6,-6,-18,18,6,-6,-18,-6,-18,-30,-42]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4240441856:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4240441856:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(42,.yes 0),(30,.yes 1),(18,.yes 2),(6,.lo 3),(18,.yes 4),(6,.lo 5),(6,.hi 6),(18,.hi 7),(18,.yes 8),(12,.no 9),(6,.hi 10),(6,.hi 12),(18,.meet 13 11 9),(30,.hi 14),(42,.hi 15),(42,.lo 16),(30,.lo 17),(18,.lo 18),(6,.lo 19),(18,.lo 20),(6,.lo 21),(6,.no 22),(18,.no 23),(18,.lo 24),(6,.lo 25),(6,.no 26),(18,.no 27),(6,.no 28),(18,.no 29),(30,.no 30),(42,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window40 : Result 1 0 0 4 := by
  let r := fun i : Fin 5 => role 1 0 0 4 i.val
  intro D py pn meet
  let co : List ℤ := [67,21,45,-1,45,-1,23,-23,45,-1,23,-23,23,-23,1,-45,45,-1,23,-23,23,-23,1,-45,23,-23,1,-45,1,-45,-21,-67]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(67,.yes 0),(21,.lo 1),(45,.yes 2),(1,.no 3),(45,.yes 4),(1,.no 5),(23,.lo 6),(23,.no 7),(45,.yes 8),(1,.no 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.lo 14),(45,.no 15),(45,.yes 16),(1,.no 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.lo 22),(45,.no 23),(23,.lo 24),(23,.no 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(21,.hi 30),(67,.no 31),(226,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window47 : Result 1 0 2 2 := by
  let r := fun i : Fin 5 => role 1 0 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [69,23,45,-1,45,-1,21,-25,47,1,23,-23,23,-23,-1,-47,47,1,23,-23,23,-23,-1,-47,25,-21,1,-45,1,-45,-23,-69]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65813:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65813:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863179944:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863179944:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(69,.yes 0),(23,.lo 1),(45,.yes 2),(1,.no 3),(45,.yes 4),(1,.no 5),(21,.lo 6),(25,.no 7),(47,.yes 8),(1,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(1,.hi 14),(47,.no 15),(47,.yes 16),(1,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(1,.hi 22),(47,.no 23),(25,.lo 24),(21,.no 25),(1,.lo 26),(45,.no 27),(1,.lo 28),(45,.no 29),(23,.hi 30),(69,.no 31),(228,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window54 : Result 1 1 0 3 := by
  let r := fun i : Fin 5 => role 1 1 0 3 i.val
  intro D py pn meet
  let co : List ℤ := [62,16,50,4,40,-6,28,-18,40,-6,28,-18,18,-28,6,-40,40,-6,28,-18,18,-28,6,-40,18,-28,6,-40,-4,-50,-16,-62]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (329053:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (329053:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (572662304:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (572662304:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(62,.yes 0),(16,.lo 1),(50,.yes 2),(4,.yes 3),(40,.yes 4),(6,.no 5),(28,.yes 6),(18,.hi 7),(40,.yes 8),(6,.no 9),(28,.yes 10),(18,.hi 11),(18,.lo 12),(28,.no 13),(6,.lo 14),(40,.hi 15),(40,.yes 16),(6,.no 17),(28,.yes 18),(58,.hi 19),(18,.lo 20),(28,.no 21),(6,.lo 22),(18,.lo 24),(28,.no 25),(6,.lo 26),(40,.meet 27 23 19),(4,.hi 28),(50,.no 29),(16,.hi 30),(62,.hi 31),(64,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window61 : Result 2 0 0 0 := by
  let r := fun i : Fin 5 => role 2 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46,46,0,0,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2290649224:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2290649224:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(46,.no 3),(46,.lo 4),(46,.no 7),(46,.lo 8),(46,.no 11),(46,.lo 12),(46,.no 15),(46,.lo 16),(46,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(46,.lo 28),(46,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window68 : Result 2 0 2 0 := by
  let r := fun i : Fin 5 => role 2 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [70,24,24,-22,46,0,0,-46,46,0,0,-46,22,-24,-24,-70,70,24,24,-22,46,0,0,-46,46,0,0,-46,22,-24,-24,-70]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (273:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (273:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901286536:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901286536:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(70,.yes 0),(24,.lo 1),(24,.lo 2),(22,.no 3),(46,.yes 4),(46,.no 7),(46,.yes 8),(46,.no 11),(22,.lo 12),(24,.no 13),(24,.no 14),(70,.no 15),(70,.lo 16),(24,.lo 17),(24,.lo 18),(22,.no 19),(46,.lo 20),(46,.no 23),(46,.lo 24),(46,.no 27),(22,.lo 28),(24,.no 29),(24,.no 30),(70,.no 31),(162,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window75 : Result 2 1 1 1 := by
  let r := fun i : Fin 5 => role 2 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [75,29,29,-17,63,17,17,-29,51,5,5,-41,39,-7,-7,-53,53,7,7,-39,41,-5,-5,-51,29,-17,-17,-63,17,-29,-29,-75]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1114481:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1114481:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(75,.yes 0),(29,.lo 1),(29,.lo 2),(17,.no 3),(63,.yes 4),(17,.yes 5),(17,.yes 6),(29,.hi 7),(51,.yes 8),(5,.lo 9),(5,.lo 10),(41,.no 11),(39,.lo 12),(7,.hi 13),(7,.hi 14),(53,.hi 15),(53,.yes 16),(7,.lo 17),(7,.lo 18),(39,.no 19),(41,.yes 20),(5,.hi 21),(5,.hi 22),(51,.hi 23),(29,.lo 24),(17,.no 25),(17,.no 26),(63,.no 27),(17,.lo 28),(29,.hi 29),(29,.hi 30),(75,.hi 31),(27,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window82 : Result 3 0 2 0 := by
  let r := fun i : Fin 5 => role 3 0 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [93,47,47,1,47,1,1,-45,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,45,-1,-1,-47,-1,-47,-47,-93]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65793:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65793:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(93,.yes 0),(47,.lo 1),(47,.lo 2),(1,.lo 3),(47,.lo 4),(1,.lo 5),(1,.lo 6),(45,.no 7),(69,.yes 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.yes 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(45,.lo 24),(1,.no 25),(1,.no 26),(47,.no 27),(1,.no 28),(47,.no 29),(47,.no 30),(93,.no 31),(231,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window89 : Result 4 1 0 0 := by
  let r := fun i : Fin 5 => role 4 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [98,52,52,6,52,6,6,-40,52,6,6,-40,6,-40,-40,-86,86,40,40,-6,40,-6,-6,-52,40,-6,-6,-52,-6,-52,-52,-98]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (18284545:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (18284545:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (59520:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (59520:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(98,.yes 0),(52,.lo 1),(52,.lo 2),(6,.lo 3),(52,.lo 4),(6,.lo 5),(6,.lo 6),(40,.no 7),(52,.lo 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(6,.lo 12),(40,.no 13),(40,.no 14),(86,.no 15),(86,.yes 16),(40,.yes 17),(40,.yes 18),(6,.hi 19),(40,.yes 20),(6,.hi 21),(6,.hi 22),(52,.hi 23),(40,.yes 24),(6,.hi 25),(6,.hi 26),(52,.hi 27),(6,.hi 28),(52,.hi 29),(52,.hi 30),(98,.hi 31),(2,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.FivePartner
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window6 : Result 0 0 1 0 := by
  let r := fun i : Fin 5 => role 0 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12,12,-12]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311528:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311528:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(12,.yes 0),(12,.hi 1),(12,.lo 2),(12,.no 3),(12,.lo 4),(12,.no 5),(12,.lo 6),(12,.no 7),(12,.lo 8),(12,.no 9),(12,.lo 10),(12,.no 11),(12,.lo 12),(12,.no 13),(12,.lo 14),(12,.no 15),(12,.lo 16),(12,.no 17),(12,.lo 18),(12,.no 19),(12,.lo 20),(12,.no 21),(12,.lo 22),(12,.no 23),(12,.lo 24),(12,.no 25),(12,.lo 26),(12,.no 27),(12,.lo 28),(12,.no 29),(12,.lo 30),(12,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window13 : Result 0 0 2 2 := by
  let r := fun i : Fin 5 => role 0 0 2 2 i.val
  intro D py pn meet
  let co : List ℤ := [46,22,22,-2,24,0,0,-24,24,0,0,-24,2,-22,-22,-46,46,22,22,-2,24,0,0,-24,24,0,0,-24,2,-22,-22,-46]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (279:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (279:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3901227008:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3901227008:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(46,.yes 0),(22,.yes 1),(22,.yes 2),(26,.hi 3),(24,.yes 4),(24,.yes 8),(24,.meet 11 7 3),(20,.hi 13),(20,.hi 14),(2,.meet 14 13 12),(46,.hi 15),(46,.lo 16),(22,.lo 17),(22,.lo 18),(2,.no 19),(24,.lo 20),(24,.no 23),(24,.lo 24),(24,.no 27),(2,.lo 28),(22,.no 29),(22,.no 30),(46,.no 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window20 : Result 0 0 5 0 := by
  let r := fun i : Fin 5 => role 0 0 5 0 i.val
  intro D py pn meet
  let co : List ℤ := [60,36,36,12,36,12,12,-12,36,12,12,-12,12,-12,-12,-36,36,12,12,-12,12,-12,-12,-36,12,-12,-12,-36,-12,-36,-36,-60]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65815:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65815:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (0:ℕ).testBit j.val=true → mask j.val∉D := by
    intro j hj
    simp at hj
  let ts : Terms := [(60,.yes 0),(36,.yes 1),(36,.yes 2),(36,.yes 4),(36,.yes 8),(12,.hi 13),(36,.yes 16),(12,.meet 19 7 3),(24,.meet 23 15 7),(12,.meet 26 25 24),(12,.meet 27 15 11),(12,.meet 27 21 17),(12,.meet 27 22 18),(12,.meet 28 23 20),(12,.meet 29 7 5),(12,.meet 29 11 9),(12,.meet 29 14 12),(12,.hi 30),(12,.meet 30 7 6),(12,.meet 30 11 10),(60,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window27 : Result 0 1 1 1 := by
  let r := fun i : Fin 5 => role 0 1 1 1 i.val
  intro D py pn meet
  let co : List ℤ := [29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29,29,17,5,-7,7,-5,-17,-29]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (23:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (23:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907577864:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907577864:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(29,.yes 0),(17,.yes 1),(5,.yes 2),(7,.no 3),(7,.yes 4),(5,.hi 5),(17,.hi 6),(29,.hi 7),(29,.lo 8),(17,.lo 9),(5,.lo 10),(7,.no 11),(7,.lo 12),(5,.no 13),(17,.no 14),(29,.no 15),(29,.lo 16),(17,.lo 17),(5,.lo 18),(7,.no 19),(7,.lo 20),(5,.no 21),(17,.no 22),(29,.no 23),(29,.lo 24),(17,.lo 25),(5,.lo 26),(7,.no 27),(7,.lo 28),(5,.no 29),(17,.no 30),(29,.no 31),(7,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window34 : Result 0 1 3 1 := by
  let r := fun i : Fin 5 => role 0 1 3 1 i.val
  intro D py pn meet
  let co : List ℤ := [53,41,29,17,29,17,5,-7,29,17,5,-7,5,-7,-19,-31,31,19,7,-5,7,-5,-17,-29,7,-5,-17,-29,-17,-29,-41,-53]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (196887:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (196887:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (32:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (32:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(53,.yes 0),(41,.yes 1),(29,.yes 2),(6,.lo 3),(29,.yes 4),(12,.no 5),(1,.lo 6),(29,.yes 8),(5,.lo 9),(2,.hi 10),(3,.hi 12),(31,.yes 16),(19,.yes 17),(5,.meet 19 11 3),(3,.meet 22 14 6),(5,.meet 22 21 20),(2,.meet 23 11 3),(1,.meet 23 14 6),(26,.meet 23 15 7),(5,.meet 25 15 9),(3,.meet 26 14 10),(7,.meet 26 22 18),(14,.hi 27),(4,.meet 27 7 3),(7,.meet 27 13 9),(4,.meet 27 14 10),(8,.meet 28 14 12),(2,.meet 28 22 20),(7,.meet 28 26 24),(29,.meet 29 7 5),(41,.hi 30),(53,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window41 : Result 1 0 1 0 := by
  let r := fun i : Fin 5 => role 1 0 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35,35,-11,11,-35]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311530:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311530:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(35,.yes 0),(11,.no 1),(11,.yes 2),(35,.no 3),(35,.lo 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.lo 8),(11,.no 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.lo 14),(35,.no 15),(35,.lo 16),(11,.no 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(35,.lo 28),(11,.no 29),(11,.lo 30),(35,.no 31),(46,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window48 : Result 1 0 3 0 := by
  let r := fun i : Fin 5 => role 1 0 3 0 i.val
  intro D py pn meet
  let co : List ℤ := [59,13,35,-11,35,-11,11,-35,35,-11,11,-35,11,-35,-13,-59,59,13,35,-11,35,-11,11,-35,35,-11,11,-35,11,-35,-13,-59]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (277:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (277:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3936922280:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3936922280:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(59,.yes 0),(13,.lo 1),(35,.yes 2),(11,.no 3),(35,.yes 4),(11,.no 5),(11,.lo 6),(35,.no 7),(35,.yes 8),(11,.no 9),(11,.lo 10),(35,.no 11),(11,.lo 12),(35,.no 13),(13,.hi 14),(59,.no 15),(59,.lo 16),(13,.lo 17),(35,.lo 18),(11,.no 19),(35,.lo 20),(11,.no 21),(11,.lo 22),(35,.no 23),(35,.lo 24),(11,.no 25),(11,.lo 26),(35,.no 27),(11,.lo 28),(35,.no 29),(13,.no 30),(59,.no 31),(151,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window55 : Result 1 1 1 0 := by
  let r := fun i : Fin 5 => role 1 1 1 0 i.val
  intro D py pn meet
  let co : List ℤ := [41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41,41,-5,29,-17,17,-29,5,-41]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (21:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (21:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (2863311394:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (2863311394:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(41,.yes 0),(5,.no 1),(29,.yes 2),(17,.hi 3),(17,.yes 4),(29,.no 5),(5,.lo 6),(41,.hi 7),(41,.lo 8),(5,.no 9),(29,.lo 10),(17,.no 11),(17,.lo 12),(29,.no 13),(5,.lo 14),(41,.no 15),(41,.lo 16),(5,.no 17),(29,.lo 18),(17,.no 19),(17,.lo 20),(29,.no 21),(5,.lo 22),(41,.no 23),(41,.lo 24),(5,.no 25),(29,.lo 26),(17,.no 27),(17,.lo 28),(29,.no 29),(5,.lo 30),(41,.no 31),(29,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window62 : Result 2 0 0 1 := by
  let r := fun i : Fin 5 => role 2 0 0 1 i.val
  intro D py pn meet
  let co : List ℤ := [57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57,57,11,11,-35,35,-11,-11,-57]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (17:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (17:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907578088:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907578088:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(57,.yes 0),(11,.lo 1),(11,.lo 2),(35,.no 3),(35,.yes 4),(11,.no 5),(11,.no 6),(57,.no 7),(57,.lo 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(35,.lo 12),(11,.no 13),(11,.no 14),(57,.no 15),(57,.lo 16),(11,.lo 17),(11,.lo 18),(35,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(57,.lo 24),(11,.lo 25),(11,.lo 26),(35,.no 27),(35,.lo 28),(11,.no 29),(11,.no 30),(57,.no 31),(92,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window69 : Result 2 0 2 1 := by
  let r := fun i : Fin 5 => role 2 0 2 1 i.val
  intro D py pn meet
  let co : List ℤ := [81,35,35,-11,57,11,11,-35,57,11,11,-35,33,-13,-13,-59,59,13,13,-33,35,-11,-11,-57,35,-11,-11,-57,11,-35,-35,-81]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65809:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65809:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4008241288:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4008241288:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(81,.yes 0),(35,.lo 1),(35,.lo 2),(11,.no 3),(57,.yes 4),(11,.lo 5),(11,.lo 6),(35,.no 7),(57,.yes 8),(11,.lo 9),(11,.lo 10),(35,.no 11),(33,.lo 12),(13,.no 13),(13,.no 14),(59,.no 15),(59,.yes 16),(13,.lo 17),(13,.lo 18),(33,.no 19),(35,.lo 20),(11,.no 21),(11,.no 22),(57,.no 23),(35,.lo 24),(11,.no 25),(11,.no 26),(57,.no 27),(11,.lo 28),(35,.no 29),(35,.no 30),(81,.no 31),(254,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window76 : Result 2 1 2 0 := by
  let r := fun i : Fin 5 => role 2 1 2 0 i.val
  intro D py pn meet
  let co : List ℤ := [76,30,30,-16,64,18,18,-28,52,6,6,-40,40,-6,-6,-52,52,6,6,-40,40,-6,-6,-52,28,-18,-18,-64,16,-30,-30,-76]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (65905:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (65905:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (235407368:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (235407368:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(76,.yes 0),(30,.lo 1),(30,.lo 2),(16,.no 3),(64,.yes 4),(18,.yes 5),(18,.yes 6),(28,.hi 7),(52,.yes 8),(6,.lo 9),(6,.lo 10),(40,.no 11),(34,.lo 12),(6,.meet 14 13 12),(52,.hi 15),(52,.yes 16),(6,.lo 17),(6,.lo 18),(40,.no 19),(34,.lo 20),(6,.meet 22 21 20),(52,.hi 23),(28,.lo 24),(18,.no 25),(18,.no 26),(64,.no 27),(16,.lo 28),(30,.hi 29),(30,.hi 30),(76,.hi 31)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window83 : Result 3 1 0 0 := by
  let r := fun i : Fin 5 => role 3 1 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75,75,29,29,-17,29,-17,-17,-63,63,17,17,-29,17,-29,-29,-75]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (5889:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (5889:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (3907518696:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (3907518696:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(75,.yes 0),(29,.lo 1),(29,.lo 2),(17,.no 3),(29,.lo 4),(17,.no 5),(17,.no 6),(63,.no 7),(63,.yes 8),(17,.yes 9),(17,.yes 10),(29,.hi 11),(17,.yes 12),(29,.hi 13),(29,.hi 14),(75,.hi 15),(75,.lo 16),(29,.lo 17),(29,.lo 18),(17,.no 19),(29,.lo 20),(17,.no 21),(17,.no 22),(63,.no 23),(63,.lo 24),(17,.lo 25),(17,.lo 26),(29,.no 27),(17,.lo 28),(29,.no 29),(29,.no 30),(75,.no 31),(27,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem window90 : Result 5 0 0 0 := by
  let r := fun i : Fin 5 => role 5 0 0 0 i.val
  intro D py pn meet
  let co : List ℤ := [115,69,69,23,69,23,23,-23,69,23,23,-23,23,-23,-23,-69,69,23,23,-23,23,-23,-23,-69,23,-23,-23,-69,-23,-69,-69,-115]
  let score := fun j:I => co[j.val]!
  have same : ∀j:I, coeff r j.val=score j := by decide +kernel
  change 0≤∑j:I,coeff r j.val*v D j.val
  simp_rw [same]
  have hY : ∀ j:I, (1:ℕ).testBit j.val=true → mask j.val∈D := by
    have h : ∀ j:I, (1:ℕ).testBit j.val=true → forceYes r j.val=true := by decide +kernel
    intro j hj
    exact py j (h j hj)
  have hN : ∀ j:I, (4276676736:ℕ).testBit j.val=true → mask j.val∉D := by
    have h : ∀ j:I, (4276676736:ℕ).testBit j.val=true → forceNo r j.val=true := by decide +kernel
    intro j hj
    exact pn j (h j hj)
  let ts : Terms := [(115,.yes 0),(69,.lo 1),(69,.lo 2),(23,.lo 3),(69,.lo 4),(23,.lo 5),(23,.lo 6),(23,.no 7),(69,.lo 8),(23,.lo 9),(23,.lo 10),(23,.no 11),(23,.lo 12),(23,.no 13),(23,.no 14),(69,.no 15),(69,.lo 16),(23,.lo 17),(23,.lo 18),(23,.no 19),(23,.lo 20),(23,.no 21),(23,.no 22),(69,.no 23),(23,.lo 24),(23,.no 25),(23,.no 26),(69,.no 27),(23,.no 28),(69,.no 29),(69,.no 30),(115,.no 31),(115,.const)]
  apply from_certificate _ _ D hY hN meet score 1 ts <;> decide +kernel

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
theorem all_windows (s c l h : ℕ) (center : c≤1) (size : s+c+l+h≤5) : Result s c l h := by
  have hs : s≤5 := by omega
  interval_cases s
  · interval_cases c
    · have hl : l≤5 := by omega
      interval_cases l
      · have hh : h≤5 := by omega
        interval_cases h
        · exact window0
        · exact window1
        · exact window2
        · exact window3
        · exact window4
        · exact window5
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window6
        · exact window7
        · exact window8
        · exact window9
        · exact window10
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window11
        · exact window12
        · exact window13
        · exact window14
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window15
        · exact window16
        · exact window17
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window18
        · exact window19
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window20
    · have hl : l≤4 := by omega
      interval_cases l
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window21
        · exact window22
        · exact window23
        · exact window24
        · exact window25
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window26
        · exact window27
        · exact window28
        · exact window29
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window30
        · exact window31
        · exact window32
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window33
        · exact window34
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window35
  · interval_cases c
    · have hl : l≤4 := by omega
      interval_cases l
      · have hh : h≤4 := by omega
        interval_cases h
        · exact window36
        · exact window37
        · exact window38
        · exact window39
        · exact window40
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window41
        · exact window42
        · exact window43
        · exact window44
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window45
        · exact window46
        · exact window47
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window48
        · exact window49
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window50
    · have hl : l≤3 := by omega
      interval_cases l
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window51
        · exact window52
        · exact window53
        · exact window54
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window55
        · exact window56
        · exact window57
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window58
        · exact window59
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window60
  · interval_cases c
    · have hl : l≤3 := by omega
      interval_cases l
      · have hh : h≤3 := by omega
        interval_cases h
        · exact window61
        · exact window62
        · exact window63
        · exact window64
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window65
        · exact window66
        · exact window67
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window68
        · exact window69
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window70
    · have hl : l≤2 := by omega
      interval_cases l
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window71
        · exact window72
        · exact window73
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window74
        · exact window75
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window76
  · interval_cases c
    · have hl : l≤2 := by omega
      interval_cases l
      · have hh : h≤2 := by omega
        interval_cases h
        · exact window77
        · exact window78
        · exact window79
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window80
        · exact window81
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window82
    · have hl : l≤1 := by omega
      interval_cases l
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window83
        · exact window84
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window85
  · interval_cases c
    · have hl : l≤1 := by omega
      interval_cases l
      · have hh : h≤1 := by omega
        interval_cases h
        · exact window86
        · exact window87
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window88
    · have hl : l≤0 := by omega
      interval_cases l
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window89
  · interval_cases c
    · have hl : l≤0 := by omega
      interval_cases l
      · have hh : h≤0 := by omega
        interval_cases h
        · exact window90
    · omega
end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanSupport
variable {α : Type*} [LinearOrder α]

/-- With one possible forced singleton, a system decomposes into indivisible
atoms and individual sources attached to that singleton, unless one of its
maximal cores already gives a pointwise witness. -/
theorem one_center_structure (U : Finset α) (D : Finset (Finset α))
    (sub : ∀X∈D,X⊆U) (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (b : α) (_bU : b∈U) (bs : {b}∈D)
    (only : ∀i∈U,∀j∈U,i≠j → {j}∈D → (∀X∈D,i∈X → j∈X) → j=b) :
    (∃i∈U,∀W:Finset α,W.card=5 → 0≤score (trace D W) i) ∨
    ∃r : α→α, r b=b ∧ (∀i∈U,r i∈U ∧ r (r i)=r i) ∧
      (∀X∈D,∀i∈U,i∈X ↔ r i∈X) ∧
      ∀i∈U,r i=i → (U.filter (fun j => r j=i)∈D) ∨
        (i≠b ∧ U.filter (fun j => r j=i)={i} ∧ {i,b}∈D ∧ ∀X∈D,i∈X → b∈X) := by
  classical
  let K := principal D
  have self (i) : i∈K i := (properties D meet i).1
  have least (X) (hx:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 X hx ix).2
  by_cases full : ∀i∈U,∃X∈D,i∈X
  swap
  · push Not at full;obtain ⟨i,iu,abs⟩:=full
    refine Or.inl ⟨i,iu,fun W _ => ?_⟩
    have col : column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h => abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,col]
  have kd (i) (iu:i∈U) : K i∈D := by
    obtain ⟨X,hX,ix⟩:=full i iu;exact ((properties D meet i).2 X hX ix).1
  let At (i:α) := ∀Y∈D,Y.Nonempty → Y⊆K i → Y=K i
  let Max (i:α) := ∀X∈D,∀z∈X,K i⊆K z → K z=K i
  let Shape (i:α) := 4≤(K i).card ∨ 3≤(K i).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K i
  by_cases ready : ∃i∈U,Max i ∧ Shape i
  · obtain ⟨i,iu,mx,sh⟩:=ready
    exact Or.inl ⟨i,iu,maximal_core_score D meet bot i mx sh⟩
  have source (i) (iu:i∈U) (no:¬At i) : i≠b ∧ K i={i,b} := by
    change ¬(∀Y∈D,Y.Nonempty → Y⊆K i → Y=K i) at no
    push Not at no
    obtain ⟨Y,yD,yn,yi,neq⟩:=no
    let A:=U.filter (fun j=>K i⊆K j)
    have ai:i∈A:=mem_filter.mpr ⟨iu,Subset.rfl⟩
    obtain ⟨z,za,big⟩:=A.exists_max_image (fun j=>(K j).card) ⟨i,ai⟩
    obtain ⟨zu,iz⟩:=mem_filter.mp za
    have mz : Max z := fun X xd j jx zj => (eq_of_subset_of_card_le zj (big j (mem_filter.mpr ⟨sub _ xd jx,iz.trans zj⟩))).symm
    have yz : Y⊂K z := ssubset_of_subset_of_ne (yi.trans iz) (fun eq => neq (Subset.antisymm yi (eq.symm ▸ iz)))
    have zsmall : (K z).card≤2 := by
      by_contra! hi;exact ready ⟨z,zu,mz,Or.inr ⟨hi,Y,yD,yn,yz⟩⟩
    have yc:Y.card=1:=by have:=card_lt_card yz;have:=card_pos.mpr yn;omega
    obtain ⟨j,rfl⟩:=card_eq_one.mp yc
    have ji : j∈K i:=yi (mem_singleton_self _)
    have ij : i≠j := by intro e;subst j;exact neq (Subset.antisymm yi (least _ yD _ (mem_singleton_self _)))
    have jb:=only i iu j (sub _ (kd _ iu) ji) ij yD (fun X xd ix=>least _ xd _ ix ji)
    subst j
    refine ⟨ij,?_⟩
    symm
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨self i,singleton_subset_iff.mpr ji⟩)
    simp only [card_insert_of_notMem (show i∉({b}:Finset α) by simpa using ij),card_singleton]
    exact (card_le_card iz).trans zsmall
  have cmp (i j) (e:K i=K j) : At i ↔ At j := by simp only [At,e]
  let r (i:α) := if At i then (K i).min' ⟨i,self i⟩ else i
  have ri (i) : r i∈K i := by by_cases h:At i <;> simp only [r,h,if_true,if_false];exact min'_mem _ _;exact self _
  have krep (i) (iu:i∈U) : K (r i)=K i := by
    by_cases at':At i
    · exact at' _ (kd _ (sub _ (kd _ iu) (ri i))) ⟨_,self _⟩ (least _ (kd _ iu) _ (ri i))
    · simp [r,at']
  have same (i j) (at':At i) (e:K i=K j) : r i=r j := by
    have aj:At j:=(cmp _ _ e).mp at'
    simp only [r,at',aj,if_true];congr 1
  have idemp (i) (iu:i∈U) : r (r i)=r i := by
    by_cases at':At i
    · exact same _ _ ((cmp _ _ (krep i iu)).mpr at') (krep i iu)
    · simp [r,at']
  have beq : K b={b} := Subset.antisymm (least _ bs _ (mem_singleton_self b)) (singleton_subset_iff.mpr (self b))
  have rb : r b=b := mem_singleton.mp (beq ▸ ri b)
  refine Or.inr ⟨r,rb,fun i iu=>⟨sub _ (kd _ iu) (ri i),idemp _ iu⟩,?_,?_⟩
  · intro X xd i iu
    exact ⟨fun h=>least _ xd _ h (ri i),fun h=>least _ xd _ h ((krep i iu).symm ▸ self i)⟩
  · intro i iu rif
    by_cases at':At i
    · left
      have eq : U.filter (fun j=>r j=i)=K i := by
        ext j;constructor
        · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h
          exact ((krep j ju).symm.trans (congrArg K e)) ▸ self j
        · intro h
          have ju:=sub _ (kd _ iu) h
          have e:=at' _ (kd _ ju) ⟨j,self j⟩ (least _ (kd _ iu) _ h)
          exact mem_filter.mpr ⟨ju,(same _ _ at' e.symm).symm.trans rif⟩
      exact eq ▸ kd _ iu
    · right
      obtain ⟨ib,ki⟩:=source i iu at'
      refine ⟨ib,?_,ki ▸ kd i iu,fun X xd ix=>least _ xd _ ix (ki ▸ (show b∈({i,b}:Finset α) by simp))⟩
      ext j;constructor
      · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h
        have kk:K j=K i:=(krep j ju).symm.trans (congrArg K e)
        have ja:¬At j:=fun h=>at' ((cmp _ _ kk).mp h)
        change j∈({i}:Finset α)
        exact mem_singleton.mpr ((show r j=j from if_neg ja).symm.trans e)
      · intro h;obtain e:=mem_singleton.mp h;subst j;exact mem_filter.mpr ⟨iu,rif⟩
end OMA.OneSinkProof.CommonSink

namespace OMA.OneSinkProof.Star
open Finset

def code : Role → ℕ
  | .source=>0 | .center=>1 | .low=>2 | .high=>3 | .unused=>4

/-- Stable sorting by role yields an explicit equivalence of the five labels. -/
theorem sort_roles (v : Fin 5 → Role) (one : (univ.filter (fun i=>v i=.center)).card≤1) :
    ∃s c l h:ℕ,c≤1 ∧ s+c+l+h≤5 ∧ ∃e:Fin 5 ≃ Fin 5,∀i, role s c l h (e i).val=v i := by
  classical
  let val (i:Fin 5) := code (v i)
  let below (i:Fin 5) := univ.filter (fun j=> val j < val i ∨ val j=val i ∧ j < i)
  have alt (i:Fin 5) : i∉below i := by simp [below]
  have sz (i:Fin 5) : (below i).card < 5 := by
    have lt : below i ⊂ univ := ssubset_of_subset_of_ne (subset_univ _) (fun eq=>alt i (eq ▸ mem_univ _))
    simpa using card_lt_card lt
  have before (i j:Fin 5) (cmp : val i < val j ∨ val i=val j ∧ i < j) : (below i).card < (below j).card := by
    apply card_lt_card
    apply ssubset_of_subset_of_ne
    · intro k hk
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      obtain hk:= (mem_filter.mp hk).2
      rcases cmp with cmp|⟨cmp,lt⟩
      · rcases hk with hk|⟨hk,_⟩ <;> exact Or.inl (by omega)
      · rcases hk with hk|⟨hk,ki⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨hk.trans cmp,ki.trans lt⟩
    · intro eq
      exact alt i (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,cmp⟩ : i∈below j))
  let f (i:Fin 5) : Fin 5 := ⟨(below i).card,sz i⟩
  have inj : Function.Injective f := by
    intro i j eq
    have ee := congrArg Fin.val eq
    change (below i).card=(below j).card at ee
    by_contra ne
    rcases lt_trichotomy (val i) (val j) with h|h|h
    · exact (before i j (Or.inl h)).ne ee
    · rcases lt_or_gt_of_ne ne with ij|ji
      · exact (before i j (Or.inr ⟨h,ij⟩)).ne ee
      · exact (before j i (Or.inr ⟨h.symm,ji⟩)).ne ee.symm
    · exact (before j i (Or.inl h)).ne ee.symm
  let e:=Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  let A (k:ℕ) := univ.filter (fun i=>val i < k)
  let M (k:ℕ) := univ.filter (fun i=>val i=k)
  have step (k:ℕ) : (A (k+1)).card=(A k).card+(M k).card := by
    have union : A (k+1)=A k∪M k := by ext i;simp [A,M];omega
    have dis : Disjoint (A k) (M k) := disjoint_left.mpr (fun i hi h=>by
      have a:val i < k:=(mem_filter.mp hi).2;have b:val i=k:=(mem_filter.mp h).2;omega)
    rw [union,card_union_of_disjoint dis]
  have z : (A 0).card=0 := by simp [A]
  have c1:=step 0; have c2:=step 1;have c3:=step 2;have c4:=step 3;have c5:=step 4
  change (A 1).card=(A 0).card+(M 0).card at c1
  change (A 2).card=(A 1).card+(M 1).card at c2
  change (A 3).card=(A 2).card+(M 2).card at c3
  change (A 4).card=(A 3).card+(M 3).card at c4
  change (A 5).card=(A 4).card+(M 4).card at c5
  have center : M 1=univ.filter (fun i=>v i=.center) := by
    ext i
    simp only [M,val,mem_filter,mem_univ,true_and]
    cases v i <;> decide
  have tot : (A 5).card=5 := by
    have eq : A 5=univ := by
      ext i;simp only [A,val,mem_filter,mem_univ,true_and,iff_true]
      cases v i <;> decide
    simp [eq]
  refine ⟨(M 0).card,(M 1).card,(M 2).card,(M 3).card,center ▸ one,by omega,e,?_⟩
  intro i
  have lo : (A (val i)).card≤(below i).card := card_le_card
    (fun j hj => mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hj).2⟩)
  have hi : (below i).card < (A (val i+1)).card := by
    apply card_lt_card
    apply ssubset_of_subset_of_ne
    · intro j hj
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hj).2 with v|⟨v,_⟩ <;> omega
    · intro eq
      exact alt i (eq.symm ▸ (mem_filter.mpr ⟨mem_univ _,Nat.lt_succ_self _⟩:i∈A (val i+1)))
  change role _ _ _ _ (below i).card=v i
  cases hh:v i <;> simp only [val,hh,code,Nat.reduceAdd] at lo hi <;> unfold role <;> split_ifs <;> first | rfl | omega
end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.FivePartner OMA.OneSinkProof.ThreeReplay OMA.OneSinkProof.PhanSupport
variable {α : Type*} [DecidableEq α]

local instance : LawfulBEq Role where
  rfl := by intro a;cases a <;> rfl
  eq_of_beq := by intro a b;cases a <;> cases b <;> decide

/-- Semantic assumptions on a classified family of rows. -/
structure Valid (G : Finset (Finset α)) (U : Finset α) (r : α→Role) : Prop where
  empty : ∅∈G
  singleton : ∀i∈U,r i=.center ∨ r i=.low ∨ r i=.high → {i}∈G
  pairYes : ∀i∈U,∀j∈U,r i=.center → (r j=.source ∨ r j=.high) → {i,j}∈G
  pairNo : ∀i∈U,∀j∈U,r i=.center → r j=.low → {i,j}∉G
  used : ∀X∈G,∀i∈X,r i≠.unused
  forced : ∀X∈G,∀i∈X,r i=.source → ∃j∈X,r j=.center
  meet : ∀X∈G,∀Y∈G,X∩Y∈G

private theorem singletonMask : ∀i:Fin 5,mask (2^i.val)={i} := by decide +kernel
private theorem pairMask : ∀i j:Fin 5,i≠j→mask (2^i.val+2^j.val)={i,j} := by decide +kernel

theorem sorted_score (s c l h:ℕ) (c1:c≤1) (size:s+c+l+h≤5)
    (G : Finset (Finset (Fin 5))) (r : Fin 5→Role) (labels : ∀i,r i=role s c l h i.val)
    (ok : Valid G univ r) : 0≤∑i:Fin 5,wt (r i)*score G i := by
  classical
  have yes (j:I) (okY:forceYes r j.val=true) : mask j.val∈G := by
    simp only [forceYes,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_finRange,Bool.and_eq_true,
      true_and] at okY
    rcases okY with (z|⟨i,typ,z⟩)|⟨i,ci,jj,t,z⟩
    · simpa only [z,show mask 0=∅ by decide] using ok.empty
    · rw [z,singletonMask];exact ok.singleton i (mem_univ _) (by tauto)
    · have ne : i≠jj := by rintro rfl;rcases t with t|t <;> rw [ci] at t <;> contradiction
      rw [z,pairMask i jj ne];exact ok.pairYes i (mem_univ _) jj (mem_univ _) ci t
  have no (j:I) (bad:forceNo r j.val=true) : mask j.val∉G := by
    intro hit
    simp only [forceNo,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,List.mem_finRange,Bool.and_eq_true,
      Bool.not_eq_true',true_and] at bad
    rcases bad with ⟨i,ibit,pad|⟨src,miss⟩⟩|⟨i,ci,jj,low,z⟩
    · exact ok.used _ hit i (by simpa only [mask,mem_filter,mem_univ,true_and] using ibit) pad
    · obtain ⟨k,kx,ck⟩:=ok.forced _ hit i (by simpa only [mask,mem_filter,mem_univ,true_and] using ibit) src
      have hb : j.val.testBit k.val=true := (mem_filter.mp kx).2
      have t : (List.finRange 5).any (fun q => r q==.center && j.val.testBit q.val)=true :=
        List.any_eq_true.mpr ⟨k,List.mem_finRange k,by simp [ck,hb]⟩
      simp [t] at miss
    · have ne : i≠jj := by rintro rfl;rw [ci] at low;contradiction
      rw [z,pairMask i jj ne] at hit
      exact ok.pairNo i (mem_univ _) jj (mem_univ _) ci low hit
  have rf : r=(fun i:Fin 5=>role s c l h i.val) := funext labels
  have res : 0≤∑j:I,coeff r j.val*v G j.val := by
    subst r
    exact all_windows s c l h c1 size G yes no ok.meet
  let f (X : Finset (Fin 5)) := ∑i:Fin 5,wt (r i)*(if i∈X then (-1:ℤ) else 1)
  have bij : ∀s∈range 32,∀t∈range 32,mask s=mask t → s=t := by decide +kernel
  have total : (range 32).image mask=(univ:Finset (Finset (Fin 5))) := by decide +kernel
  have row : (∑X∈G,f X)=∑j:I,coeff r j.val*v G j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j=>coeff r j*v G j)]
    calc _ = ∑ X:Finset (Fin 5),if X∈G then f X else 0 := by rw [←sum_filter];simp
         _ = ∑ j∈range 32,if mask j∈G then f (mask j) else 0 := by rw [←total,sum_image (fun i hi j hj e=>bij i hi j hj e)]
         _ = _ := sum_congr rfl (fun j _=>by by_cases e:mask j∈G <;> simp only [v,e,if_true,if_false,mul_one,mul_zero]; simp [f,coeff,mask])
  rw [←row] at res
  simp_rw [score_as_sum,mul_sum]
  rw [sum_comm]
  exact res
end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.Star
open Finset OMA.OneSinkProof.PhanSupport
variable {α : Type*} [DecidableEq α]

theorem semantic_window (W : Finset α) (G : Finset (Finset α)) (r : α→Role)
    (size : W.card=5) (sub : ∀X∈G,X⊆W)
    (center : ∀i∈W,∀j∈W,r i=.center → r j=.center → i=j)
    (ok : Valid G W r) : 0≤∑i∈W,wt (r i)*score G i := by
  classical
  let equiv : Fin 5 ≃ W := Fintype.equivOfCardEq (by simp [size])
  let v (i:Fin 5) := r (equiv i).val
  have one : (univ.filter (fun i=>v i=.center)).card≤1 := by
    apply card_le_one.mpr
    intro i hi j hj;apply equiv.injective;apply Subtype.ext
    exact center _ (equiv i).property _ (equiv j).property (mem_filter.mp hi).2 (mem_filter.mp hj).2
  obtain ⟨s,c,l,h,c1,bound,e,sort⟩:=sort_roles v one
  let f : Fin 5 ↪ α := (e.symm.trans equiv).toEmbedding.trans (Function.Embedding.subtype _)
  let R (i:Fin 5) := r (f i)
  have labels (i) : R i=role s c l h i.val := by
    simpa [R,f,v] using (sort (e.symm i)).symm
  have fw (i) : f i∈W := (equiv (e.symm i)).property
  have vals : (univ:Finset (Fin 5)).map f=W := by
    ext i;constructor
    · intro h;obtain ⟨j,_,rfl⟩:=mem_map.mp h;exact fw _
    · intro hi;refine mem_map.mpr ⟨e (equiv.symm ⟨i,hi⟩),mem_univ _,?_⟩;simp [f]
  let L := (univ : Finset (Fin 5)).powerset.filter (fun X => X.map f∈G)
  have lm (X:Finset (Fin 5)) : X∈L ↔ X.map f∈G := by simp [L]
  have same : L.map (mapEmbedding f).toEmbedding=G := by
    ext X;constructor
    · intro h;obtain ⟨Y,hy,rfl⟩:=mem_map.mp h;exact (lm _).mp hy
    · intro hx
      let Y := univ.filter (fun i=>f i∈X)
      have eq : Y.map f=X := by
        ext a;constructor
        · intro hh;obtain ⟨i,hi,rfl⟩:=mem_map.mp hh;exact (mem_filter.mp hi).2
        · intro hh
          obtain ⟨i,_,rfl⟩:=mem_map.mp (vals ▸ sub X hx hh)
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
      exact mem_map.mpr ⟨Y,(lm _).mpr (eq ▸ hx),eq⟩
  have pulled : Valid L univ R := by
    constructor
    · apply (lm _).mpr;simpa using ok.empty
    · intro i _ typ;apply (lm _).mpr
      simpa using ok.singleton _ (fw i) typ
    · intro i _ j _ ci typ;apply (lm _).mpr
      simpa using ok.pairYes _ (fw i) _ (fw j) ci typ
    · intro i _ j _ ci typ ht;apply ok.pairNo _ (fw i) _ (fw j) ci typ
      simpa using (lm _).mp ht
    · intro X hx i ix;exact ok.used _ ((lm _).mp hx) _ (mem_map.mpr ⟨i,ix,rfl⟩)
    · intro X hx i ix src
      obtain ⟨z,hz,cz⟩:=ok.forced _ ((lm _).mp hx) _ (mem_map.mpr ⟨i,ix,rfl⟩) src
      obtain ⟨j,jx,rfl⟩:=mem_map.mp hz
      exact ⟨j,jx,cz⟩
    · intro X hx Y hy;apply (lm _).mpr
      rw [map_inter];exact ok.meet _ ((lm _).mp hx) _ ((lm _).mp hy)
  have good := sorted_score s c l h c1 bound L R labels pulled
  rw [←same,←vals,sum_map]
  simpa only [score_map] using good

end OMA.OneSinkProof.Star

namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanSupport OMA.OneSinkProof.Star
variable {α : Type*} [LinearOrder α]

private def kind (U : Finset α) (D : Finset (Finset α)) (r : α→α) (b i : α) : Role :=
  if i=b then .center else if U.filter (fun j=>r j=i)∈D then
    if insert b (U.filter (fun j=>r j=i))∈D then .high else .low
  else .source

set_option maxHeartbeats 1200000 in
private theorem projected_star (U : Finset α) (D : Finset (Finset α)) (r : α→α) (b:α)
    (bu:b∈U) (bs:{b}∈D) (rb:r b=b)
    (rep : ∀i∈U,r i∈U ∧ r (r i)=r i)
    (saturated : ∀X∈D,∀i∈U,i∈X ↔ r i∈X)
    (structure' : ∀i∈U,r i=i → (U.filter (fun j=>r j=i)∈D) ∨
        (i≠b ∧ U.filter (fun j=>r j=i)={i} ∧ {i,b}∈D ∧ ∀X∈D,i∈X→b∈X))
    (bot:∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (W : Finset α) (wu : W⊆U) (wc : W.card=5) :
    0≤∑i∈W,(if r i=i then wt (kind U D r b i) else 0)*score (trace D W) i := by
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
  have zero : ∅∈G := mem_filter.mpr ⟨bot,empty_subset _⟩
  have zero' : ∅∈L := mem_image.mpr ⟨∅,zero,image_empty _⟩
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
  let A (i:α) := U.filter (fun j => r j=i)
  let pull (E:Finset α) := U.filter (fun j => r j∈E)
  have Ab : A b={b} := by
    ext j;constructor
    · intro h;obtain ⟨ju,e⟩:=mem_filter.mp h
      exact (saturated _ bs _ ju).mpr (e ▸ mem_singleton_self b)
    · intro h;obtain rfl:=mem_singleton.mp h;exact mem_filter.mpr ⟨bu,rb⟩
  have visible (i) (it:i∈T) : A i⊆W := by
    obtain ⟨ij,⟨X,hx,ix⟩⟩:=mem_filter.mp it
    intro z hz
    obtain ⟨zu,e⟩:=mem_filter.mp hz
    exact (mem_filter.mp hx).2 ((saturated _ (mem_filter.mp hx).1 _ zu).mpr (e ▸ ix))
  have test (E : Finset α) (et:E⊆T) : E∈L ↔ pull E∈D := by
    constructor
    · intro hl;obtain ⟨X,hx,rfl⟩:=mem_image.mp hl
      have e:pull (X.image r)=X := by ext i;exact ⟨fun h=>(member _ hx _ (mem_filter.mp h).1).mp (mem_filter.mp h).2,
          fun h=>mem_filter.mpr ⟨gu _ hx h,mem_image_of_mem _ h⟩⟩
      rw [e];exact (mem_filter.mp hx).1
    · intro ed
      have subset : pull E⊆W := by
        intro i hi;obtain ⟨iu,ir⟩:=mem_filter.mp hi
        exact visible _ (et ir) (mem_filter.mpr ⟨iu,rfl⟩)
      refine mem_image.mpr ⟨pull E,mem_filter.mpr ⟨ed,subset⟩,?_⟩
      ext i;constructor
      · intro h;obtain ⟨j,hj,rfl⟩:=mem_image.mp h;exact (mem_filter.mp hj).2
      · intro h
        obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp (et h)).1
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨wu iw,by simpa only [ri] using h⟩,ri⟩
  have ps (i) : pull {i}=A i := by ext;simp [pull,A]
  have pp (i) : pull {b,i}=insert b (A i) := by
    have e : pull {b,i}=A b ∪ A i := by ext;simp [pull,A,and_or_left]
    rw [e,Ab,singleton_union]
  let k := kind U D r b
  let v (i:α) := if i∈T then k i else Role.unused
  have role_bounds (i) : k i≠Role.unused := by unfold k kind;split_ifs <;> decide
  have active {i} (ne:v i≠Role.unused) : i∈T := by by_contra ni;exact ne (if_neg ni)
  have active_eq {i} (it:i∈T) : v i=k i := if_pos it
  have identify {i} (c:v i=.center) : i=b := by
    have it:=active (c ▸ (by decide : Role.center≠Role.unused))
    rw [active_eq it] at c
    by_contra nb
    simp only [k,kind,nb,if_false] at c
    split_ifs at c
  have info {i} (isrc:v i=.source) :
      A i={i} ∧ {i,b}∈D ∧ ∀X∈D,i∈X→b∈X := by
    have it:=active (isrc ▸ (by decide : Role.source≠Role.unused))
    obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp it).1
    have hs:=structure' i (wu iw) ri
    rw [active_eq it] at isrc
    rcases hs with hg|⟨_,rest⟩
    · simp only [k,kind,hg,if_true] at isrc
      split_ifs at isrc
    · exact rest
  have classified : Valid L W v := by
    constructor
    · exact zero'
    · intro i _ typ
      have it:=active (i:=i) (by rcases typ with h|h|h <;> rw [h] <;> decide)
      apply (test _ (singleton_subset_iff.mpr it)).mpr
      rw [ps]
      by_cases ib:i=b
      · simpa only [ib,Ab] using bs
      · by_contra neg
        have e:v i=.source := by simp [active_eq it,k,kind,ib,show U.filter (fun j=>r j=i)∉D from neg]
        rw [e] at typ;rcases typ with h|h|h <;> contradiction
    · intro i _ j _ ci typ
      have it:=active (ci ▸ (by decide : Role.center≠Role.unused))
      have jt:=active (i:=j) (by rcases typ with h|h <;> rw [h] <;> decide)
      have ib:=identify ci;subst i
      apply (test _ (insert_subset_iff.mpr ⟨it,singleton_subset_iff.mpr jt⟩)).mpr;rw [pp]
      rcases typ with src|high
      · obtain ⟨eq,h,_⟩:=info src;rw [eq];simpa only [pair_comm] using h
      · by_contra neg
        rw [active_eq jt] at high
        simp only [k,kind,show insert b (U.filter (fun a=>r a=j))∉D from neg,if_false] at high
        split_ifs at high
    · intro i _ j _ ci low ht
      have it:=active (ci ▸ (by decide : Role.center≠Role.unused))
      have jt:=active (low ▸ (by decide : Role.low≠Role.unused))
      have ib:=identify ci;subst i
      have h:=(test _ (insert_subset_iff.mpr ⟨it,singleton_subset_iff.mpr jt⟩)).mp ht
      rw [pp] at h;rw [active_eq jt] at low
      simp only [k,kind,show insert b (U.filter (fun a=>r a=j))∈D from h,if_true] at low
      split_ifs at low
    · intro X hx i ix;rw [active_eq (su X hx ix)];exact role_bounds _
    · intro Y hy i iy src
      obtain ⟨X,hx,rfl⟩:=mem_image.mp hy
      have it:=su _ (mem_image_of_mem _ hx) iy
      obtain ⟨iw,ri⟩:=mem_filter.mp (mem_filter.mp it).1
      have ix: i∈X:=(member _ hx _ (wu iw)).mp (by simpa only [ri] using iy)
      have bx:=(info src).2.2 _ (mem_filter.mp hx).1 ix
      have br:b∈X.image r:=rb ▸ mem_image_of_mem r bx
      exact ⟨b,br,by simp [active_eq (su _ (mem_image_of_mem _ hx) br),k,kind]⟩
    · exact closed
  have ls (X) (hx:X∈L) : X⊆W := (su _ hx).trans ((filter_subset _ _).trans (filter_subset _ _))
  have proven:=semantic_window W L v wc ls (fun i _ j _ ci cj=>(identify ci).trans (identify cj).symm) classified
  apply proven.trans
  apply sum_le_sum;intro i iw
  by_cases it:i∈T
  · obtain ⟨_,ri⟩:=mem_filter.mp (mem_filter.mp it).1
    simp [active_eq it,ri,sc i it,k,G]
  · simp only [v,it,if_false,wt,zero_mul]
    by_cases ri:r i=i
    · have zeroCol : column G i=∅ := eq_empty_iff_forall_notMem.mpr
        (fun X h => it (mem_filter.mpr ⟨mem_filter.mpr ⟨iw,ri⟩,X,(mem_filter.mp h).1,(mem_filter.mp h).2⟩))
      have pos : 0≤wt (k i) := by cases k i <;> decide
      rw [if_pos ri]; exact mul_nonneg pos (show 0≤score G i by simp [score,zeroCol])
    · simp [ri]

/-- One named forced singleton provides a simultaneous window certificate. -/
theorem one_center_weights (U : Finset α) (D : Finset (Finset α))
    (sub : ∀X∈D,X⊆U) (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D)
    (b : α) (bu : b∈U) (bs : {b}∈D)
    (onlyB : ∀i∈U,∀j∈U,i≠j → {j}∈D → (∀X∈D,i∈X → j∈X) → j=b) :
    ∃w:α→ℕ,(∃i∈U,0 < w i) ∧ ∀W⊆U,W.card=5 →
      0≤∑i∈W,(w i:ℤ)*score (trace D W) i := by
  classical
  rcases one_center_structure U D sub bot meet b bu bs onlyB with ⟨i,iu,win⟩|⟨r,rb,rep,sat,st⟩
  · refine ⟨fun j => if j=i then 1 else 0,⟨i,iu,by simp⟩,?_⟩
    intro W _ wc
    by_cases iw:i∈W <;> simp [Nat.cast_ite,ite_mul,iw,win W wc]
  · let w (i:α) := if r i=i then (wt (kind U D r b i)).toNat else 0
    refine ⟨w,⟨b,bu,by simp [w,kind,rb,wt]⟩,?_⟩
    intro W wu wc
    have cast (i:α) : (w i:ℤ)=if r i=i then wt (kind U D r b i) else 0 := by
      have pos: 0≤wt (kind U D r b i) := by cases kind U D r b i <;> decide
      simp [w,Nat.cast_ite,Int.toNat_of_nonneg pos]
    simpa only [cast] using projected_star U D r b bu bs rb rep sat st bot meet W wu wc
end OMA.OneSinkProof.CommonSink

namespace OMA.OneSinkProof.CommonSink
open Finset OMA.OneSinkProof.PhanSupport OMA.OneSinkProof.PhanTransfer
variable {α : Type*} [LinearOrder α]

theorem single_forced_coatom (U : Finset α) (F : Finset (Finset α)) (m : ℕ)
    (size : U.card=m+5) (top : U∈F) (sub : ∀A∈F,A⊆U)
    (union : ∀A∈F,∀B∈F,A∪B∈F)
    (b : α) (bu:b∈U) (cb:U.erase b∈F)
    (onlyB : ∀i∈U,∀j∈U,i≠j → U.erase j∈F → (∀A∈F,i∉A → j∉A) → j=b)
    (c : Finset α→ℝ) (hc : ∀B,0≤c B) :
    ∃k∈U,(∑A∈F.filter (k∉·),∑B∈A.powersetCard m,c B) ≤
      ∑A∈F.filter (k∈·),∑B∈(A.erase k).powersetCard m,c B := by
  let D := complementFamily U F
  have dd (X) (hX:X∈D) : X⊆U := by obtain ⟨A,_,rfl⟩:=mem_image.mp hX;exact sdiff_subset
  have bs : {b}∈D := by
    refine mem_image.mpr ⟨U.erase b,cb,?_⟩
    ext i; by_cases e:i=b
    · simpa only [e,mem_sdiff,mem_erase,mem_singleton,ne_self_iff_false,false_and,not_false_eq_true,and_true] using (show b∈U ↔ b=b by simp [bu])
    · simp [mem_erase,e]
  have dn (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (sg:{j}∈D) :
      (∀X∈D,i∈X→j∈X) → j=b := by
    intro link
    obtain ⟨A,hA,eq⟩:=mem_image.mp sg
    have r := congrArg (fun T:Finset α => U\T) eq
    simp [sdiff_sdiff_eq_sdiff_union (sub A hA),sdiff_singleton_eq_erase] at r
    exact onlyB i iu j ju ij (r ▸ hA) (fun A hA ai =>
      (mem_sdiff.mp (link (U\A) (mem_image.mpr ⟨_,hA,rfl⟩) (mem_sdiff.mpr ⟨iu,ai⟩))).2)
  obtain ⟨w,pos,score⟩ := one_center_weights U D dd (complement_empty top) (complement_closed union) b bu bs dn
  apply weighted_transfer_nonzero F sub m w pos _ c hc
  intro B hB
  obtain ⟨bu,bc⟩:=mem_powersetCard.mp hB
  apply (score (U\B) sdiff_subset (by rw [card_sdiff_of_subset bu,size,bc];omega)).trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z:ℤ => (w i:ℤ)*z) (complement_score sub bu (mem_sdiff.mp hi).1)
end OMA.OneSinkProof.CommonSink

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H4 := by
  classical
  intro n m F x _ data union _ hx
  obtain ⟨U,top,size,sub,_,single⟩:=data
  obtain ⟨b,beq⟩:=Finset.card_eq_one.mp single
  have bm : b∈U.filter (fun j => U.erase j∈F ∧ ∃i∈U,i≠j ∧ ∀X∈F,i∉X→j∉X) :=
    beq.symm ▸ Finset.mem_singleton_self _
  obtain ⟨bu,cb,_⟩:=Finset.mem_filter.mp bm
  have onlyB (i) (iu:i∈U) (j) (ju:j∈U) (ij:i≠j) (co:U.erase j∈F) (edge:∀X∈F,i∉X→j∉X) :
      j=b := by
    apply Finset.mem_singleton.mp
    rw [←beq]
    exact Finset.mem_filter.mpr ⟨ju,co,i,iu,ij,edge⟩
  obtain ⟨i,_,good⟩:=OMA.OneSinkProof.CommonSink.single_forced_coatom U F m size top sub union
    b bu cb onlyB (fun B => ∏ j∈B,x j) (fun B => Finset.prod_nonneg (fun j _=>hx j))
  exact ⟨i,good⟩
