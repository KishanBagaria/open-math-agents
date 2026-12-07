import Mathlib
import Mathlib.Tactic.IntervalCases
/-! Principal supports and a distinguished-coordinate criterion for Phan’s weighted inequality. The first part reuses the dual incidence and maximal-core lemmas from the preceding one-center work. -/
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
namespace OMA.CommonSink
open Finset OMA.PhanTransfer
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
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- A counterexample can only have principal supports of at most three;
a three-point support consists of inseparable coordinates. -/
theorem forced_support (U : Finset α) (D : Finset (Finset α)) (sub : ∀X∈D,X⊆U)
    (bot : ∅∈D) (meet : ∀X∈D,∀Y∈D,X∩Y∈D) :
    (∃i∈U,∀W:Finset α,W.card=5 → 0≤score (trace D W) i) ∨
      ∀i∈U, let A:=U.filter (fun j=>∀X∈D,i∈X→j∈X)
            A.card≤3 ∧ (3≤A.card → ∀j∈A,∀X∈D,j∈X→i∈X) := by
  classical
  by_cases ready:∃i∈U,∀W:Finset α,W.card=5 → 0≤score (trace D W) i
  · exact Or.inl ready
  right
  have full (i) (iu:i∈U): ∃X∈D,i∈X := by
    by_contra! abs
    apply ready;refine ⟨i,iu,fun W _=>?_⟩
    have none: column (trace D W) i=∅ := eq_empty_iff_forall_notMem.mpr
      (fun X h=>abs X (mem_filter.mp (mem_filter.mp h).1).1 (mem_filter.mp h).2)
    simp [score,none]
  let K:=principal D
  have self (i):i∈K i:=(properties D meet i).1
  have real (i) (iu:i∈U): K i∈D := by
    obtain ⟨X,hX,ix⟩:=full i iu;exact ((properties D meet i).2 X hX ix).1
  have least (X) (xd:X∈D) (i) (ix:i∈X) : K i⊆X := ((properties D meet i).2 _ xd ix).2
  intro i iu
  have eq : U.filter (fun j=>∀X∈D,i∈X→j∈X)=K i := by
    ext j;constructor
    · intro h;exact (mem_filter.mp h).2 _ (real _ iu) (self _)
    · intro h;exact mem_filter.mpr ⟨sub _ (real _ iu) h,fun X xd ix =>least _ xd _ ix h⟩
  dsimp only;rw [eq]
  let C:=U.filter (fun j=>K i⊆K j)
  obtain ⟨z,hz,mx⟩:=C.exists_max_image (fun a=>(K a).card) ⟨i,mem_filter.mpr ⟨iu,Subset.rfl⟩⟩
  obtain ⟨zu,iz⟩:=mem_filter.mp hz
  have bound (j) (ju:j∈U) (incl:K z⊆K j) : K j=K z :=
    (eq_of_subset_of_card_le incl (mx j (mem_filter.mpr ⟨ju,iz.trans incl⟩))).symm
  have no : ¬(4≤(K z).card ∨ 3≤(K z).card ∧ ∃Y∈D,Y.Nonempty ∧ Y⊂K z) :=
    fun h=>ready ⟨z,zu,maximal_core_score D meet bot z (fun X xd j jx=>bound j (sub _ xd jx)) h⟩
  have izc:=card_le_card iz
  constructor
  · by_contra! large;exact no (Or.inl (by omega))
  · intro three j jk X xd jx
    by_contra absent
    have jd:=real j (sub _ (real _ iu) jk)
    have jz:K j⊂K z:=ssubset_of_subset_of_ne ((least _ (real _ iu) _ jk).trans iz)
      (fun e=>absent (least _ xd _ jx (e ▸ iz (self i))))
    exact no (Or.inr ⟨by omega,K j,jd,⟨j,self j⟩,jz⟩)

/-- Translate the exact restriction to the original union-closed family:
the first alternative supplies one coordinate simultaneously for all layer coefficients. -/
theorem forcing_forest_alternative (U : Finset α) (F : Finset (Finset α)) (m:ℕ)
    (size:U.card=m+5) (top:U∈F) (sub:∀X∈F,X⊆U) (union:∀X∈F,∀Y∈F,X∪Y∈F) :
  (∃i∈U,∀ c:Finset α→ℝ,(∀B,0≤c B) →
    (∑X∈F.filter (i∉·),∑B∈X.powersetCard m,c B) ≤
    ∑X∈F.filter (i∈·),∑B∈(X.erase i).powersetCard m,c B) ∨
  (∀i∈U,let A:=U.filter (fun j=>∀X∈F,i∉X→j∉X)
        A.card≤3 ∧ (3≤A.card → ∀j∈A,∀X∈F,j∉X→i∉X)) := by
  classical
  let D:=complementFamily U F
  have du (X) (xd:X∈D): X⊆U:=by obtain ⟨A,_,rfl⟩:=mem_image.mp xd;exact sdiff_subset
  rcases forced_support U D du (complement_empty top) (complement_closed union) with ⟨i,iu,win⟩|shape
  · left;refine ⟨i,iu,?_⟩;intro c hc
    have nonneg (B) (hb:B∈U.powersetCard m) : 0≤((if i∈B then 0 else balance F B i):ℤ) := by
      split <;> rename_i ib
      · exact le_rfl
      · obtain ⟨bu,bc⟩:=mem_powersetCard.mp hb
        rw [←complement_score sub bu iu]
        exact win _ (by rw [card_sdiff_of_subset bu,size,bc];omega)
    apply sub_nonneg.mp
    rw [point_excess F sub m c i]
    apply sum_nonneg;intro B hb
    apply mul_nonneg (hc B)
    by_cases ib:i∈B
    · simp [ib]
    · have v:=nonneg B hb;rw [if_neg ib] at v ⊢
      exact_mod_cast v
  · right
    have flip (i j) (iu:i∈U) (ju:j∈U) : (∀X∈D,i∈X→j∈X) ↔ (∀X∈F,i∉X→j∉X) := by
      constructor
      · intro h X xd ix
        exact (mem_sdiff.mp (h (U\X) (mem_image.mpr ⟨_,xd,rfl⟩) (mem_sdiff.mpr ⟨iu,ix⟩))).2
      · intro h X xd ix;obtain ⟨A,aF,rfl⟩:=mem_image.mp xd
        exact mem_sdiff.mpr ⟨ju,h _ aF (mem_sdiff.mp ix).2⟩
    intro i iu
    have eq : U.filter (fun j=>∀X∈D,i∈X→j∈X)=U.filter (fun j=>∀X∈F,i∉X→j∉X) :=
      filter_congr (fun j ju=>flip i j iu ju)
    have ht:=shape i iu
    dsimp only at ht ⊢
    rw [eq] at ht
    exact ⟨ht.1,fun n j hj=>(flip j i (mem_filter.mp hj).1 iu).mp (ht.2 n j hj)⟩
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

private theorem count_low (L : Finset (Finset α)) (C V:Finset α) (b:α) (f:α→α)
    (bc:b∉C) (bv:b∉V) (sep:Disjoint C V) (fc:∀j∈V,f j∈C)
    (bot:∅∈L) (bs:{b}∈L) (cs:∀j∈C,{j}∈L) (bp:∀j∈C,{b,j}∈L)
    (vp:∀j∈V,{j,f j}∈L) : 2+2*C.card+V.card≤L.card := by
  classical
  let B:=insert b C
  let S:=B.image (fun i=>({i}:Finset α))
  let P:=C.image (fun i=>({b,i}:Finset α))
  let Q:=V.image (fun i=>({i,f i}:Finset α))
  have bb (i) (ic:i∈C) : b≠i := fun h=>bc (h ▸ ic)
  have vf (i) (iv:i∈V) : i≠f i := fun e=>disjoint_left.mp sep (fc i iv) (e ▸ iv)
  have pc (i) (ic:i∈C): ({b,i}:Finset α).card=2 := by simp [bb i ic]
  have qc (i) (iv:i∈V): ({i,f i}:Finset α).card=2 := by simp [vf i iv]
  have sc : S.card=1+C.card := by
    rw [show S.card=B.card from card_image_of_injective _ (fun i j e=>singleton_injective e),
      show B.card=C.card+1 from card_insert_of_notMem bc];omega
  have pi (i j) (ic:i∈C) (jc:j∈C) (eq:({b,i}:Finset α)={b,j}):i=j := by
    have m : i∈({b,j}:Finset α) := eq ▸ (show i∈({b,i}:Finset α) by simp)
    simpa [Ne.symm (bb _ ic)] using m
  have qi (i j) (iv:i∈V) (jv:j∈V) (eq:({i,f i}:Finset α)={j,f j}):i=j := by
    have m : i∈({j,f j}:Finset α):=eq ▸ mem_insert_self _ _
    rcases mem_insert.mp m with h|h
    · exact h
    · exact (disjoint_left.mp sep (fc j jv) ((mem_singleton.mp h) ▸ iv)).elim
  have pcard:P.card=C.card:=card_image_of_injOn (fun i hi j hj=>pi i j hi hj)
  have qcard:Q.card=V.card:=card_image_of_injOn (fun i hi j hj=>qi i j hi hj)
  have psize (X) (p:X∈P):X.card=2 := by obtain ⟨i,ic,rfl⟩:=mem_image.mp p;exact pc _ ic
  have qsize (X) (q:X∈Q):X.card=2 := by obtain ⟨i,iv,rfl⟩:=mem_image.mp q;exact qc _ iv
  have sSize (X) (s:X∈S):X.card=1:=by obtain ⟨i,_,rfl⟩:=mem_image.mp s;exact card_singleton _
  have dis:Disjoint P Q := disjoint_left.mpr (by
    intro X px qx;obtain ⟨i,ic,rfl⟩:=mem_image.mp px
    obtain ⟨j,jv,e⟩:=mem_image.mp qx
    have m:j∈({b,i}:Finset α):=e ▸ mem_insert_self _ _
    rcases mem_insert.mp m with h|h
    · exact bv (h ▸ jv)
    · exact disjoint_left.mp sep ic ((mem_singleton.mp h) ▸ jv))
  have ds:Disjoint S (P∪Q) := disjoint_left.mpr (by intro X xs h;rcases mem_union.mp h with h|h <;>
    first | have:=psize _ h;have:=sSize _ xs;omega | have:=qsize _ h;have:=sSize _ xs;omega)
  have empty:∅∉S∪(P∪Q) := by
    intro h;rcases mem_union.mp h with h|h
    · simpa using sSize _ h
    · rcases mem_union.mp h with h|h
      · simpa using psize _ h
      · simpa using qsize _ h
  have sub:insert ∅ (S∪(P∪Q))⊆L := by
    intro X h;rcases mem_insert.mp h with rfl|h
    · exact bot
    rcases mem_union.mp h with h|h
    · obtain ⟨i,ib,rfl⟩:=mem_image.mp h;rcases mem_insert.mp ib with rfl|ic
      · exact bs
      · exact cs _ ic
    rcases mem_union.mp h with h|h
    · obtain ⟨i,ic,rfl⟩:=mem_image.mp h;exact bp i ic
    · obtain ⟨i,iv,rfl⟩:=mem_image.mp h;exact vp i iv
  have bound:=card_le_card sub
  rw [card_insert_of_notMem empty,card_union_of_disjoint ds,card_union_of_disjoint dis,sc,pcard,qcard] at bound
  omega

private theorem count_high (H : Finset (Finset α)) (K C V:Finset α)
    (core:∀X∈H,K⊆X) (outside:∀X∈H,X\K⊆C∪V)
    (active:∀X∈H,∀i∈X\K,i∈V→∃j∈X\K,j∈C) (dis:Disjoint C V) :
    H.card + 2^V.card ≤ 2^(C.card+V.card)+1 := by
  classical
  let I:=H.image (fun X=>X\K)
  let P:=V.powerset.erase ∅
  have inj : Set.InjOn (fun X : Finset α=>X\K) ↑H := by
    intro X hx Y hy eq
    change X\K=Y\K at eq
    rw [←union_sdiff_of_subset (core _ hx),←union_sdiff_of_subset (core _ hy),eq]
  have sep : Disjoint I P := disjoint_left.mpr (by
    intro A hI hP;obtain ⟨X,hx,rfl⟩:=mem_image.mp hI
    obtain ⟨ne,av⟩:=mem_erase.mp hP
    obtain ⟨i,ix⟩:=Finset.nonempty_iff_ne_empty.mpr ne
    have ax:=mem_powerset.mp av
    obtain ⟨j,jx,jc⟩:= active X hx i ix (ax ix)
    exact disjoint_left.mp dis jc (ax jx))
  have subset : I∪P⊆(C∪V).powerset := by
    intro A h;apply mem_powerset.mpr
    rcases mem_union.mp h with hi|hp
    · obtain ⟨X,hx,rfl⟩:=mem_image.mp hi;exact outside _ hx
    · exact (mem_powerset.mp (mem_erase.mp hp).2).trans subset_union_right
  have h:=card_le_card subset
  have pe: ∅∈V.powerset:=mem_powerset.mpr (empty_subset _)
  have pos:0<V.powerset.card:=card_pos.mpr ⟨_,pe⟩
  rw [card_union_of_disjoint sep,show I.card=H.card from card_image_of_injOn inj,
    show P.card=V.powerset.card-1 from card_erase_of_mem pe,card_powerset,card_powerset,
    card_union_of_disjoint dis] at h
  rw [card_powerset] at pos;omega

private theorem transferred_gap (k t:ℕ) (hk:3≤k) (ht:t≤k): 2^t+2*k≤2^k+2*t := by
  induction k, hk using Nat.le_induction generalizing t with
  | base => interval_cases t <;> decide
  | succ k hk ih =>
    by_cases eq:t=k+1
    · rw [eq]
    · have prev:=ih t (by omega)
      have pos:2≤2^k:=by have : k < 2^k := Nat.lt_two_pow_self;omega
      rw [pow_succ];omega

/-- A source of a distinguished center works pointwise if each remaining site is
paired with the center and has a singleton row, or is attached to such a site. -/
theorem distinguished_estimate (U : Finset α) (D : Finset (Finset α)) (a b:α) (ab:a≠b)
    (G : Finset α) (ga:a∉G) (gb:b∉G)
    (bot:∅∈D) (bs:{b}∈D) (force:∀X∈D,a∈X→b∈X)
    (pairs:∀i∈G,{i}∈D ∧ {b,i}∈D)
    (remote:∀j∈U,j≠a→j≠b→j∉G→
      ∃i∈G,{j,i}∈D ∧ ∀X∈D,j∈X→i∈X)
    (k:ℕ) (hk:3≤k) (W : Finset α) (wu:W⊆U) (size:W.card=k+2) :
    ((2+2*k:ℕ):ℤ)-((2^k:ℕ):ℤ)≤score (trace D W) a := by
  classical
  let H:=column (trace D W) a
  let L:=(trace D W).filter (a∉·)
  have ct:H.card+L.card=(trace D W).card :=card_filter_add_card_filter_not _
  change ((2+2*k:ℕ):ℤ)-((2^k:ℕ):ℤ)≤((trace D W).card:ℤ)-2*(H.card:ℤ)
  by_cases hit:H.Nonempty
  swap
  · have he: H.card=0:=by simp [Finset.not_nonempty_iff_eq_empty.mp hit]
    have pos:0<(trace D W).card:=card_pos.mpr ⟨∅,mem_filter.mpr ⟨bot,empty_subset _⟩⟩
    have g:=transferred_gap k 0 hk (Nat.zero_le _)
    simp at g;omega
  obtain ⟨X₀,x₀⟩:=hit
  let K:Finset α:={a,b}
  have core (X) (hx:X∈H) : K⊆X := by
    obtain ⟨xg,ax⟩:=mem_filter.mp hx
    exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force _ (mem_filter.mp xg).1 ax)⟩
  have inw (X) (hx:X∈H) : X⊆W := (mem_filter.mp (mem_filter.mp hx).1).2
  have kw:K⊆W := (core _ x₀).trans (inw _ x₀)
  have aw:a∈W:=kw (mem_insert_self _ _)
  have bw:b∈W:=kw (by simp [K])
  let E:=W\K
  let C:=E∩G
  let V:=(E\G).filter (fun j=>∃X∈H,j∈X)
  have dis:Disjoint C V:=disjoint_left.mpr (fun j jc jv=>
    (mem_sdiff.mp (mem_filter.mp jv).1).2 (mem_inter.mp jc).2)
  have ve:V⊆E:= (filter_subset _ _).trans sdiff_subset
  have ce:C⊆E:=inter_subset_left
  have ew:E⊆W:=sdiff_subset
  have neab (j) (je:j∈E):j≠a ∧ j≠b := by
    have nk: j∉({a,b}:Finset α):=(mem_sdiff.mp je).2;simp at nk;exact nk
  have dep (j) (jv:j∈V):∃i∈C,{j,i}∈D ∧ ∀X∈D,j∈X→i∈X := by
    obtain ⟨ne,⟨X,hx,jx⟩⟩:=mem_filter.mp jv
    obtain ⟨i,ig,px,fx⟩:=remote j (wu (ew (ve jv))) (neab _ (ve jv)).1 (neab _ (ve jv)).2 (mem_sdiff.mp ne).2
    have iw:=inw _ hx (fx _ (mem_filter.mp (mem_filter.mp hx).1).1 jx)
    have ik:i∉K:=by
      intro h;rcases mem_insert.mp h with e|sg
      · exact ga (e ▸ ig)
      · exact gb ((mem_singleton.mp sg) ▸ ig)
    exact ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iw,ik⟩,ig⟩,px,fx⟩
  let f (i:α):=if h:i∈V then Classical.choose (dep i h) else b
  have fp (i) (iv:i∈V): f i∈C ∧ {i,f i}∈D ∧ ∀X∈D,i∈X→f i∈X := by
    simpa only [f,dif_pos iv] using Classical.choose_spec (dep i iv)
  have high:=count_high H K C V core (by
    intro X hx j jx;have ex : j∈E:=mem_sdiff.mpr ⟨inw _ hx (mem_sdiff.mp jx).1,(mem_sdiff.mp jx).2⟩
    by_cases jg:j∈G
    · exact mem_union_left _ (mem_inter.mpr ⟨ex,jg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ex,jg⟩,X,hx,(mem_sdiff.mp jx).1⟩))
    (by intro X hx j jx jv
        have h:=fp j jv
        exact ⟨f j,mem_sdiff.mpr ⟨h.2.2 X (mem_filter.mp (mem_filter.mp hx).1).1 (mem_sdiff.mp jx).1,
            (mem_sdiff.mp (ce h.1)).2⟩,h.1⟩) dis
  have lmem (X:Finset α) (xd:X∈D) (xw:X⊆W) (ax:a∉X):X∈L:=
    mem_filter.mpr ⟨mem_filter.mpr ⟨xd,xw⟩,ax⟩
  have low:=count_low L C V b f (fun h=>gb (mem_inter.mp h).2)
    (fun h=>(neab _ (ve h)).2 rfl) dis (fun j jv=>(fp j jv).1)
    (lmem ∅ bot (empty_subset _) (notMem_empty _))
    (lmem _ bs (singleton_subset_iff.mpr bw) (by simpa using ab))
    (fun i ic=>lmem _ (pairs _ (mem_inter.mp ic).2).1 (singleton_subset_iff.mpr (ew (ce ic))) (by simpa using (neab _ (ce ic)).1.symm))
    (fun i ic=>lmem _ (pairs _ (mem_inter.mp ic).2).2 (insert_subset_iff.mpr ⟨bw,singleton_subset_iff.mpr (ew (ce ic))⟩)
      (by simp [ab,(neab _ (ce ic)).1.symm]))
    (fun i iv=>lmem _ (fp i iv).2.1 (insert_subset_iff.mpr ⟨ew (ve iv),singleton_subset_iff.mpr (ew (ce (fp i iv).1))⟩)
      (by simp [(neab _ (ve iv)).1.symm,(neab _ (ce (fp i iv).1)).1.symm]))
  have se:=card_le_card (union_subset ce ve)
  rw [card_union_of_disjoint dis] at se
  have ec:E.card=k:=by dsimp [E];rw [card_sdiff_of_subset kw,size];simp [K,ab]
  rw [ec] at se
  have gp:=transferred_gap k (C.card+V.card) hk se
  have vpow : V.card < 2^V.card := Nat.lt_two_pow_self
  omega

theorem distinguished_score (U : Finset α) (D : Finset (Finset α)) (a b:α) (ab:a≠b)
    (G : Finset α) (ga:a∉G) (gb:b∉G)
    (bot:∅∈D) (bs:{b}∈D) (force:∀X∈D,a∈X→b∈X)
    (pairs:∀i∈G,{i}∈D ∧ {b,i}∈D)
    (remote:∀j∈U,j≠a→j≠b→j∉G→
      ∃i∈G,{j,i}∈D ∧ ∀X∈D,j∈X→i∈X)
    (W : Finset α) (wu:W⊆U) (size:W.card=5) : 0≤score (trace D W) a := by
  simpa only [Nat.reduceMul,Nat.reducePow,Nat.reduceAdd,Int.reduceNeg,sub_self] using
    distinguished_estimate U D a b ab G ga gb bot bs force pairs remote 3 (by decide) W wu size

/-- A fixed-coordinate extension of the codimension-five inequality. The original
family may be arbitrary: only the listed one- and two-point deletions are used. -/
theorem distinguished_coordinate (U : Finset α) (F : Finset (Finset α)) (m:ℕ)
    (size:U.card=m+5) (top:U∈F) (sub:∀X∈F,X⊆U)
    (a b:α) (au:a∈U) (bu:b∈U) (ab:a≠b)
    (G:Finset α) (gu:G⊆U) (ga:a∉G) (gb:b∉G)
    (bc:U.erase b∈F) (edge:∀X∈F,a∉X→b∉X)
    (pairs:∀i∈G,U.erase i∈F ∧ (U.erase b).erase i∈F)
    (other:∀j∈U,j≠a→j≠b→j∉G→∃i∈G,(U.erase j).erase i∈F ∧ ∀X∈F,j∉X→i∉X)
    (c:Finset α→ℝ) (hc:∀B,0≤c B) :
    (∑X∈F.filter (a∉·),∑B∈X.powersetCard m,c B) ≤
    ∑X∈F.filter (a∈·),∑B∈(X.erase a).powersetCard m,c B := by
  classical
  let D:=complementFamily U F
  have one (i) (iu:i∈U) (h:U.erase i∈F):{i}∈D := by
    refine mem_image.mpr ⟨_,h,?_⟩
    ext z;by_cases eq:z=i <;> simp [eq,iu]
  have two (i j) (iu:i∈U) (ju:j∈U) (h:(U.erase i).erase j∈F):{i,j}∈D := by
    refine mem_image.mpr ⟨_,h,?_⟩
    ext z;by_cases eq:z=i <;> by_cases eq':z=j <;> simp [eq,eq',iu,ju]
  have flip (i j) (ju:j∈U) (h:∀X∈F,i∉X→j∉X) (X) (xd:X∈D) (ix:i∈X) : j∈X := by
    obtain ⟨Y,yf,rfl⟩:=mem_image.mp xd;exact mem_sdiff.mpr ⟨ju,h _ yf (mem_sdiff.mp ix).2⟩
  have localScore := distinguished_score U D a b ab G ga gb (complement_empty top) (one b bu bc) (flip _ _ bu edge)
    (fun i ig => ⟨one _ (gu ig) (pairs _ ig).1,two _ _ bu (gu ig) (pairs _ ig).2⟩)
    (fun j ju ja jb jg => by obtain ⟨i,ig,yf,e⟩:=other j ju ja jb jg
                             exact ⟨i,ig,two _ _ ju (gu ig) yf,flip _ _ (gu ig) e⟩)
  apply sub_nonneg.mp;rw [point_excess F sub m c a]
  apply sum_nonneg;intro B hb;apply mul_nonneg (hc B)
  by_cases ib:a∈B
  · simp [ib]
  · rw [if_neg ib]
    obtain ⟨bs,sz⟩:=mem_powersetCard.mp hb
    have external:=localScore (U\B) sdiff_subset (by rw [card_sdiff_of_subset bs,size,sz];omega)
    change 0≤score (trace (complementFamily U F) (U\B)) a at external
    rw [complement_score sub bs au] at external
    exact_mod_cast external
end OMA.CommonSink

namespace OMA.CommonSink
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Equality examples at all cardinalities: optional outsiders are arbitrary
in rows containing both a,b, and at most one outsider occurs without a. -/
theorem equality_family (C:Finset α) (a b:α) (ab:a≠b) (ac:a∉C) (bc:b∉C) :
  let W:=insert a (insert b C)
  ∃D:Finset (Finset α), (∀X∈D,X⊆W) ∧ ∅∈D ∧ {b}∈D ∧
    (∀i∈C,{i}∈D ∧ {b,i}∈D) ∧ (∀X∈D,a∈X→b∈X) ∧
    (∀X∈D,∀Y∈D,X∩Y∈D) ∧ score (trace D W) a=((2+2*C.card:ℕ):ℤ)-((2^C.card:ℕ):ℤ) := by
  classical
  let W:=insert a (insert b C)
  let Z:=insert (∅:Finset α) (C.image (fun i=>({i}:Finset α)))
  let L:=Z ∪ Z.image (insert b)
  let H:=C.powerset.image (fun Y=>insert a (insert b Y))
  let D:=L∪H
  have zs (X) (xz:X∈Z) : X⊆C := by
    rcases mem_insert.mp xz with rfl|h
    · exact empty_subset _
    obtain ⟨i,ic,rfl⟩:=mem_image.mp h;exact singleton_subset_iff.mpr ic
  have closedZ (X) (xz:X∈Z) (Y:Finset α) (yx:Y⊆X):Y∈Z := by
    by_cases none:Y=∅
    · exact none ▸ mem_insert_self _ _
    obtain ⟨j,jy⟩:=Finset.nonempty_iff_ne_empty.mpr none
    rcases mem_insert.mp xz with rfl|xs
    · exact (notMem_empty _ (yx jy)).elim
    obtain ⟨i,ic,rfl⟩:=mem_image.mp xs
    have jy':j=i:=mem_singleton.mp (yx jy)
    have eq:Y={i}:=Subset.antisymm yx (singleton_subset_iff.mpr (jy' ▸ jy))
    exact mem_insert_of_mem (eq ▸ mem_image_of_mem (fun j=>({j}:Finset α)) ic)
  have ls (X) (xl:X∈L): X⊆insert b C := by
    rcases mem_union.mp xl with z|h
    · exact (zs _ z).trans (subset_insert _ _)
    obtain ⟨Y,yz,rfl⟩:=mem_image.mp h;exact insert_subset_insert _ (zs _ yz)
  have ah (X) (xh:X∈H) : a∈X ∧ b∈X ∧ X⊆W := by
    obtain ⟨Y,y,rfl⟩:=mem_image.mp xh;exact ⟨by simp,by simp,insert_subset_insert _ (insert_subset_insert _ (mem_powerset.mp y))⟩
  have na (X) (xl:X∈L): a∉X:=fun ax=> (show a∉insert b C by simp [ab,ac]) (ls _ xl ax)
  have downL (X) (xl:X∈L) (Y:Finset α) (yx:Y⊆X) : Y∈L := by
    rcases mem_union.mp xl with z|h
    · exact mem_union_left _ (closedZ _ z _ yx)
    obtain ⟨T,tz,rfl⟩:=mem_image.mp h
    by_cases by':b∈Y
    · have inc : Y.erase b⊆T:=fun i hi=>(mem_insert.mp (yx (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
      exact mem_union_right _ (mem_image.mpr ⟨Y.erase b,closedZ _ tz _ inc,insert_erase by'⟩)
    · have inc:Y⊆T:=fun i hi=>(mem_insert.mp (yx hi)).resolve_left (fun e=>by' (e ▸ hi))
      exact mem_union_left _ (closedZ _ tz _ inc)
  have ds (X) (xd:X∈D):X⊆W := by rcases mem_union.mp xd with l|h;exact (ls _ l).trans (subset_insert _ _);exact (ah _ h).2.2
  refine ⟨D,ds,mem_union_left _ (mem_union_left _ (mem_insert_self _ _)),?_,?_,?_,?_,?_⟩
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨∅,mem_insert_self _ _,rfl⟩))
  · intro i ic;have zi:({i}:Finset α)∈Z:=mem_insert_of_mem (mem_image_of_mem _ ic)
    exact ⟨mem_union_left _ (mem_union_left _ zi),mem_union_left _ (mem_union_right _ (mem_image_of_mem _ zi))⟩
  · intro X xd ax;rcases mem_union.mp xd with l|h;exact (na _ l ax).elim;exact (ah _ h).2.1
  · intro X xd Y yd
    rcases mem_union.mp xd with l|h
    · exact mem_union_left _ (downL _ l _ inter_subset_left)
    rcases mem_union.mp yd with l|h'
    · exact mem_union_left _ (downL _ l _ inter_subset_right)
    obtain ⟨I,ii,rfl⟩:=mem_image.mp h;obtain ⟨J,jj,rfl⟩:=mem_image.mp h'
    apply mem_union_right _;apply mem_image.mpr
    refine ⟨I∩J,mem_powerset.mpr (inter_subset_left.trans (mem_powerset.mp ii)),?_⟩
    ext z;simp only [mem_insert,mem_inter];tauto
  · have tr:trace D W=D:=filter_true_of_mem ds
    have col:column D a=H := by
      ext X;constructor
      · intro h;exact (mem_union.mp (mem_filter.mp h).1).resolve_left (fun l=>na _ l (mem_filter.mp h).2)
      · intro h;exact mem_filter.mpr ⟨mem_union_right _ h,(ah _ h).1⟩
    have dis:Disjoint L H:=disjoint_left.mpr (fun X l h=>na _ l (ah _ h).1)
    have emp:∅∉C.image (fun j=>({j}:Finset α)) := by
      intro h;obtain ⟨i,_,e⟩:=mem_image.mp h;exact (singleton_ne_empty i) e
    have zc: Z.card=C.card+1:=by rw [show Z=insert ∅ (C.image (fun i=>({i}:Finset α))) from rfl,
        card_insert_of_notMem emp,card_image_of_injective _ singleton_injective]
    have bz (X) (xz:X∈Z): b∉X:=fun h=>bc (zs _ xz h)
    have lc:L.card=2*Z.card := by
      have split:Disjoint Z (Z.image (insert b)):=disjoint_left.mpr (by
        intro X xz h;obtain ⟨Y,_,rfl⟩:=mem_image.mp h;exact bz _ xz (mem_insert_self _ _))
      have inj:Set.InjOn (fun X:Finset α=>insert b X) (Z:Set (Finset α)) := by
        intro X xz Y yz e
        have v:=congrArg (fun T:Finset α=>T.erase b) e
        simpa [bz _ xz,bz _ yz] using v
      change (Z∪Z.image (insert b)).card=_
      rw [card_union_of_disjoint split,card_image_of_injOn inj];omega
    have hc:H.card=2^C.card:=by
      have inj:Set.InjOn (fun X:Finset α=>insert a (insert b X)) ↑C.powerset:=by
        intro X hx Y hy e
        have v:=congrArg (fun T:Finset α=>(T.erase a).erase b) e
        have no (X:Finset α) (xc:X⊆C): a∉X ∧ b∉X := ⟨fun h=>ac (xc h),fun h=>bc (xc h)⟩
        have xx:=no _ (mem_powerset.mp hx);have yy:=no _ (mem_powerset.mp hy)
        simpa [ab,xx.1,xx.2,yy.1,yy.2] using v
      exact (card_image_of_injOn inj).trans (card_powerset C)
    rw [tr,score,col,show D.card=L.card+H.card from card_union_of_disjoint dis,lc,zc,hc];omega
end OMA.CommonSink

#print axioms OMA.CommonSink.equality_family
#print axioms OMA.CommonSink.forcing_forest_alternative
#print axioms OMA.CommonSink.distinguished_estimate
#print axioms OMA.CommonSink.distinguished_coordinate
