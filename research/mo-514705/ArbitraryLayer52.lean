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



namespace OMA.FiveObstruction52
open Finset OMA.PhanSupport OMA.PhanTransfer
set_option maxRecDepth 30000
set_option maxHeartbeats 0
abbrev I := Fin 26
abbrev P := Bool × I

def indices (j : P) : Finset I :=
  if j.1 then {j.2,j.2+4,j.2+11,j.2+16} else {j.2,j.2+1,j.2+3,j.2+9}
def block (j : P) : Finset P := insert (false,j.2) ((indices j).image fun x => (true,x))
def floorSet (j : P) : Finset P :=
  if j.1 then {(false,j.2),(true,j.2)} else {(true,j.2)}
def legal (A : Finset P) : Prop := ∀ x∈A, (true,x.2)∈A
instance (A : Finset P) : Decidable (legal A) := inferInstanceAs (Decidable (∀ x∈A, (true,x.2)∈A))
def rows (j : P) : Finset (Finset P) :=
  (block j).powerset.filter (fun A => legal A ∧ ((A.image Prod.snd).card≤1 ∨ floorSet j⊆A))
def allRows : Finset (Finset P) := univ.biUnion rows
def family : Finset (Finset P) := complementFamily univ allRows
def event (j : P) : Finset P := univ \ block j
def events : Finset (Finset P) := univ.image event
def wt (j : P) : ℤ := if j.1 then 7 else 5
noncomputable def coefficient (B : Finset P) : ℝ :=
  ∑ j : P, if event j=B then (wt j:ℝ) else 0
def localScore (j i : P) : ℤ :=
  if i.1 then (if i.2=j.2 then (if j.1 then -5 else -12) else (if j.1 then 3 else 2))
  else (if j.1 then -3 else 4)

theorem score_sum_fast : ∀ i : P, (∑ j:P,wt j*(if i∈block j then localScore j i else 0)) =
    if i.1 then -2 else -1 := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem distinct_indices : ∀ j k : P,j≠k → ((indices j)∩(indices k)).card≤1 := by decide +kernel
theorem layer : ∀ j : P,(event j).card=47 := by decide +kernel
theorem projected_block : ∀ j : P, (block j).image Prod.snd=indices j := by decide +kernel

private theorem sub {A : Finset P} {j : P} (h : A∈rows j) : A⊆block j :=
  mem_powerset.mp (mem_filter.mp h).1
private theorem ok {A : Finset P} {j : P} (h : A∈rows j) : legal A := (mem_filter.mp h).2.1
private theorem meet_ok {A B : Finset P} (a : legal A) (b : legal B) : legal (A∩B) :=
  fun _ hx => mem_inter.mpr ⟨a _ (mem_inter.mp hx).1,b _ (mem_inter.mp hx).2⟩
private theorem small {A : Finset P} {j : P} (s : A⊆block j) (h : legal A)
    (c : (A.image Prod.snd).card≤1) : A∈rows j :=
  mem_filter.mpr ⟨mem_powerset.mpr s,h,.inl c⟩
private theorem cross {A : Finset P} {j k : P} (ne : j≠k) (sj : A⊆block j) (sk : A⊆block k) :
    (A.image Prod.snd).card ≤1 := by
  apply (card_le_card (subset_inter ((image_subset_image sj).trans_eq (projected_block j))
    ((image_subset_image sk).trans_eq (projected_block k)))).trans (distinct_indices j k ne)

theorem all_closed (A : Finset P) (hA : A∈allRows) (B : Finset P) (hB : B∈allRows) : A∩B∈allRows := by
  obtain ⟨i,_,a⟩ := mem_biUnion.mp hA
  obtain ⟨j,_,b⟩ := mem_biUnion.mp hB
  refine mem_biUnion.mpr ⟨i,mem_univ _,?_⟩
  have sa := (inter_subset_left (s₁:=A) (s₂:=B)).trans (sub a)
  have sb := (inter_subset_right (s₁:=A) (s₂:=B)).trans (sub b)
  have good := meet_ok (ok a) (ok b)
  by_cases e : i=j
  · subst j
    rcases (mem_filter.mp a).2.2 with ca|fa
    · exact small sa good ((card_le_card (image_subset_image inter_subset_left)).trans ca)
    rcases (mem_filter.mp b).2.2 with cb|fb
    · exact small sa good ((card_le_card (image_subset_image inter_subset_right)).trans cb)
    exact mem_filter.mpr ⟨mem_powerset.mpr sa, good, .inr (subset_inter fa fb)⟩
  · exact small sa good (cross e sa sb)

theorem exact_trace (j : P) : trace allRows (block j)=rows j := by
  ext A
  constructor
  · intro h
    obtain ⟨a,sa⟩ := mem_filter.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp a
    by_cases eq : i=j
    · exact eq ▸ hi
    · exact small sa (ok hi) (cross eq (sub hi) sa)
  · intro h
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,h⟩,sub h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem score_table : ∀ j : P, ∀ i∈block j,score (rows j) i=localScore j i := by decide +kernel

end OMA.FiveObstruction52

namespace OMA.FiveObstruction52
open Finset OMA.PhanSupport OMA.PhanTransfer
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem top_mem : (univ : Finset P)∈family := by
  apply mem_image.mpr
  refine ⟨∅,mem_biUnion.mpr ⟨(false,0),mem_univ _,?_⟩,by simp⟩
  simp [rows,legal]

theorem family_closed (A : Finset P) (ha : A∈family) (B : Finset P) (hb : B∈family) : A∪B∈family := by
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

theorem event_score (j i : P) (hi : i∈block j) : balance family (event j) i = localScore j i := by
  have c := complement_score (U:=univ) (F:=family) (fun A _ => subset_univ A)
    (subset_univ (event j)) (mem_univ i)
  rw [uncomplement,show univ \ event j=block j by
    unfold event;simp [sdiff_sdiff_eq_sdiff_union (subset_univ (block j))],exact_trace,score_table j i hi] at c
  exact c.symm

private theorem event_sum (f : Finset P → ℝ) :
    (∑ B∈(univ : Finset P).powersetCard 47, coefficient B*f B) = ∑ j:P,(wt j:ℝ)*f (event j) := by
  simp only [coefficient,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have memB : event j ∈ (univ : Finset P).powersetCard 47 := mem_powersetCard.mpr ⟨subset_univ _,layer j⟩
  rw [sum_eq_single (event j)]
  · simp
  · intro B _ ne
    simp [Ne.symm ne]
  · exact fun no => (no memB).elim

theorem exact_excess (i : P) :
    (∑ A∈family.filter (i∈·),∑ B∈(A.erase i).powersetCard 47,coefficient B) -
    (∑ A∈family.filter (i∉·),∑ B∈A.powersetCard 47,coefficient B) = if i.1 then -2 else -1 := by
  rw [point_excess (U:=univ) family (fun A _ => subset_univ A) 47 coefficient i,event_sum]
  have terms(j : P) : (wt j:ℝ)*(if i∈event j then 0 else (balance family (event j) i:ℝ)) =
      ((wt j*(if i∈block j then localScore j i else 0):ℤ):ℝ) := by
    by_cases h : i∈block j
    · simp only [event,mem_sdiff,mem_univ,true_and,h,not_true_eq_false,if_false,if_true,Int.cast_mul]
      rw [show balance family (univ \ block j) i = _ from event_score j i h]
    · simp [event,h]
  rw [sum_congr rfl (fun j _ => terms j),←Int.cast_sum,score_sum_fast]
  split <;> norm_num

theorem coefficient_nonneg (B : Finset P) : 0≤coefficient B := by
  apply sum_nonneg
  intro j _
  split
  · unfold wt;split <;> norm_num
  · rfl

theorem arbitrary_layer_counterexample : (∀ B,0 ≤ coefficient B) ∧
    ¬∃ i : P, (∑ A∈family.filter (i∉·),∑ B∈A.powersetCard 47,coefficient B) ≤
    ∑ A∈family.filter (i∈·),∑ B∈(A.erase i).powersetCard 47,coefficient B := by
  refine ⟨coefficient_nonneg,?_⟩
  rintro ⟨i,h⟩
  have e := exact_excess i
  split at e <;> linarith

end OMA.FiveObstruction52

namespace OMA.FiveObstruction52
open Finset OMA.PhanSupport
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def alternative : Finset P := univ \ {(false,0),(false,1),(false,2),(false,3),(false,4)}
private theorem alt_size : alternative.card=47 := by decide +kernel
private theorem alt_missing : ∀ j:P,event j≠alternative := by decide +kernel
private theorem seen : ∀ i:P,∃j:P,i∈event j := by decide +kernel

theorem not_product : ¬ ∃x:P→ℝ, ∀ B∈(univ:Finset P).powersetCard 47, coefficient B=∏i∈B,x i := by
  rintro ⟨x,hx⟩
  have nz (i:P) : x i≠0 := by
    obtain ⟨j,hj⟩ := seen i
    have pos : 0<coefficient (event j) := by
      have s := single_le_sum (s:=univ) (f:=fun k:P => if event k=event j then (wt k:ℝ) else 0)
        (fun k _ => by split <;> simp [wt,apply_ite]) (mem_univ j)
      simp only [if_true] at s
      exact lt_of_lt_of_le (by unfold wt;split <;> norm_num) s
    have e := hx (event j) (mem_powersetCard.mpr ⟨subset_univ _,layer j⟩)
    exact (prod_ne_zero_iff.mp (e ▸ pos).ne') i hj
  have z : coefficient alternative=0 := by
    simp [coefficient,alt_missing]
  have e := hx alternative (mem_powersetCard.mpr ⟨subset_univ _,alt_size⟩)
  exact (prod_ne_zero_iff.mpr fun i _ => nz i) (e.symm.trans z)

theorem coatom_iff (i:P) : (univ:Finset P).erase i∈family ↔ i.1=true := by
  have e : (univ : Finset P) \ ((univ : Finset P).erase i)={i} := by ext k;simp
  constructor
  · intro h
    have s : {i}∈allRows := uncomplement ▸ mem_image.mpr ⟨_,h,e⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp s
    have g := (mem_filter.mp hj).2.1 i (mem_singleton_self i)
    have eq := mem_singleton.mp g
    exact (congrArg Prod.fst eq).symm
  · intro hi
    have ok : ∀ j:P, j.1=true → ({j}:Finset P)∈rows (false,j.2) := by decide +kernel
    have s : {i}∈allRows := mem_biUnion.mpr ⟨_,mem_univ _,ok i hi⟩
    exact mem_image.mpr ⟨_,s,sdiff_singleton_eq_erase i univ⟩

noncomputable def difference (c : Finset P → ℝ) (i : P) : ℝ :=
    (∑ A∈family.filter (i∈·),∑ B∈(A.erase i).powersetCard 47,c B) -
    (∑ A∈family.filter (i∉·),∑ B∈A.powersetCard 47,c B)

private theorem shift (r : ℝ) (i : P) :
    difference (fun B => 1+r*coefficient B) i = difference (fun _ => 1) i+r*difference coefficient i := by
  unfold difference
  simp only [sum_add_distrib,←mul_sum]
  ring

theorem strictly_positive_counterexample : ∃c : Finset P→ℝ, (∀ B,0<c B) ∧ ∀i:P,difference c i<0 := by
  let r : ℝ := 1+∑ i:P, |difference (fun _=>1) i|
  have nonneg : 0≤∑ i:P, |difference (fun _=>1) i| := sum_nonneg fun i _ => abs_nonneg _
  have pos : 0<r := by dsimp [r];linarith
  refine ⟨fun B => 1+r*coefficient B,fun B => by have := mul_nonneg pos.le (coefficient_nonneg B);linarith,?_⟩
  intro i
  have le := single_le_sum (s:=univ) (f:=fun j:P => |difference (fun _=>1) j|)
      (fun j _ => abs_nonneg _) (mem_univ i)
  have lt : difference (fun _=>1) i < r := by dsimp [r];linarith [le_abs_self (difference (fun _=>1) i)]
  have e : difference coefficient i=if i.1 then -2 else -1 := exact_excess i
  rw [shift,e]
  split <;> linarith

end OMA.FiveObstruction52

#print axioms OMA.FiveObstruction52.family_closed
#print axioms OMA.FiveObstruction52.top_mem
#print axioms OMA.FiveObstruction52.coatom_iff
#print axioms OMA.FiveObstruction52.strictly_positive_counterexample
#print axioms OMA.FiveObstruction52.exact_excess
#print axioms OMA.FiveObstruction52.arbitrary_layer_counterexample
#print axioms OMA.FiveObstruction52.not_product
