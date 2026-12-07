import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum



import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max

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



namespace OMA.SevenSinks
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Cardinal costs for exchanging a member of the seven-point set with the forced point. -/
theorem local_bound (D : Finset (Finset α)) (W S : Finset α) (a b : α)
    (size : W.card=5) (sinks : S.card=7) (aW : a∈W) (aS : a∉S) (bS : b∈S)
    (empty : ∅∈D) (sing : ∀ j∈S,{j}∈D) (force : ∀X∈D,a∈X → b∈X) :
    (if b∈W then -((S \ W).card:ℤ) else ((S ∩ W).card:ℤ)) ≤ score (trace D W) a := by
  classical
  let L := trace D W
  let hi := L.filter (a∈·)
  let lo := L.filter (a∉·)
  have htot : hi.card + lo.card=L.card := card_filter_add_card_filter_not (fun A => a∈A)
  have sc : score L a = (lo.card:ℤ)-(hi.card:ℤ) := by
    change (L.card:ℤ)-2*(hi.card:ℤ)=_
    omega
  have ca : 1+(S∩W).card≤lo.card := by
    let N := (S∩W).image (fun j => ({j}:Finset α))
    have zero : (∅:Finset α)∉N := by simp [N]
    have inj : Function.Injective (fun j:α => ({j}:Finset α)) := by intro j k h;simpa using h
    have c : (insert ∅ N).card=1+(S∩W).card := by
      rw [card_insert_of_notMem zero,show N.card=(S∩W).card from card_image_of_injective _ inj,Nat.add_comm]
    rw [←c]
    apply card_le_card
    intro A h
    rcases mem_insert.mp h with rfl|h
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨empty,empty_subset _⟩,notMem_empty _⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨jS,jW⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨sing j jS,singleton_subset_iff.mpr jW⟩,
        fun eq => aS (mem_singleton.mp eq ▸ jS)⟩
  change _ ≤ score L a
  rw [sc]
  by_cases bw : b∈W
  · rw [if_pos bw]
    have ab : a≠b := fun eq => aS (eq ▸ bS)
    let K : Finset α := {a,b}
    have kW : K⊆W := insert_subset_iff.mpr ⟨aW,singleton_subset_iff.mpr bw⟩
    have tw : K.card=2 := by simp [K,ab]
    have kk (X) (hx : X∈hi) : K⊆X := by
      obtain ⟨hL,ax⟩ := mem_filter.mp hx
      have xD := (mem_filter.mp hL).1
      exact insert_subset_iff.mpr ⟨ax,singleton_subset_iff.mpr (force X xD ax)⟩
    have bound : hi.card≤((W\K).powerset).card := by
      apply card_le_card_of_injOn (fun X => X\K)
      · intro X hx
        exact mem_powerset.mpr (sdiff_subset_sdiff_left K ((mem_filter.mp (mem_filter.mp hx).1).2))
      · intro X hx Y hy eq
        change X\K=Y\K at eq
        rw [← union_sdiff_of_subset (kk X hx),← union_sdiff_of_subset (kk Y hy),eq]
    rw [card_powerset,card_sdiff_of_subset kW,size,tw] at bound
    have part := card_sdiff_add_card_inter S W
    omega
  · rw [if_neg bw]
    have zero : hi=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      obtain ⟨xl,ax⟩ := mem_filter.mp hx
      obtain ⟨xd,xw⟩ := mem_filter.mp xl
      exact bw (xw (force _ xd ax))
    rw [zero,card_empty,Nat.cast_zero,sub_zero]
    omega

end OMA.SevenSinks

namespace OMA.SevenSinks
open Finset
variable {α : Type*} [DecidableEq α]

theorem swap_mass (U : Finset α) (m : ℕ) (a b j : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀ k,0≤x k) (less : x j≤x b) :
    (∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B), ∏i∈B,x i) ≤
      ∑ B∈(U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B), ∏i∈B,x i := by
  classical
  by_cases same : j=b
  · subst j;simp
  let L := (U.powersetCard m).filter (fun B => a∉B ∧ j∈B ∧ b∉B)
  let R := (U.powersetCard m).filter (fun B => a∉B ∧ b∈B ∧ j∉B)
  let f (B : Finset α) := insert b (B.erase j)
  have props (B) (h : B∈L) : B⊆U ∧ B.card=m ∧ a∉B ∧ j∈B ∧ b∉B :=
    ⟨(mem_powersetCard.mp (mem_filter.mp h).1).1,(mem_powersetCard.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have recover (B) (h : B∈L) : insert j ((f B).erase b)=B := by
    obtain ⟨_,_,_,hj,hb⟩ := props _ h
    have hb' : b∉B.erase j := fun y => hb (mem_of_mem_erase y)
    simp [f,hb',hj]
  have inj : Set.InjOn f ↑L := by
    intro B hb C hc eq
    rw [←recover B hb,←recover C hc,eq]
  have sub : L.image f ⊆ R := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    obtain ⟨bu,bs,ba,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨bU,(erase_subset _ _).trans bu⟩,?_⟩,?_⟩
    · change (insert b (B.erase j)).card=m
      rw [card_insert_of_notMem hb',card_erase_of_mem bj]
      have := card_pos.mpr ⟨j,bj⟩;omega
    · exact ⟨fun ha => (mem_insert.mp ha).elim ab (fun y => ba (mem_of_mem_erase y)),mem_insert_self _ _,
        fun hj => (mem_insert.mp hj).elim same (notMem_erase j B)⟩
  have mono (B) (hB : B∈L) : (∏i∈B,x i) ≤ ∏i∈f B,x i := by
    obtain ⟨_,_,_,bj,bb⟩ := props _ hB
    have hb' : b∉B.erase j := fun y => bb (mem_of_mem_erase y)
    change (∏ i∈B,x i) ≤ ∏ i∈insert b (B.erase j),x i
    rw [prod_insert hb']
    calc _ = x j * ∏i∈B.erase j,x i := (mul_prod_erase B x bj).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right less (prod_nonneg (fun i _ => hx i))
  calc
    _ ≤ ∑ B∈L,∏i∈f B,x i := sum_le_sum mono
    _ = ∑ C∈L.image f,∏i∈C,x i := (sum_image (f:=fun C : Finset α => ∏ i∈C,x i) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun C _ _ => prod_nonneg (fun i _ => hx i))

theorem flow (U S : Finset α) (m : ℕ) (a b : α) (ab : a≠b) (bU : b∈U)
    (x : α→ℝ) (hx : ∀k,0≤x k) (great : ∀j∈S,x j≤x b) :
    0 ≤ ∑ B∈(U.powersetCard m).filter (a ∉ ·), (∏i∈B,x i)*
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
  classical
  let Q := (U.powersetCard m).filter (a∉·)
  let w (B : Finset α) := ∏ i∈B,x i
  let pos (j : α) (B : Finset α) : ℝ := if b∈B ∧ j∉B then w B else 0
  let neg (j : α) (B : Finset α) : ℝ := if j∈B ∧ b∉B then w B else 0
  have marg (j) (jS : j∈S) : (∑ B∈Q,neg j B) ≤ ∑ B∈Q,pos j B := by
    dsimp only [pos,neg]
    rw [← sum_filter,← sum_filter]
    simp only [Q,filter_filter]
    apply swap_mass U m a b j ab bU x hx (great j jS)
  have point (B : Finset α) : (∑ j∈S,(pos j B-neg j B))=
      w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) := by
    by_cases bB : b∈B
    · simp only [pos,neg,bB,true_and,not_true_eq_false,and_false,if_false,sub_zero,if_true]
      rw [←sum_filter]
      simp [mul_comm, filter_notMem_eq_sdiff]
    · simp only [pos,neg,bB,false_and,not_false_eq_true,and_true,if_false,zero_sub]
      rw [sum_neg_distrib,←sum_filter]
      simp [mul_comm,filter_mem_eq_inter]
  have all := sum_le_sum marg
  rw [sum_comm, sum_comm (s:=S)] at all
  change 0 ≤ ∑ B∈Q, w B*(if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ))
  simp_rw [← point]
  simp only [sum_sub_distrib]
  linarith

end OMA.SevenSinks


namespace OMA.SevenSinks
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type*} [DecidableEq α]

/-- Seven distinct present coatoms, each with a different forcing coordinate,
suffice for Phan's original product inequality in codimension five. The forcing
coordinates need not be pairwise distinct as a hypothesis. -/
theorem seven_coatoms (U : Finset α) (F : Finset (Finset α)) (hsub : ∀A∈F,A⊆U)
    (top : U∈F) (m : ℕ) (size : U.card=m+5) (S : Finset α) (sU : S⊆U)
    (seven : S.card=7) (coat : ∀b∈S,U.erase b∈F)
    (links : ∀b∈S,∃a∈U,a≠b ∧ ∀X∈F,a∉X → b∉X)
    (x : α→ℝ) (hx : ∀i,0≤x i) :
    ∃ k∈U, (∑ A∈F.filter (k∉·), ∑ B∈A.powersetCard m, ∏i∈B,x i) ≤
      ∑ A∈F.filter (k∈·), ∑ B∈(A.erase k).powersetCard m, ∏ i∈B,x i := by
  classical
  have ne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,bS,great⟩ := S.exists_max_image x ne
  obtain ⟨a,aU,ab,link⟩ := links b bS
  have bU := sU bS
  let D := complementFamily U F
  have sing (j) (jS : j∈S) : {j}∈D := by
    refine mem_image.mpr ⟨U.erase j,coat j jS,?_⟩
    ext i
    by_cases ij : i=j
    · subst i;simp [sU jS]
    · simp [ij]
  have force (X) (hX : X∈D) (ha : a∈X) : b∈X := by
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    exact mem_sdiff.mpr ⟨bU,link _ hY (mem_sdiff.mp ha).2⟩
  have aS : a∉S := fun ha => ab (mem_singleton.mp (force {a} (sing a ha) (mem_singleton_self a))).symm
  let w (B : Finset α) := ∏ i∈B,x i
  let Q := (U.powersetCard m).filter (a∉·)
  have est (B) (hB : B∈Q) :
      (if b∈B then ((S\B).card:ℝ) else -((S∩B).card:ℝ)) ≤ (balance F B a : ℝ) := by
    obtain ⟨hB,aB⟩ := mem_filter.mp hB
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hB
    have z : (U\B).card=5 := by rw [card_sdiff_of_subset sub,size,sz];omega
    have h := local_bound D (U\B) S a b z seven (mem_sdiff.mpr ⟨aU,aB⟩) aS bS
      (complement_empty top) sing force
    change _ ≤ score (trace (complementFamily U F) (U\B)) a at h
    rw [complement_score hsub sub aU] at h
    have l : S\(U\B)=S∩B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      constructor
      · rintro ⟨is,hn⟩
        exact ⟨is,by by_contra n;exact hn ⟨sU is,n⟩⟩
      · rintro ⟨is,ib⟩
        exact ⟨is,fun h => h.2 ib⟩
    have r : S∩(U\B)=S\B := by
      ext i
      simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sU h.1,h.2⟩⟩
    rw [l,r] at h
    by_cases bb : b∈B <;> simp [bU,bb] at h ⊢ <;> exact_mod_cast h
  refine ⟨a,aU,sub_nonneg.mp ?_⟩
  rw [point_excess F hsub m w a]
  have ft : ∑ B∈U.powersetCard m, w B*(if a∈B then 0 else (balance F B a:ℝ)) =
      ∑ B∈Q, w B*(balance F B a:ℝ) := by
    dsimp only [Q]
    rw [sum_filter]
    apply sum_congr rfl
    intro B _
    by_cases ha : a∈B <;> simp [ha]
  rw [ft]
  exact (flow U S m a b ab bU x hx great).trans
    (sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (est B hB) (prod_nonneg (fun i _ => hx i))))

end OMA.SevenSinks

namespace OMA.FiveObstruction52
open Finset OMA.PhanSupport
set_option maxRecDepth 30000 in
set_option maxHeartbeats 1500000 in
theorem all_products (x : P→ℝ) (hx : ∀i,0≤x i) :
    ∃ k : P, (∑ A∈family.filter (k∉·),∑ B∈A.powersetCard 47,∏i∈B,x i) ≤
      ∑ A∈family.filter (k∈·),∑ B∈(A.erase k).powersetCard 47,∏i∈B,x i := by
  let S : Finset P := {(true,0),(true,1),(true,2),(true,3),(true,4),(true,5),(true,6)}
  have ns : S.card=7 := by decide +kernel
  have flag : ∀ i∈S,i.1=true := by decide +kernel
  have links (b : P) (hb : b∈S) : ∃ a∈(univ : Finset P),a≠b ∧ ∀ X∈family, a∉X → b∉X := by
    obtain ⟨f,j⟩ := b
    have eq := flag (f,j) hb
    change f=true at eq
    subst f
    refine ⟨(false,j),mem_univ _,by simp,?_⟩
    intro X hX absent
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hX
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hY
    have legalY := (mem_filter.mp hi).2.1
    have ain : (false,j)∈Y := by
      by_contra no
      exact absent (mem_sdiff.mpr ⟨mem_univ _,no⟩)
    exact fun present => (mem_sdiff.mp present).2 (legalY (false,j) ain)
  obtain ⟨i,_,hi⟩ := OMA.SevenSinks.seven_coatoms univ family (fun _ _ => subset_univ _)
    top_mem 47 (by decide +kernel) S (subset_univ _) ns (fun b hb => (coatom_iff b).mpr (flag b hb))
    links x hx
  exact ⟨i,hi⟩
end OMA.FiveObstruction52

#print axioms OMA.FiveObstruction52.strictly_positive_counterexample
#print axioms OMA.SevenSinks.seven_coatoms
#print axioms OMA.FiveObstruction52.all_products
