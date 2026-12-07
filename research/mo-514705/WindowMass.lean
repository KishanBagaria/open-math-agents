import ProductWeights31
namespace OMA.PhanSidon
open Finset

def largeRows (j : P) (K : Finset P) : Finset (Finset P) :=
  (rows j).filter (fun A => 2≤A.card ∧ A⊆K)

def mass6 (A : Finset P) : ℤ := 6-2*(A.card:ℤ)

attribute [local instance 2000] Finset.decidableDforallFinset
set_option maxRecDepth 20000
set_option maxHeartbeats 0
/-- Every block admits only 64 intersections with a window. -/
theorem local_mass_table : ∀ j : P, ∀ K∈(block j).powerset,
    K.card≤5 → (if K.card=5 then -8 else 0 : ℤ) ≤ ∑ A∈largeRows j K,mass6 A := by
  decide +kernel

end OMA.PhanSidon

namespace OMA.PhanSidon
open Finset OMA.PhanSupport

private def baseRows (C : Finset P) : Finset (Finset P) := insert ∅ (C.image ({·}))

private theorem base_mem {A C : Finset P} : A∈baseRows C ↔ A⊆C ∧ A.card≤1 := by
  constructor
  · intro h;rcases mem_insert.mp h with e|m
    · subst A;simp
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp m;simp [hi]
  · rintro ⟨s,c⟩
    by_cases ne : A.Nonempty
    · have one : A.card=1 := by have := ne.card_pos;omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp one
      exact mem_insert_of_mem (mem_image.mpr ⟨i,s (mem_singleton_self _),rfl⟩)
    · exact mem_insert.mpr (Or.inl (not_nonempty_iff_eq_empty.mp ne))

private theorem base_mass (C : Finset P) (h : C.card=6) :
    (∑ A∈baseRows C,mass6 A)=30 := by
  have empty : (∅ : Finset P)∉C.image ({·}) := by simp
  have inj : Set.InjOn (fun i:P => ({i}:Finset P)) ↑C := by simp [Set.InjOn]
  rw [baseRows,sum_insert empty,sum_image inj]
  simp [mass6,h]

private theorem in_rows (j:P) {A : Finset P} (ha : A∈rows j) : A⊆block j := mem_powerset.mp (mem_filter.mp ha).1

private theorem always_base {C A : Finset P} (h : A∈baseRows C) : A∈trace allRows C := by
  obtain ⟨s,c⟩ := base_mem.mp h
  apply mem_filter.mpr;refine ⟨?_,s⟩
  by_cases ne : A.Nonempty
  · have one : A.card=1 := by have := ne.card_pos;omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp one
    apply mem_biUnion.mpr
    exact ⟨i,mem_univ _,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (by simp [block])),Or.inl c⟩⟩
  · have e := not_nonempty_iff_eq_empty.mp ne;subst A
    exact mem_biUnion.mpr ⟨0,mem_univ _,by simp [rows]⟩

private theorem big_eq (C : Finset P) : trace allRows C =
    baseRows C ∪ univ.biUnion (fun j:P => largeRows j (C∩block j)) := by
  ext A
  constructor
  · intro h
    obtain ⟨ha,s⟩ := mem_filter.mp h
    by_cases c : A.card≤1
    · exact mem_union_left _ (base_mem.mpr ⟨s,c⟩)
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,
        mem_filter.mpr ⟨hj,by omega,subset_inter s (in_rows j hj)⟩⟩)
  · intro h;rcases mem_union.mp h with ha|ha
    · exact always_base ha
    · obtain ⟨j,_,h⟩ := mem_biUnion.mp ha
      obtain ⟨hr,_,sub⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hr⟩,sub.trans inter_subset_left⟩

private theorem big_disjoint (C : Finset P) {i j : P} (ne : i≠j) :
    Disjoint (largeRows i (C∩block i)) (largeRows j (C∩block j)) := by
  apply disjoint_left.mpr
  intro A hi hj
  obtain ⟨hi,c,_⟩ := mem_filter.mp hi
  have hj := (mem_filter.mp hj).1
  have s := (card_le_card (subset_inter (in_rows i hi) (in_rows j hj))).trans (design i j ne)
  omega

private theorem mass_decomposition (C : Finset P) (size : C.card=6) :
    (∑ A∈trace allRows C,mass6 A)=30 + ∑j:P, ∑ A∈largeRows j (C∩block j),mass6 A := by
  rw [big_eq]
  have dis : Disjoint (baseRows C) (univ.biUnion (fun j:P => largeRows j (C∩block j))) := by
    apply disjoint_left.mpr
    intro A h₁ h₂;obtain ⟨j,_,hj⟩ := mem_biUnion.mp h₂
    have := (base_mem.mp h₁).2;have := (mem_filter.mp hj).2.1;omega
  rw [sum_union dis,base_mass C size,sum_biUnion]
  intro i _ j _ h;exact big_disjoint C h

private theorem distinct_heavy (C : Finset P) (size : C.card=6) {i j : P}
    (hi : 5≤(C∩block i).card) (hj : 5≤(C∩block j).card) : i=j := by
  by_contra ne
  have b : ((C∩block i)∩(C∩block j)).card≤1 :=
    (card_le_card (inter_subset_inter inter_subset_right inter_subset_right)).trans (design i j ne)
  have u : ((C∩block i)∪(C∩block j)).card≤6 :=
    (card_le_card (union_subset inter_subset_left inter_subset_left)).trans_eq size
  have e := card_union_add_card_inter (C∩block i) (C∩block j)
  omega

private theorem block_size : ∀ j:P,(block j).card=6 := by decide +kernel

theorem good_mass (C : Finset P) (good : C∈goodWindows) : 22 ≤ ∑ A∈trace allRows C,mass6 A := by
  obtain ⟨c,nb⟩ := mem_sdiff.mp good
  have size := (mem_powersetCard.mp c).2
  have bd (j:P) : (C∩block j).card≤5 := by
    have le := (card_le_card (inter_subset_left (s₁:=C) (s₂:=block j))).trans_eq size
    by_contra h
    have ss := eq_of_subset_of_card_le (inter_subset_left (s₁:=C) (s₂:=block j)) (by omega)
    have bj := block_size j
    have eq := eq_of_subset_of_card_le (show C⊆block j by rw [←ss];exact inter_subset_right) (by omega)
    exact nb (mem_image.mpr ⟨j,mem_univ _,eq.symm⟩)
  have point (j:P) := local_mass_table j (C∩block j) (mem_powerset.mpr inter_subset_right) (bd j)
  have small := sum_le_sum (s:=univ) (fun j _ => point j)
  have cnt : (univ.filter (fun j:P => (C∩block j).card=5)).card≤1 := by
    apply card_le_one.mpr;intro i hi j hj
    exact distinct_heavy C size (mem_filter.mp hi).2.ge (mem_filter.mp hj).2.ge
  rw [←sum_filter] at small
  simp only [sum_const,nsmul_eq_mul] at small
  rw [mass_decomposition C size]
  omega

private theorem score_sum (C : Finset P) (D : Finset (Finset P)) (sub : ∀ A∈D,A⊆C) :
    (∑ i ∈ C, score D i)=∑ A∈D, ((C.card:ℤ)-2*(A.card:ℤ)) := by
  have tc (i : P) : ((column D i).card:ℤ) =
      ∑ A∈D, (if i∈A then 1 else 0:ℤ) := by rw [←sum_filter];simp [column]
  have tr (A : Finset P) (hA : A∈D) : (∑ i∈C,(if i∈A then 1 else 0:ℤ)) = (A.card:ℤ) := by
    rw [←sum_filter]
    have eq : C.filter (·∈A)=A := by ext i;simp only [mem_filter];exact ⟨And.right,fun h => ⟨sub A hA h,h⟩⟩
    simp [eq]
  simp_rw [score,tc]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_comm]
  simp only [sum_const,nsmul_eq_mul];rw [mul_comm (C.card:ℤ)];congr 2;exact sum_congr rfl tr

theorem good_score_total {C : Finset P} (good : C∈goodWindows) : 22≤∑ i : P,windowScore C i := by
  have size := (mem_powersetCard.mp (mem_sdiff.mp good).1).2
  simp only [windowScore,←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [score_sum C (trace allRows C) (fun A h => (mem_filter.mp h).2),size]
  exact good_mass C good

theorem score_floor {C : Finset P} (size : C.card=6) (i : P) : -26 ≤ windowScore C i := by
  unfold windowScore
  split
  next hi =>
    let D := trace allRows C
    let S := column D i
    have cc : ((C.erase i).powerset).card=32 := by rw [card_powerset,card_erase_of_mem hi,size];decide
    have sub : S.image (fun A => Finset.erase A i)⊆(C.erase i).powerset := by
      apply image_subset_iff.mpr;intro A h
      exact mem_powerset.mpr (erase_subset_erase _ (mem_filter.mp (mem_filter.mp h).1).2)
    have inj : Set.InjOn (fun A : Finset P => A.erase i) ↑S := by
      intro A hA B hB e
      have := congrArg (insert i) e
      simpa [insert_erase (mem_filter.mp hA).2,insert_erase (mem_filter.mp hB).2] using this
    have upper := card_le_card sub;rw [card_image_of_injOn inj,cc] at upper
    have low_sub : baseRows (C.erase i)⊆D.filter (i∉·) := by
      intro A hA
      have ha := base_mem.mp hA
      exact mem_filter.mpr ⟨always_base (base_mem.mpr ⟨ha.1.trans (erase_subset _ _),ha.2⟩),
        fun h => notMem_erase _ _ (ha.1 h)⟩
    have injSing : Set.InjOn (fun j:P => ({j}:Finset P)) ↑(C.erase i) := by simp [Set.InjOn]
    have e0 : (∅ : Finset P)∉(C.erase i).image ({·}) := by simp
    have low := card_le_card low_sub
    rw [baseRows,card_insert_of_notMem e0,card_image_of_injOn injSing,card_erase_of_mem hi,size] at low
    have tot : S.card+(D.filter (i∉·)).card=D.card := card_filter_add_card_filter_not (s:=D) (i∈·)
    change -26 ≤ (D.card:ℤ)-2*(S.card:ℤ)
    omega
  next => decide

end OMA.PhanSidon

#print axioms OMA.PhanSidon.good_score_total
#print axioms OMA.PhanSidon.score_floor
