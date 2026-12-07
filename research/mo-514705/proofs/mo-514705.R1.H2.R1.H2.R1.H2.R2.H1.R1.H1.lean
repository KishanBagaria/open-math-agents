import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Max

/-!
# Two missing coatoms at codimension five

Choose one forced partner for each missing coatom, in the intersection-closed
complement family. The two directed edges give a cycle, chain, common sink, or
two disjoint edges. For each shape, a fixed positive coordinate weight vector
works uniformly on the five-point windows. We map the marked coordinates in
each window to an initial segment in their original order, so there are only
4+8+8+16 local cases. Each displayed local inequality is a linear consequence
of the membership bounds and the weighted set-intersection inequalities.
The last step specializes arbitrary nonnegative coefficients to Phan's products.
-/

namespace OMA.PhanSupport
open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]
def column (D : Finset (Finset α)) (i : α) := D.filter (i ∈ ·)
def trace (D : Finset (Finset α)) (C : Finset α) := D.filter (· ⊆ C)
def score (D : Finset (Finset α)) (i : α) : ℤ := (D.card : ℤ) - 2 *((column D i).card : ℤ)
def complementFamily (U : Finset α) (F : Finset (Finset α)) := F.image (fun A => U \ A)
theorem score_map (f : α ↪ β) (D : Finset (Finset α)) (i : α) :
    score (D.map (mapEmbedding f).toEmbedding) (f i) = score D i :=
  OMA.FiveTransport.score_map f D i
theorem score_as_sum (D : Finset (Finset α)) (i : α) :
    score D i = ∑ T∈D, (if i∈T then (-1:ℤ) else 1) := OMA.FiveTransport.score_as_sum D i
theorem complement_empty {U : Finset α} {F : Finset (Finset α)} (hU : U∈F) :
    ∅∈complementFamily U F := OMA.FiveTransport.complement_empty hU
theorem complement_closed {U : Finset α} {F : Finset (Finset α)}
    (union : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∀ A∈complementFamily U F, ∀ B∈complementFamily U F, A∩B∈complementFamily U F :=
  OMA.FiveTransport.complement_closed union
end OMA.PhanSupport

namespace OMA.PhanTransfer
open Finset OMA.PhanSupport
variable {α : Type} [DecidableEq α]
def balance (F : Finset (Finset α)) (B : Finset α) (k : α) : ℤ :=
  ((F.filter (B ⊆ ·)).card : ℤ) - 2*((F.filter (fun A => B ⊆ A ∧ k ∉ A)).card : ℤ)
theorem complement_score {U B : Finset α} {F : Finset (Finset α)} {i : α}
    (hsub : ∀ A∈F, A⊆U) (hB : B⊆U) (hi : i∈U) :
    score (trace (complementFamily U F) (U \ B)) i = balance F B i :=
  OMA.FiveTransport.complement_score hsub hB hi
end OMA.PhanTransfer

namespace OMA.TwoPartner
open Finset
def pos {k : ℕ} (M : Finset (Fin k)) (j : Fin k) : ℕ :=
  if j∈M then (M.filter (·<j)).card else 5
def wt {k : ℕ} (w : Fin k→ℤ) (w₀ : ℤ) (M : Finset (Fin k)) (i : Fin 5) : ℤ :=
  w₀ + ∑ j : Fin k, if pos M j=i.val then w j - w₀ else 0
def Local {k : ℕ} (s t : Fin 2 → Fin k) (w : Fin k→ℤ) (w₀ : ℤ) : Prop :=
  ∀ (M : Finset (Fin k)) (D : Finset (Finset (Fin 5))), ∅∈D →
    (∀ i:Fin 5, (∀ l : Fin 2, pos M (s l) ≠ i.val) → {i}∈D) →
    (∀ X∈D,∀Y∈D,X∩Y∈D) →
    (∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos M (s l)=i.val → i∈X → ∃ j∈X,pos M (t l)=j.val) →
    0 ≤ ∑ X∈D, ∑ i : Fin 5, wt w w₀ M i*(if i∈X then -1 else 1)
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset OMA.PhanSupport OMA.PhanTransfer
variable {α : Type} [DecidableEq α] {k : ℕ}

/-- Extend the prescribed ordering of the marks in a window to a labelling of all five points. -/
theorem marked_labels (P : Fin k → α) (injective : Function.Injective P)
    (C : Finset α) (size : C.card=5) :
    let M := univ.filter (fun j => P j∈C)
    ∃ f : Fin 5 ↪ α, univ.map f=C ∧ ∀ j i, pos M j=i.val ↔ P j=f i := by
  classical
  let M := univ.filter (fun j => P j∈C)
  have mem (j) : j∈M ↔ P j∈C := by simp [M]
  have count : M.card ≤ 5 := by
    rw [← card_image_of_injective M injective,← size]
    exact card_le_card (fun _ h => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (mem _).mp hj)
  have lower (j : M) : (M.filter (·<j.val)).card < M.card :=
    card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨j,j.property,by simp⟩)
  let rank (j : M) : Fin 5 := ⟨(M.filter (·<j.val)).card,lt_of_lt_of_le (lower j) count⟩
  have mono : StrictMono rank := by
    intro i j ij
    change i.val < j.val at ij
    change (M.filter (fun x : Fin k => x < i.val)).card < (M.filter (fun x : Fin k => x < j.val)).card
    apply card_lt_card
    apply (ssubset_iff_of_subset (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      lt_trans (mem_filter.mp hx).2 ij⟩)).mpr
    exact ⟨i,mem_filter.mpr ⟨i.property,ij⟩,by simp⟩
  let e : Fin 5 ≃ C := Fintype.equivOfCardEq (by simp [size])
  let g (j : M) : Fin 5 := e.symm ⟨P j,(mem _).mp j.property⟩
  have ginj : Function.Injective g := fun i j eq => Subtype.ext (injective
    (congrArg Subtype.val (e.symm.injective eq)))
  obtain ⟨perm,exts⟩ := Equiv.Perm.exists_extending_pair rank g mono.injective ginj
  let f : Fin 5 ↪ α := (perm.trans e).toEmbedding.trans (Function.Embedding.subtype _)
  have ran : univ.map f=C := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,_,rfl⟩ := mem_map.mp hv
      exact (e (perm i)).property
    · intro hv
      obtain ⟨i,hi⟩ := (perm.trans e).surjective ⟨v,hv⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  refine ⟨f,ran,fun j i => ?_⟩
  change pos M j=i.val ↔ P j=f i
  by_cases hj : j∈M
  · let y : M := ⟨j,hj⟩
    have eq : f (rank y) = P j := by
      change (e (perm (rank y))).val = P j
      rw [exts]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    rw [←eq, f.injective.eq_iff,Fin.ext_iff]
    simp [pos,hj,rank,y]
  · have notIn : P j∉C := fun h => hj ((mem _).mpr h)
    have fin : f i∈C := ran ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have ne : P j≠f i := fun eq => notIn (eq ▸ fin)
    simp [pos,hj,ne,ne_of_gt i.isLt]

/-- Translate a trace by a *prescribed* labelling of its window. -/
private theorem labeled_rows (D : Finset (Finset α)) (C : Finset α)
    (f : Fin 5 ↪ α) (ran : univ.map f=C) :
    ∃ L : Finset (Finset (Fin 5)),
      L.map (mapEmbedding f).toEmbedding=trace D C ∧ ∀ X, X∈L ↔ X.map f∈D := by
  let L := (univ : Finset (Fin 5)).powerset.filter (fun A => A.map f∈D)
  have lm (A) : A∈L ↔ A.map f∈D := by simp [L]
  refine ⟨L,?_,lm⟩
  ext A
  constructor
  · intro h
    obtain ⟨X,hX,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨(lm _).mp hX,(map_subset_map.mpr (subset_univ X)).trans_eq ran⟩
  · intro h
    obtain ⟨hD,hC⟩ := mem_filter.mp h
    let X := univ.filter (fun i => f i∈A)
    have eq : X.map f = A := by
      ext a
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro ha
        obtain ⟨i,_,rfl⟩ := mem_map.mp (ran ▸ hC ha)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    exact mem_map.mpr ⟨X,(lm _).mpr (eq ▸ hD),eq⟩

def ambientWeight (P : Fin k→α) (w : Fin k→ℤ) (w₀ : ℤ) (x : α) : ℤ :=
  w₀ + ∑ j : Fin k, if P j=x then w j-w₀ else 0

theorem ambientWeight_positive (P : Fin k→α) (inj : Function.Injective P)
    (w : Fin k→ℤ) (w₀ : ℤ) (hw : ∀ j,0<w j) (h₀ : 0<w₀) (x : α) :
    0 < ambientWeight P w w₀ x := by
  classical
  by_cases active : ∃ j,P j=x
  · obtain ⟨j,rfl⟩ := active
    simp only [ambientWeight,inj.eq_iff,Finset.sum_ite_eq',
      mem_univ,if_true]
    simpa only [add_sub_cancel] using hw j
  · have absent : ∀ j,P j≠x := fun j hj => active ⟨j,hj⟩
    simpa [ambientWeight,absent] using h₀

theorem local_to_fiber (s t : Fin 2→Fin k) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (D : Finset (Finset α)) (U C : Finset α) (hCU : C⊆U) (size : C.card=5)
    (bot : ∅∈D) (sing : ∀ i∈U, (∀ l, P (s l)≠i) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (forces : ∀ X∈D,∀ l,P (s l)∈X → P (t l)∈X) :
    0 ≤ ∑ i∈C, ambientWeight P w w₀ i * score (trace D C) i := by
  classical
  let M := univ.filter (fun j => P j∈C)
  obtain ⟨f,ran,labels⟩ := marked_labels P inj C size
  change ∀ j i, pos M j=i.val ↔ P j=f i at labels
  obtain ⟨L,same,rows⟩ := labeled_rows D C f ran
  have imageIn (i) : f i∈C := ran ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have empty : ∅∈L := (rows _).mpr (by simpa using bot)
  have one (i) (hi : ∀ l,pos M (s l) ≠ i.val) : {i} ∈ L := by
    apply (rows _).mpr
    rw [map_singleton]
    exact sing _ (hCU (imageIn i)) (fun l h => hi l ((labels _ _).mpr h))
  have meet (X) (hX : X∈L) (Y) (hY : Y∈L) : X∩Y∈L := by
    apply (rows _).mpr
    rw [map_inter]
    exact closed _ ((rows _).mp hX) _ ((rows _).mp hY)
  have push (X) (hX : X∈L) (l) (i : Fin 5) (hit : pos M (s l)=i.val)
      (hi : i∈X) : ∃ j∈X,pos M (t l)=j.val := by
    have inside : P (s l)∈X.map f := mem_map.mpr ⟨i,hi,((labels _ _).mp hit).symm⟩
    obtain ⟨j,hj,eq⟩ := mem_map.mp (forces _ ((rows _).mp hX) l inside)
    exact ⟨j,hj,(labels _ _).mpr eq.symm⟩
  have bound := good M L empty one meet push
  have weights (i : Fin 5) : wt w w₀ M i=ambientWeight P w w₀ (f i) := by
    simp [wt,ambientWeight,labels]
  rw [sum_comm] at bound
  rw [←same,←ran,sum_map]
  simp only [score_map]
  simpa only [weights,score_as_sum,mul_sum] using bound

theorem marked_weights (s t : Fin 2→Fin k) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (sub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5) (marks : ∀ j,P j∈U)
    (others : ∀ i∈U,(∀ l,P (s l)≠i) → U.erase i∈F)
    (rel : ∀ X∈F,∀ l,P (s l)∉X → P (t l)∉X) :
    ∀B∈U.powersetCard m, 0≤∑i∈U \ B, ambientWeight P w w₀ i * balance F B i := by
  let D := complementFamily U F
  have single (i) (hi : i∈U) (hn : ∀ l, P (s l)≠i) : {i} ∈ D := by
    apply mem_image.mpr
    refine ⟨U.erase i,others i hi hn,?_⟩
    ext x
    by_cases h : x=i
    · subst x; simp [hi]
    · simp [h]
  have push (X) (hx : X ∈ D) (l) (source : P (s l)∈X) : P (t l)∈X := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨marks _,rel A ha l (mem_sdiff.mp source).2⟩
  intro B hB
  obtain ⟨bSub,bSize⟩ := mem_powersetCard.mp hB
  have five : (U \ B).card=5 := by rw [card_sdiff_of_subset bSub,size,bSize]; omega
  have hs := local_to_fiber s t w w₀ good P inj D U (U \ B) sdiff_subset five
    (complement_empty hU) single (complement_closed union) push
  apply hs.trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℤ => ambientWeight P w w₀ i*z)
    (complement_score sub bSub (mem_sdiff.mp hi).1)

theorem marked_coordinate (s t : Fin 2→Fin k) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (hw : ∀ j,0<w j) (h₀ : 0<w₀)
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (sub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5) (marks : ∀ j,P j∈U)
    (others : ∀ i∈U,(∀ l,P (s l)≠i) → U.erase i∈F)
    (rel : ∀ X∈F,∀ l,P (s l)∉X → P (t l)∉X)
    (c : Finset α→ℝ) (hc : ∀ B, 0≤c B) :
    ∃ i∈U, (∑ A∈F.filter (i ∉ ·), ∑ B∈A.powersetCard m, c B) ≤
      ∑ A∈F.filter (i ∈ ·), ∑ B∈(A.erase i).powersetCard m, c B := by
  let W (i : α) := (ambientWeight P w w₀ i).toNat
  have pos (i : α) : 0 < ambientWeight P w w₀ i :=
    ambientWeight_positive P inj w w₀ hw h₀ i
  apply OMA.FiveTransport.weighted_transfer (card_pos.mp (by omega)) F sub m W
    (fun i _ => by dsimp [W]; have h := pos i; omega) _ c hc
  intro B hB
  change 0 ≤ ∑ i∈U \ B, (W i : ℤ)*balance F B i
  simpa only [W,Int.toNat_of_nonneg (pos _).le] using
    marked_weights s t w w₀ good P inj U F hU sub union m size marks others rel B hB

end OMA.TwoPartner

namespace OMA.FivePartner
open Finset

def mask (s : ℕ) : Finset (Fin 5) := univ.filter (fun i => s.testBit i.val)
def v (D : Finset (Finset (Fin 5))) (s : ℕ) : ℤ := if mask s∈D then 1 else 0
theorem vlo (D : Finset (Finset (Fin 5))) (s : ℕ) : 0 ≤ v D s := by unfold v; split <;> decide
theorem vhi (D : Finset (Finset (Fin 5))) (s : ℕ) : v D s ≤ 1 := by unfold v; split <;> decide
theorem vbot (D : Finset (Finset (Fin 5))) (bot : ∅∈D) : 1 ≤ v D 0 := by
  simp [v,show mask 0=∅ by decide,bot]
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
end OMA.FivePartner

namespace OMA.TwoPartner
open Finset OMA.FivePartner
def selector {k : ℕ} (r : ℕ) : Finset (Fin k) := univ.filter (fun j => r.testBit j.val)
def cf {k : ℕ} (w : Fin k→ℤ) (w₀ : ℤ) (M : Finset (Fin k)) (s : ℕ) : ℤ :=
  ∑ i : Fin 5, wt w w₀ M i*(if i∈mask s then -1 else 1)
theorem expand2 {k : ℕ} (D : Finset (Finset (Fin 5))) (w : Fin k→ℤ) (w₀ : ℤ) (M : Finset (Fin k)) :
    (∑ X∈D,∑ i : Fin 5, wt w w₀ M i*(if i∈X then -1 else 1)) =
      ∑ s∈range 32, cf w w₀ M s*v D s := by
  have bij : ∀ s∈range 32, ∀ t∈range 32, mask s=mask t → s=t := by decide +kernel
  have total : (range 32).image mask = (univ : Finset (Finset (Fin 5))) := by decide +kernel
  let f (T : Finset (Fin 5)) := ∑ i : Fin 5, wt w w₀ M i*(if i∈T then -1 else 1)
  change (∑ T∈D, f T) = _
  calc _ = ∑ T : Finset (Fin 5), if T∈D then f T else 0 := by rw [← sum_filter];simp
       _ = ∑ s∈range 32, if mask s∈D then f (mask s) else 0 := by
          rw [←total,sum_image (fun s hs t ht he => bij s hs t ht he)]
       _ = _ := sum_congr rfl fun s _ => by by_cases h : mask s∈D <;> simp [h,v,f,cf]
theorem one2 {k : ℕ} (D : Finset (Finset (Fin 5))) (M : Finset (Fin k)) (s : Fin 2 → Fin k)
    (sing : ∀ i:Fin 5, (∀l : Fin 2, pos M (s l)≠i.val) → {i}∈D)
    (i : Fin 5) (hi : ∀l : Fin 2, pos M (s l)≠i.val) : 1≤v D (2^i.val) := by
  have eq : ∀ j : Fin 5, mask (2^j.val)={j} := by decide +kernel
  simp [v,eq,sing i hi]
theorem zero2 {k : ℕ} (D : Finset (Finset (Fin 5))) (M : Finset (Fin k)) (s t : Fin 2→Fin k)
    (forces : ∀X∈D,∀l : Fin 2,∀i : Fin 5,pos M (s l)=i.val → i∈X → ∃j∈X,pos M (t l)=j.val)
    (x : ℕ) (absent : ∃ l:Fin 2, ∃ i : Fin 5, pos M (s l)=i.val ∧ i∈mask x ∧ ∀j∈mask x,pos M (t l)≠j.val) :
    v D x ≤ 0 := by
  obtain ⟨l,i,hi,hm,hn⟩ := absent
  have h : mask x∉D := by
    intro hc
    obtain ⟨j,hj,e⟩ := forces _ hc l i hi hm
    exact hn j hj e
  simp [v,h]
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset OMA.FivePartner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem twins0 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 2 0) ((![0, 1] : Fin 2 → Fin 2) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 2 0) ((![0, 1] : Fin 2 → Fin 2) l)=i.val → i∈X → ∃j∈X,pos (@selector 2 0) ((![1, 0] : Fin 2 → Fin 2) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 0) s*v D s := by
  let W : List ℤ := [10, 6, 6, 2, 6, 2, 2, -2, 6, 2, 2, -2, 2, -2, -2, -6, 6, 2, 2, -2, 2, -2, -2, -6, 2, -2, -2, -6, -2, -6, -6, -10]
  have co : ∀ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 0) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (10:ℤ)*v D 0 + (6:ℤ)*v D 1 + (6:ℤ)*v D 2 + (2:ℤ)*v D 3 + (6:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (6:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-6:ℤ)*v D 15 + (6:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-6:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-6:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-6:ℤ)*v D 29 + (-6:ℤ)*v D 30 + (-10:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 2 0) (![0, 1] : Fin 2 → Fin 2) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 2 0) (![0, 1] : Fin 2 → Fin 2) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 2 0) (![0, 1] : Fin 2 → Fin 2) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 2 0) (![0, 1] : Fin 2 → Fin 2) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 2 0) (![0, 1] : Fin 2 → Fin 2) sing 4 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem twins1 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 2 1) ((![0, 1] : Fin 2 → Fin 2) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 2 1) ((![0, 1] : Fin 2 → Fin 2) l)=i.val → i∈X → ∃j∈X,pos (@selector 2 1) ((![1, 0] : Fin 2 → Fin 2) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 1) s*v D s := by
  let W : List ℤ := [9, 7, 5, 3, 5, 3, 1, -1, 5, 3, 1, -1, 1, -1, -3, -5, 5, 3, 1, -1, 1, -1, -3, -5, 1, -1, -3, -5, -3, -5, -7, -9]
  have co : ∀ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 1) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (9:ℤ)*v D 0 + (7:ℤ)*v D 1 + (5:ℤ)*v D 2 + (3:ℤ)*v D 3 + (5:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (5:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-5:ℤ)*v D 15 + (5:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-5:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-5:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-5:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-9:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 2 1) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem twins2 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 2 2) ((![0, 1] : Fin 2 → Fin 2) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 2 2) ((![0, 1] : Fin 2 → Fin 2) l)=i.val → i∈X → ∃j∈X,pos (@selector 2 2) ((![1, 0] : Fin 2 → Fin 2) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 2) s*v D s := by
  let W : List ℤ := [9, 7, 5, 3, 5, 3, 1, -1, 5, 3, 1, -1, 1, -1, -3, -5, 5, 3, 1, -1, 1, -1, -3, -5, 1, -1, -3, -5, -3, -5, -7, -9]
  have co : ∀ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 2) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (9:ℤ)*v D 0 + (7:ℤ)*v D 1 + (5:ℤ)*v D 2 + (3:ℤ)*v D 3 + (5:ℤ)*v D 4 + (3:ℤ)*v D 5 + (1:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (5:ℤ)*v D 8 + (3:ℤ)*v D 9 + (1:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-1:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-5:ℤ)*v D 15 + (5:ℤ)*v D 16 + (3:ℤ)*v D 17 + (1:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-1:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-5:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-1:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-5:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-5:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-9:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 2 2) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no1_13, hi14, no1_15, yes16, lo17, lo18, no1_19, lo20, no1_21, hi22, no1_23, lo24, no1_25, hi26, no1_27, hi28, no1_29, hi30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem twins3 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 2 3) ((![0, 1] : Fin 2 → Fin 2) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 2 3) ((![0, 1] : Fin 2 → Fin 2) l)=i.val → i∈X → ∃j∈X,pos (@selector 2 3) ((![1, 0] : Fin 2 → Fin 2) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 3) s*v D s := by
  let W : List ℤ := [8, 6, 6, 4, 4, 2, 2, 0, 4, 2, 2, 0, 0, -2, -2, -4, 4, 2, 2, 0, 0, -2, -2, -4, 0, -2, -2, -4, -4, -6, -6, -8]
  have co : ∀ s∈range 32, cf (![1, 1] : Fin 2 → ℤ) 2 (@selector 2 3) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (8:ℤ)*v D 0 + (6:ℤ)*v D 1 + (6:ℤ)*v D 2 + (4:ℤ)*v D 3 + (4:ℤ)*v D 4 + (2:ℤ)*v D 5 + (2:ℤ)*v D 6 + (0:ℤ)*v D 7 + (4:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (0:ℤ)*v D 11 + (0:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-4:ℤ)*v D 15 + (4:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (0:ℤ)*v D 19 + (0:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-4:ℤ)*v D 23 + (0:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-4:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-6:ℤ)*v D 29 + (-6:ℤ)*v D 30 + (-8:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 13 (by decide +kernel)
  have no1_14 : v D 14 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 14 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 21 (by decide +kernel)
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 22 (by decide +kernel)
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 26 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 29 (by decide +kernel)
  have no1_30 : v D 30 ≤ 0 := zero2 D (@selector 2 3) (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) forces 30 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  linarith only [yes0, lo1, lo2, yes4, lo5, lo6, yes8, lo9, lo10, no0_13, no1_14, yes16, lo17, lo18, no0_21, no1_22, no0_25, no1_26, hi28, no0_29, no1_30, hi31, cl23_15, cl27_7]

theorem twins_local : Local (![0, 1] : Fin 2 → Fin 2) (![1, 0] : Fin 2 → Fin 2) (![1, 1] : Fin 2 → ℤ) 2 := by
  intro M D bot sing closed forces
  have allM : ∀ X : Finset (Fin 2), ∃ r ∈ range 4, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  rw [expand2 D]
  have hn := mem_range.mp hr
  interval_cases r
  · exact twins0 D bot sing closed forces
  · exact twins1 D bot sing closed forces
  · exact twins2 D bot sing closed forces
  · exact twins3 D bot sing closed forces
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset OMA.FivePartner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain0 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 0) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 0) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 0) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 0) s*v D s := by
  let W : List ℤ := [15, 9, 9, 3, 9, 3, 3, -3, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 3, -3, -3, -9, -3, -9, -9, -15]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 0) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain1 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 1) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 1) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 1) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 1) s*v D s := by
  let W : List ℤ := [15, 9, 9, 3, 9, 3, 3, -3, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 3, -3, -3, -9, -3, -9, -9, -15]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 1) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain2 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 2) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 2) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 2) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 2) s*v D s := by
  let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 2) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no1_13, hi14, no1_15, yes16, lo17, lo18, no1_19, lo20, no1_21, hi22, no1_23, lo24, no1_25, hi26, no1_27, hi28, no1_29, hi30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain3 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 3) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 3) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 3) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 3) s*v D s := by
  let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 3) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have no1_14 : v D 14 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 14 (by decide +kernel)
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 22 (by decide +kernel)
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 26 (by decide +kernel)
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have no1_30 : v D 30 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 30 (by decide +kernel)
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no0_13, no1_14, no1_15, yes16, lo17, lo18, no1_19, lo20, no0_21, no1_22, no1_23, lo24, no0_25, no1_26, no1_27, hi28, no0_29, no1_30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain4 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 4) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 4) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 4) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 4) s*v D s := by
  let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 4) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl28_22 : v D 28 + v D 22 ≤ 1 + v D 20 := vmeet D closed 28 22
  have cl28_26 : v D 28 + v D 26 ≤ 1 + v D 24 := vmeet D closed 28 26
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi30, hi31, cl19_15, cl22_15, cl23_13, cl23_15, cl25_23, cl26_23, cl27_7, cl27_14, cl27_15, cl27_21, cl28_22, cl28_26, cl29_7, cl29_11, cl29_14]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain5 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 5) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 5) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 5) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 5) s*v D s := by
  let W : List ℤ := [14, 8, 10, 4, 8, 2, 4, -2, 8, 2, 4, -2, 2, -4, -2, -8, 8, 2, 4, -2, 2, -4, -2, -8, 2, -4, -2, -8, -4, -10, -8, -14]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 5) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain6 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 6) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 6) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 6) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 6) s*v D s := by
  let W : List ℤ := [13, 9, 9, 5, 7, 3, 3, -1, 7, 3, 3, -1, 1, -3, -3, -7, 7, 3, 3, -1, 1, -3, -3, -7, 1, -3, -3, -7, -5, -9, -9, -13]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 6) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (5:ℤ)*v D 3 + (7:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-1:ℤ)*v D 11 + (1:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-1:ℤ)*v D 19 + (1:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-7:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  linarith only [yes0, lo1, yes2, yes4, lo5, yes8, lo9, no1_13, yes16, lo17, no1_21, no1_25, hi28, no1_29, hi30, hi31, cl19_15, cl22_15, cl23_11, cl23_15, cl26_23, cl27_7, cl27_14, cl28_15, cl28_23, cl28_27]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem chain7 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 7) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 7) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 7) ((![1, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 7) s*v D s := by
  let W : List ℤ := [13, 7, 9, 3, 9, 3, 5, -1, 7, 1, 3, -3, 3, -3, -1, -7, 7, 1, 3, -3, 3, -3, -1, -7, 1, -5, -3, -9, -3, -9, -7, -13]
  have co : ∀ s∈range 32, cf (![3, 2, 2] : Fin 3 → ℤ) 3 (@selector 3 7) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (13:ℤ)*v D 0 + (7:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-1:ℤ)*v D 7 + (7:ℤ)*v D 8 + (1:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-7:ℤ)*v D 15 + (7:ℤ)*v D 16 + (1:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-7:ℤ)*v D 23 + (1:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-13:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 26 (by decide +kernel)
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_7 : v D 14 + v D 7 ≤ 1 + v D 6 := vmeet D closed 14 7
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, yes8, lo9, lo10, no1_11, no0_13, hi15, yes16, lo17, lo18, no1_19, lo20, no0_21, hi23, lo24, no0_25, no1_26, no1_27, no0_29, hi30, hi31, cl14_7, cl22_15, cl28_15]

theorem chain_local : Local (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) (![3, 2, 2] : Fin 3 → ℤ) 3 := by
  intro M D bot sing closed forces
  have allM : ∀ X : Finset (Fin 3), ∃ r ∈ range 8, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  rw [expand2 D]
  have hn := mem_range.mp hr
  interval_cases r
  · exact chain0 D bot sing closed forces
  · exact chain1 D bot sing closed forces
  · exact chain2 D bot sing closed forces
  · exact chain3 D bot sing closed forces
  · exact chain4 D bot sing closed forces
  · exact chain5 D bot sing closed forces
  · exact chain6 D bot sing closed forces
  · exact chain7 D bot sing closed forces
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset OMA.FivePartner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common0 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 0) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 0) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 0) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 0) s*v D s := by
  let W : List ℤ := [15, 9, 9, 3, 9, 3, 3, -3, 9, 3, 3, -3, 3, -3, -3, -9, 9, 3, 3, -3, 3, -3, -3, -9, 3, -3, -3, -9, -3, -9, -9, -15]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 0) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 0) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common1 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 1) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 1) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 1) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 1) s*v D s := by
  let W : List ℤ := [16, 8, 10, 2, 10, 2, 4, -4, 10, 2, 4, -4, 4, -4, -2, -10, 10, 2, 4, -4, 4, -4, -2, -10, 4, -4, -2, -10, -2, -10, -8, -16]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 1) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (16:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-16:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 3 1) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common2 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 2) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 2) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 2) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 2) s*v D s := by
  let W : List ℤ := [16, 8, 10, 2, 10, 2, 4, -4, 10, 2, 4, -4, 4, -4, -2, -10, 10, 2, 4, -4, 4, -4, -2, -10, 4, -4, -2, -10, -2, -10, -8, -16]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 2) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (16:ℤ)*v D 0 + (8:ℤ)*v D 1 + (10:ℤ)*v D 2 + (2:ℤ)*v D 3 + (10:ℤ)*v D 4 + (2:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (2:ℤ)*v D 9 + (4:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (2:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-4:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-2:ℤ)*v D 26 + (-10:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-10:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-16:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 3 2) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no1_13, hi14, no1_15, yes16, lo17, lo18, no1_19, lo20, no1_21, hi22, no1_23, lo24, no1_25, hi26, no1_27, hi28, no1_29, hi30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common3 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 3) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 3) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 3) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 3) s*v D s := by
  let W : List ℤ := [17, 9, 9, 1, 11, 3, 3, -5, 11, 3, 3, -5, 5, -3, -3, -11, 11, 3, 3, -5, 5, -3, -3, -11, 5, -3, -3, -11, -1, -9, -9, -17]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 3) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (17:ℤ)*v D 0 + (9:ℤ)*v D 1 + (9:ℤ)*v D 2 + (1:ℤ)*v D 3 + (11:ℤ)*v D 4 + (3:ℤ)*v D 5 + (3:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (11:ℤ)*v D 8 + (3:ℤ)*v D 9 + (3:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-3:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-11:ℤ)*v D 15 + (11:ℤ)*v D 16 + (3:ℤ)*v D 17 + (3:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-3:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-11:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-3:ℤ)*v D 25 + (-3:ℤ)*v D 26 + (-11:ℤ)*v D 27 + (-1:ℤ)*v D 28 + (-9:ℤ)*v D 29 + (-9:ℤ)*v D 30 + (-17:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have no1_14 : v D 14 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 14 (by decide +kernel)
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 22 (by decide +kernel)
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 26 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have no1_30 : v D 30 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 30 (by decide +kernel)
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 3 3) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, no1_14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, no1_22, no0_23, lo24, no0_25, no1_26, no0_27, hi28, no0_29, no1_30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common4 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 4) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 4) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 4) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 4) s*v D s := by
  let W : List ℤ := [14, 10, 8, 4, 8, 4, 2, -2, 8, 4, 2, -2, 2, -2, -4, -8, 8, 4, 2, -2, 2, -2, -4, -8, 2, -2, -4, -8, -4, -8, -10, -14]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 4) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (14:ℤ)*v D 0 + (10:ℤ)*v D 1 + (8:ℤ)*v D 2 + (4:ℤ)*v D 3 + (8:ℤ)*v D 4 + (4:ℤ)*v D 5 + (2:ℤ)*v D 6 + (-2:ℤ)*v D 7 + (8:ℤ)*v D 8 + (4:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-2:ℤ)*v D 11 + (2:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-8:ℤ)*v D 15 + (8:ℤ)*v D 16 + (4:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-2:ℤ)*v D 19 + (2:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-8:ℤ)*v D 23 + (2:ℤ)*v D 24 + (-2:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-8:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-10:ℤ)*v D 30 + (-14:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 4) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_14 : v D 27 + v D 14 ≤ 1 + v D 10 := vmeet D closed 27 14
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl28_22 : v D 28 + v D 22 ≤ 1 + v D 20 := vmeet D closed 28 22
  have cl28_26 : v D 28 + v D 26 ≤ 1 + v D 24 := vmeet D closed 28 26
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi30, hi31, cl19_15, cl22_15, cl23_13, cl23_15, cl25_23, cl26_23, cl27_7, cl27_14, cl27_15, cl27_21, cl28_22, cl28_26, cl29_7, cl29_11, cl29_14]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common5 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 5) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 5) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 5) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 5) s*v D s := by
  let W : List ℤ := [15, 7, 11, 3, 9, 1, 5, -3, 9, 1, 5, -3, 3, -5, -1, -9, 9, 1, 5, -3, 3, -5, -1, -9, 3, -5, -1, -9, -3, -11, -7, -15]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 5) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (7:ℤ)*v D 1 + (11:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (1:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (1:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (1:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-11:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 3 5) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
  have cl19_11 : v D 19 + v D 11 ≤ 1 + v D 3 := vmeet D closed 19 11
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
  have cl26_11 : v D 26 + v D 11 ≤ 1 + v D 10 := vmeet D closed 26 11
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, yes8, lo9, lo10, no0_13, hi15, yes16, lo17, lo18, lo20, no0_21, hi23, lo24, no0_25, hi27, no0_29, hi30, hi31, cl14_11, cl19_11, cl19_15, cl22_19, cl26_11, cl28_15, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common6 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 6) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 6) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 6) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 6) s*v D s := by
  let W : List ℤ := [15, 7, 11, 3, 9, 1, 5, -3, 9, 1, 5, -3, 3, -5, -1, -9, 9, 1, 5, -3, 3, -5, -1, -9, 3, -5, -1, -9, -3, -11, -7, -15]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 6) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (15:ℤ)*v D 0 + (7:ℤ)*v D 1 + (11:ℤ)*v D 2 + (3:ℤ)*v D 3 + (9:ℤ)*v D 4 + (1:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-3:ℤ)*v D 7 + (9:ℤ)*v D 8 + (1:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-3:ℤ)*v D 11 + (3:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-1:ℤ)*v D 14 + (-9:ℤ)*v D 15 + (9:ℤ)*v D 16 + (1:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-3:ℤ)*v D 19 + (3:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-1:ℤ)*v D 22 + (-9:ℤ)*v D 23 + (3:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-1:ℤ)*v D 26 + (-9:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-11:ℤ)*v D 29 + (-7:ℤ)*v D 30 + (-15:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 13 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 21 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 3 6) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
  have cl19_11 : v D 19 + v D 11 ≤ 1 + v D 3 := vmeet D closed 19 11
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
  have cl26_11 : v D 26 + v D 11 ≤ 1 + v D 10 := vmeet D closed 26 11
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, yes8, lo9, lo10, no1_13, hi15, yes16, lo17, lo18, lo20, no1_21, hi23, lo24, no1_25, hi27, no1_29, hi30, hi31, cl14_11, cl19_11, cl19_15, cl22_19, cl26_11, cl28_15, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem common7 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 3 7) ((![0, 1] : Fin 2 → Fin 3) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 3 7) ((![0, 1] : Fin 2 → Fin 3) l)=i.val → i∈X → ∃j∈X,pos (@selector 3 7) ((![2, 2] : Fin 2 → Fin 3) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 7) s*v D s := by
  let W : List ℤ := [16, 8, 8, 0, 12, 4, 4, -4, 10, 2, 2, -6, 6, -2, -2, -10, 10, 2, 2, -6, 6, -2, -2, -10, 4, -4, -4, -12, 0, -8, -8, -16]
  have co : ∀ s∈range 32, cf (![4, 4, 2] : Fin 3 → ℤ) 3 (@selector 3 7) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (16:ℤ)*v D 0 + (8:ℤ)*v D 1 + (8:ℤ)*v D 2 + (0:ℤ)*v D 3 + (12:ℤ)*v D 4 + (4:ℤ)*v D 5 + (4:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (10:ℤ)*v D 8 + (2:ℤ)*v D 9 + (2:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-2:ℤ)*v D 13 + (-2:ℤ)*v D 14 + (-10:ℤ)*v D 15 + (10:ℤ)*v D 16 + (2:ℤ)*v D 17 + (2:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-2:ℤ)*v D 21 + (-2:ℤ)*v D 22 + (-10:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-4:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-12:ℤ)*v D 27 + (0:ℤ)*v D 28 + (-8:ℤ)*v D 29 + (-8:ℤ)*v D 30 + (-16:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 11 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 26 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 3 7) (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) forces 27 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl29_15 : v D 29 + v D 15 ≤ 1 + v D 13 := vmeet D closed 29 15
  have cl29_22 : v D 29 + v D 22 ≤ 1 + v D 20 := vmeet D closed 29 22
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  linarith only [yes0, lo1, lo2, yes4, yes8, lo9, lo10, no0_11, hi15, yes16, lo17, lo18, no0_19, lo20, hi23, lo24, no0_25, no1_26, no0_27, hi31, cl21_15, cl23_13, cl29_14, cl29_15, cl29_22, cl30_7, cl30_13]

theorem common_local : Local (![0, 1] : Fin 2 → Fin 3) (![2, 2] : Fin 2 → Fin 3) (![4, 4, 2] : Fin 3 → ℤ) 3 := by
  intro M D bot sing closed forces
  have allM : ∀ X : Finset (Fin 3), ∃ r ∈ range 8, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  rw [expand2 D]
  have hn := mem_range.mp hr
  interval_cases r
  · exact common0 D bot sing closed forces
  · exact common1 D bot sing closed forces
  · exact common2 D bot sing closed forces
  · exact common3 D bot sing closed forces
  · exact common4 D bot sing closed forces
  · exact common5 D bot sing closed forces
  · exact common6 D bot sing closed forces
  · exact common7 D bot sing closed forces
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset OMA.FivePartner
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint0 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 0) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 0) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 0) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 0) s*v D s := by
  let W : List ℤ := [30, 18, 18, 6, 18, 6, 6, -6, 18, 6, 6, -6, 6, -6, -6, -18, 18, 6, 6, -6, 6, -6, -6, -18, 6, -6, -6, -18, -6, -18, -18, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 0) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (18:ℤ)*v D 1 + (18:ℤ)*v D 2 + (6:ℤ)*v D 3 + (18:ℤ)*v D 4 + (6:ℤ)*v D 5 + (6:ℤ)*v D 6 + (-6:ℤ)*v D 7 + (18:ℤ)*v D 8 + (6:ℤ)*v D 9 + (6:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-6:ℤ)*v D 13 + (-6:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (6:ℤ)*v D 17 + (6:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-6:ℤ)*v D 21 + (-6:ℤ)*v D 22 + (-18:ℤ)*v D 23 + (6:ℤ)*v D 24 + (-6:ℤ)*v D 25 + (-6:ℤ)*v D 26 + (-18:ℤ)*v D 27 + (-6:ℤ)*v D 28 + (-18:ℤ)*v D 29 + (-18:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 4 0) (![0, 1] : Fin 2 → Fin 4) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 0) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 0) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 0) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 0) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl14_13, cl22_21, cl23_15, cl25_23, cl26_19, cl27_7, cl27_15, cl28_27, cl29_7, cl29_11, cl30_7, cl30_11]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint1 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 1) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 1) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 1) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 1) s*v D s := by
  let W : List ℤ := [31, 17, 19, 5, 19, 5, 7, -7, 19, 5, 7, -7, 7, -7, -5, -19, 19, 5, 7, -7, 7, -7, -5, -19, 7, -7, -5, -19, -5, -19, -17, -31]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 1) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (31:ℤ)*v D 0 + (17:ℤ)*v D 1 + (19:ℤ)*v D 2 + (5:ℤ)*v D 3 + (19:ℤ)*v D 4 + (5:ℤ)*v D 5 + (7:ℤ)*v D 6 + (-7:ℤ)*v D 7 + (19:ℤ)*v D 8 + (5:ℤ)*v D 9 + (7:ℤ)*v D 10 + (-7:ℤ)*v D 11 + (7:ℤ)*v D 12 + (-7:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-19:ℤ)*v D 15 + (19:ℤ)*v D 16 + (5:ℤ)*v D 17 + (7:ℤ)*v D 18 + (-7:ℤ)*v D 19 + (7:ℤ)*v D 20 + (-7:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-19:ℤ)*v D 23 + (7:ℤ)*v D 24 + (-7:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-19:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-19:ℤ)*v D 29 + (-17:ℤ)*v D 30 + (-31:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 4 1) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint2 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 2) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 2) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 2) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 2) s*v D s := by
  let W : List ℤ := [31, 17, 19, 5, 19, 5, 7, -7, 19, 5, 7, -7, 7, -7, -5, -19, 19, 5, 7, -7, 7, -7, -5, -19, 7, -7, -5, -19, -5, -19, -17, -31]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 2) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (31:ℤ)*v D 0 + (17:ℤ)*v D 1 + (19:ℤ)*v D 2 + (5:ℤ)*v D 3 + (19:ℤ)*v D 4 + (5:ℤ)*v D 5 + (7:ℤ)*v D 6 + (-7:ℤ)*v D 7 + (19:ℤ)*v D 8 + (5:ℤ)*v D 9 + (7:ℤ)*v D 10 + (-7:ℤ)*v D 11 + (7:ℤ)*v D 12 + (-7:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-19:ℤ)*v D 15 + (19:ℤ)*v D 16 + (5:ℤ)*v D 17 + (7:ℤ)*v D 18 + (-7:ℤ)*v D 19 + (7:ℤ)*v D 20 + (-7:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-19:ℤ)*v D 23 + (7:ℤ)*v D 24 + (-7:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-19:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-19:ℤ)*v D 29 + (-17:ℤ)*v D 30 + (-31:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 4 2) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no1_13, hi14, no1_15, yes16, lo17, lo18, no1_19, lo20, no1_21, hi22, no1_23, lo24, no1_25, hi26, no1_27, hi28, no1_29, hi30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint3 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 3) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 3) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 3) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 3) s*v D s := by
  let W : List ℤ := [32, 18, 18, 4, 20, 6, 6, -8, 20, 6, 6, -8, 8, -6, -6, -20, 20, 6, 6, -8, 8, -6, -6, -20, 8, -6, -6, -20, -4, -18, -18, -32]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 3) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (32:ℤ)*v D 0 + (18:ℤ)*v D 1 + (18:ℤ)*v D 2 + (4:ℤ)*v D 3 + (20:ℤ)*v D 4 + (6:ℤ)*v D 5 + (6:ℤ)*v D 6 + (-8:ℤ)*v D 7 + (20:ℤ)*v D 8 + (6:ℤ)*v D 9 + (6:ℤ)*v D 10 + (-8:ℤ)*v D 11 + (8:ℤ)*v D 12 + (-6:ℤ)*v D 13 + (-6:ℤ)*v D 14 + (-20:ℤ)*v D 15 + (20:ℤ)*v D 16 + (6:ℤ)*v D 17 + (6:ℤ)*v D 18 + (-8:ℤ)*v D 19 + (8:ℤ)*v D 20 + (-6:ℤ)*v D 21 + (-6:ℤ)*v D 22 + (-20:ℤ)*v D 23 + (8:ℤ)*v D 24 + (-6:ℤ)*v D 25 + (-6:ℤ)*v D 26 + (-20:ℤ)*v D 27 + (-4:ℤ)*v D 28 + (-18:ℤ)*v D 29 + (-18:ℤ)*v D 30 + (-32:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have no1_14 : v D 14 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 14 (by decide +kernel)
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 22 (by decide +kernel)
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 26 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have no1_30 : v D 30 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 30 (by decide +kernel)
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 4 3) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, no1_14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, no1_22, no0_23, lo24, no0_25, no1_26, no0_27, hi28, no0_29, no1_30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint4 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 4) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 4) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 4) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 4) s*v D s := by
  let W : List ℤ := [29, 19, 17, 7, 17, 7, 5, -5, 17, 7, 5, -5, 5, -5, -7, -17, 17, 7, 5, -5, 5, -5, -7, -17, 5, -5, -7, -17, -7, -17, -19, -29]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 4) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (29:ℤ)*v D 0 + (19:ℤ)*v D 1 + (17:ℤ)*v D 2 + (7:ℤ)*v D 3 + (17:ℤ)*v D 4 + (7:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (17:ℤ)*v D 8 + (7:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-7:ℤ)*v D 14 + (-17:ℤ)*v D 15 + (17:ℤ)*v D 16 + (7:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-7:ℤ)*v D 22 + (-17:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-7:ℤ)*v D 26 + (-17:ℤ)*v D 27 + (-7:ℤ)*v D 28 + (-17:ℤ)*v D 29 + (-19:ℤ)*v D 30 + (-29:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 4 4) (![0, 1] : Fin 2 → Fin 4) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 4) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 4) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 4) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 4) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, yes1, yes2, hi3, yes4, yes8, hi15, yes16, hi23, hi29, hi30, hi31, cl14_13, cl19_15, cl22_15, cl22_21, cl23_11, cl23_13, cl23_14, cl25_23, cl26_15, cl26_25, cl27_15, cl27_21, cl27_22, cl28_23, cl28_27, cl29_7, cl29_11, cl29_14, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint5 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 5) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 5) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 5) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 5) s*v D s := by
  let W : List ℤ := [30, 16, 20, 6, 18, 4, 8, -6, 18, 4, 8, -6, 6, -8, -4, -18, 18, 4, 8, -6, 6, -8, -4, -18, 6, -8, -4, -18, -6, -20, -16, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 5) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (16:ℤ)*v D 1 + (20:ℤ)*v D 2 + (6:ℤ)*v D 3 + (18:ℤ)*v D 4 + (4:ℤ)*v D 5 + (8:ℤ)*v D 6 + (-6:ℤ)*v D 7 + (18:ℤ)*v D 8 + (4:ℤ)*v D 9 + (8:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-8:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (4:ℤ)*v D 17 + (8:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-8:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-18:ℤ)*v D 23 + (6:ℤ)*v D 24 + (-8:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-18:ℤ)*v D 27 + (-6:ℤ)*v D 28 + (-20:ℤ)*v D 29 + (-16:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 5) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
  have cl19_7 : v D 19 + v D 7 ≤ 1 + v D 3 := vmeet D closed 19 7
  have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, lo1, yes2, yes4, lo5, yes8, lo9, hi11, no0_13, yes16, lo17, lo18, lo20, no0_21, hi23, lo24, no0_25, hi27, no0_29, hi30, hi31, cl14_11, cl19_7, cl22_19, cl23_15, cl26_15, cl27_7, cl28_15, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint6 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 6) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 6) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 6) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 6) s*v D s := by
  let W : List ℤ := [30, 16, 20, 6, 18, 4, 8, -6, 18, 4, 8, -6, 6, -8, -4, -18, 18, 4, 8, -6, 6, -8, -4, -18, 6, -8, -4, -18, -6, -20, -16, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 6) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (16:ℤ)*v D 1 + (20:ℤ)*v D 2 + (6:ℤ)*v D 3 + (18:ℤ)*v D 4 + (4:ℤ)*v D 5 + (8:ℤ)*v D 6 + (-6:ℤ)*v D 7 + (18:ℤ)*v D 8 + (4:ℤ)*v D 9 + (8:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-8:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (4:ℤ)*v D 17 + (8:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-8:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-18:ℤ)*v D 23 + (6:ℤ)*v D 24 + (-8:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-18:ℤ)*v D 27 + (-6:ℤ)*v D 28 + (-20:ℤ)*v D 29 + (-16:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 4 6) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no1_11, lo12, no1_13, hi14, no1_15, yes16, lo17, lo18, no1_19, lo20, no1_21, hi22, no1_23, lo24, no1_25, hi26, no1_27, hi28, no1_29, hi30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint7 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 7) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 7) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 7) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 7) s*v D s := by
  let W : List ℤ := [31, 17, 17, 3, 21, 7, 7, -7, 19, 5, 5, -9, 9, -5, -5, -19, 19, 5, 5, -9, 9, -5, -5, -19, 7, -7, -7, -21, -3, -17, -17, -31]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 7) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (31:ℤ)*v D 0 + (17:ℤ)*v D 1 + (17:ℤ)*v D 2 + (3:ℤ)*v D 3 + (21:ℤ)*v D 4 + (7:ℤ)*v D 5 + (7:ℤ)*v D 6 + (-7:ℤ)*v D 7 + (19:ℤ)*v D 8 + (5:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-9:ℤ)*v D 11 + (9:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-19:ℤ)*v D 15 + (19:ℤ)*v D 16 + (5:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-9:ℤ)*v D 19 + (9:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-19:ℤ)*v D 23 + (7:ℤ)*v D 24 + (-7:ℤ)*v D 25 + (-7:ℤ)*v D 26 + (-21:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-17:ℤ)*v D 29 + (-17:ℤ)*v D 30 + (-31:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi13 : v D 13 ≤ 1 := vhi D 13
  have no1_14 : v D 14 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 14 (by decide +kernel)
  have no1_15 : v D 15 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have hi21 : v D 21 ≤ 1 := vhi D 21
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 22 (by decide +kernel)
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 26 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have no1_30 : v D 30 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 30 (by decide +kernel)
  have no1_31 : v D 31 ≤ 0 := zero2 D (@selector 4 7) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, no1_7, yes8, lo9, lo10, no0_11, lo12, hi13, no1_14, no1_15, yes16, lo17, lo18, no0_19, lo20, hi21, no1_22, no1_23, lo24, no0_25, no1_26, no0_27, hi28, hi29, no1_30, no1_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint8 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 8) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 8) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 8) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 8) s*v D s := by
  let W : List ℤ := [29, 19, 17, 7, 17, 7, 5, -5, 17, 7, 5, -5, 5, -5, -7, -17, 17, 7, 5, -5, 5, -5, -7, -17, 5, -5, -7, -17, -7, -17, -19, -29]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 8) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (29:ℤ)*v D 0 + (19:ℤ)*v D 1 + (17:ℤ)*v D 2 + (7:ℤ)*v D 3 + (17:ℤ)*v D 4 + (7:ℤ)*v D 5 + (5:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (17:ℤ)*v D 8 + (7:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-5:ℤ)*v D 11 + (5:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-7:ℤ)*v D 14 + (-17:ℤ)*v D 15 + (17:ℤ)*v D 16 + (7:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-5:ℤ)*v D 19 + (5:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-7:ℤ)*v D 22 + (-17:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-5:ℤ)*v D 25 + (-7:ℤ)*v D 26 + (-17:ℤ)*v D 27 + (-7:ℤ)*v D 28 + (-17:ℤ)*v D 29 + (-19:ℤ)*v D 30 + (-29:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 4 8) (![0, 1] : Fin 2 → Fin 4) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 8) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 8) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 8) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 8) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl23_13 : v D 23 + v D 13 ≤ 1 + v D 5 := vmeet D closed 23 13
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl26_25 : v D 26 + v D 25 ≤ 1 + v D 24 := vmeet D closed 26 25
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl27_21 : v D 27 + v D 21 ≤ 1 + v D 17 := vmeet D closed 27 21
  have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_11 : v D 29 + v D 11 ≤ 1 + v D 9 := vmeet D closed 29 11
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, yes1, yes2, hi3, yes4, yes8, hi15, yes16, hi23, hi29, hi30, hi31, cl14_13, cl19_15, cl22_15, cl22_21, cl23_11, cl23_13, cl23_14, cl25_23, cl26_15, cl26_25, cl27_15, cl27_21, cl27_22, cl28_23, cl28_27, cl29_7, cl29_11, cl29_14, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint9 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 9) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 9) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 9) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 9) s*v D s := by
  let W : List ℤ := [30, 16, 20, 6, 18, 4, 8, -6, 18, 4, 8, -6, 6, -8, -4, -18, 18, 4, 8, -6, 6, -8, -4, -18, 6, -8, -4, -18, -6, -20, -16, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 9) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (16:ℤ)*v D 1 + (20:ℤ)*v D 2 + (6:ℤ)*v D 3 + (18:ℤ)*v D 4 + (4:ℤ)*v D 5 + (8:ℤ)*v D 6 + (-6:ℤ)*v D 7 + (18:ℤ)*v D 8 + (4:ℤ)*v D 9 + (8:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-8:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (4:ℤ)*v D 17 + (8:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-8:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-18:ℤ)*v D 23 + (6:ℤ)*v D 24 + (-8:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-18:ℤ)*v D 27 + (-6:ℤ)*v D 28 + (-20:ℤ)*v D 29 + (-16:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi26 : v D 26 ≤ 1 := vhi D 26
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 4 9) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, hi26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint10 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 10) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 10) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 10) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 10) s*v D s := by
  let W : List ℤ := [30, 16, 20, 6, 18, 4, 8, -6, 18, 4, 8, -6, 6, -8, -4, -18, 18, 4, 8, -6, 6, -8, -4, -18, 6, -8, -4, -18, -6, -20, -16, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 10) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (16:ℤ)*v D 1 + (20:ℤ)*v D 2 + (6:ℤ)*v D 3 + (18:ℤ)*v D 4 + (4:ℤ)*v D 5 + (8:ℤ)*v D 6 + (-6:ℤ)*v D 7 + (18:ℤ)*v D 8 + (4:ℤ)*v D 9 + (8:ℤ)*v D 10 + (-6:ℤ)*v D 11 + (6:ℤ)*v D 12 + (-8:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (4:ℤ)*v D 17 + (8:ℤ)*v D 18 + (-6:ℤ)*v D 19 + (6:ℤ)*v D 20 + (-8:ℤ)*v D 21 + (-4:ℤ)*v D 22 + (-18:ℤ)*v D 23 + (6:ℤ)*v D 24 + (-8:ℤ)*v D 25 + (-4:ℤ)*v D 26 + (-18:ℤ)*v D 27 + (-6:ℤ)*v D 28 + (-20:ℤ)*v D 29 + (-16:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi11 : v D 11 ≤ 1 := vhi D 11
  have no1_13 : v D 13 ≤ 0 := zero2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_21 : v D 21 ≤ 0 := zero2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no1_29 : v D 29 ≤ 0 := zero2 D (@selector 4 10) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_11 : v D 14 + v D 11 ≤ 1 + v D 10 := vmeet D closed 14 11
  have cl19_7 : v D 19 + v D 7 ≤ 1 + v D 3 := vmeet D closed 19 7
  have cl22_19 : v D 22 + v D 19 ≤ 1 + v D 18 := vmeet D closed 22 19
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl27_7 : v D 27 + v D 7 ≤ 1 + v D 3 := vmeet D closed 27 7
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, lo1, yes2, yes4, lo5, yes8, lo9, hi11, no1_13, yes16, lo17, lo18, lo20, no1_21, hi23, lo24, no1_25, hi27, no1_29, hi30, hi31, cl14_11, cl19_7, cl22_19, cl23_15, cl26_15, cl27_7, cl28_15, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint11 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 11) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (_closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 11) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 11) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 11) s*v D s := by
  let W : List ℤ := [31, 17, 17, 3, 21, 7, 7, -7, 19, 5, 5, -9, 9, -5, -5, -19, 19, 5, 5, -9, 9, -5, -5, -19, 7, -7, -7, -21, -3, -17, -17, -31]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 11) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (31:ℤ)*v D 0 + (17:ℤ)*v D 1 + (17:ℤ)*v D 2 + (3:ℤ)*v D 3 + (21:ℤ)*v D 4 + (7:ℤ)*v D 5 + (7:ℤ)*v D 6 + (-7:ℤ)*v D 7 + (19:ℤ)*v D 8 + (5:ℤ)*v D 9 + (5:ℤ)*v D 10 + (-9:ℤ)*v D 11 + (9:ℤ)*v D 12 + (-5:ℤ)*v D 13 + (-5:ℤ)*v D 14 + (-19:ℤ)*v D 15 + (19:ℤ)*v D 16 + (5:ℤ)*v D 17 + (5:ℤ)*v D 18 + (-9:ℤ)*v D 19 + (9:ℤ)*v D 20 + (-5:ℤ)*v D 21 + (-5:ℤ)*v D 22 + (-19:ℤ)*v D 23 + (7:ℤ)*v D 24 + (-7:ℤ)*v D 25 + (-7:ℤ)*v D 26 + (-21:ℤ)*v D 27 + (-3:ℤ)*v D 28 + (-17:ℤ)*v D 29 + (-17:ℤ)*v D 30 + (-31:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no0_7 : v D 7 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have no0_15 : v D 15 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 15 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have no0_23 : v D 23 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have no1_26 : v D 26 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 26 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have no0_31 : v D 31 ≤ 0 := zero2 D (@selector 4 11) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 31 (by decide +kernel)
  linarith only [yes0, lo1, lo2, lo3, yes4, lo5, lo6, no0_7, yes8, lo9, lo10, no0_11, lo12, no0_13, hi14, no0_15, yes16, lo17, lo18, no0_19, lo20, no0_21, hi22, no0_23, lo24, no0_25, no1_26, no0_27, hi28, no0_29, hi30, no0_31]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint12 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 12) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (_forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 12) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 12) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 12) s*v D s := by
  let W : List ℤ := [28, 18, 18, 8, 16, 6, 6, -4, 16, 6, 6, -4, 4, -6, -6, -16, 16, 6, 6, -4, 4, -6, -6, -16, 4, -6, -6, -16, -8, -18, -18, -28]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 12) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (28:ℤ)*v D 0 + (18:ℤ)*v D 1 + (18:ℤ)*v D 2 + (8:ℤ)*v D 3 + (16:ℤ)*v D 4 + (6:ℤ)*v D 5 + (6:ℤ)*v D 6 + (-4:ℤ)*v D 7 + (16:ℤ)*v D 8 + (6:ℤ)*v D 9 + (6:ℤ)*v D 10 + (-4:ℤ)*v D 11 + (4:ℤ)*v D 12 + (-6:ℤ)*v D 13 + (-6:ℤ)*v D 14 + (-16:ℤ)*v D 15 + (16:ℤ)*v D 16 + (6:ℤ)*v D 17 + (6:ℤ)*v D 18 + (-4:ℤ)*v D 19 + (4:ℤ)*v D 20 + (-6:ℤ)*v D 21 + (-6:ℤ)*v D 22 + (-16:ℤ)*v D 23 + (4:ℤ)*v D 24 + (-6:ℤ)*v D 25 + (-6:ℤ)*v D 26 + (-16:ℤ)*v D 27 + (-8:ℤ)*v D 28 + (-18:ℤ)*v D 29 + (-18:ℤ)*v D 30 + (-28:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have yes1 : 1 ≤ v D 1 := one2 D (@selector 4 12) (![0, 1] : Fin 2 → Fin 4) sing 0 (by decide +kernel)
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 12) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 12) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 12) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 12) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl19_15 : v D 19 + v D 15 ≤ 1 + v D 3 := vmeet D closed 19 15
  have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl25_23 : v D 25 + v D 23 ≤ 1 + v D 17 := vmeet D closed 25 23
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  have cl27_13 : v D 27 + v D 13 ≤ 1 + v D 9 := vmeet D closed 27 13
  have cl27_22 : v D 27 + v D 22 ≤ 1 + v D 18 := vmeet D closed 27 22
  have cl28_21 : v D 28 + v D 21 ≤ 1 + v D 20 := vmeet D closed 28 21
  have cl28_27 : v D 28 + v D 27 ≤ 1 + v D 24 := vmeet D closed 28 27
  have cl29_7 : v D 29 + v D 7 ≤ 1 + v D 5 := vmeet D closed 29 7
  have cl29_14 : v D 29 + v D 14 ≤ 1 + v D 12 := vmeet D closed 29 14
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  linarith only [yes0, yes1, yes2, yes4, yes8, yes16, hi29, hi30, hi31, cl19_15, cl21_15, cl23_11, cl23_14, cl23_15, cl25_23, cl26_15, cl27_13, cl27_22, cl28_21, cl28_27, cl29_7, cl29_14, cl30_7]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint13 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 13) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 13) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 13) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 13) s*v D s := by
  let W : List ℤ := [29, 15, 19, 5, 19, 5, 9, -5, 17, 3, 7, -7, 7, -7, -3, -17, 17, 3, 7, -7, 7, -7, -3, -17, 5, -9, -5, -19, -5, -19, -15, -29]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 13) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (29:ℤ)*v D 0 + (15:ℤ)*v D 1 + (19:ℤ)*v D 2 + (5:ℤ)*v D 3 + (19:ℤ)*v D 4 + (5:ℤ)*v D 5 + (9:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (17:ℤ)*v D 8 + (3:ℤ)*v D 9 + (7:ℤ)*v D 10 + (-7:ℤ)*v D 11 + (7:ℤ)*v D 12 + (-7:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-17:ℤ)*v D 15 + (17:ℤ)*v D 16 + (3:ℤ)*v D 17 + (7:ℤ)*v D 18 + (-7:ℤ)*v D 19 + (7:ℤ)*v D 20 + (-7:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-17:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-9:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-19:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-19:ℤ)*v D 29 + (-15:ℤ)*v D 30 + (-29:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have hi3 : v D 3 ≤ 1 := vhi D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have hi10 : v D 10 ≤ 1 := vhi D 10
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have no0_13 : v D 13 ≤ 0 := zero2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 13 (by decide +kernel)
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have hi19 : v D 19 ≤ 1 := vhi D 19
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no0_21 : v D 21 ≤ 0 := zero2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 21 (by decide +kernel)
  have hi22 : v D 22 ≤ 1 := vhi D 22
  have hi23 : v D 23 ≤ 1 := vhi D 23
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have hi27 : v D 27 ≤ 1 := vhi D 27
  have no0_29 : v D 29 ≤ 0 := zero2 D (@selector 4 13) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 29 (by decide +kernel)
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl22_15 : v D 22 + v D 15 ≤ 1 + v D 6 := vmeet D closed 22 15
  have cl23_11 : v D 23 + v D 11 ≤ 1 + v D 3 := vmeet D closed 23 11
  have cl23_14 : v D 23 + v D 14 ≤ 1 + v D 6 := vmeet D closed 23 14
  have cl26_19 : v D 26 + v D 19 ≤ 1 + v D 18 := vmeet D closed 26 19
  have cl27_15 : v D 27 + v D 15 ≤ 1 + v D 11 := vmeet D closed 27 15
  have cl28_15 : v D 28 + v D 15 ≤ 1 + v D 12 := vmeet D closed 28 15
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_11 : v D 30 + v D 11 ≤ 1 + v D 10 := vmeet D closed 30 11
  linarith only [yes0, lo1, yes2, hi3, yes4, lo5, yes8, lo9, hi10, lo12, no0_13, yes16, lo17, lo18, hi19, lo20, no0_21, hi22, hi23, lo24, no0_25, hi27, no0_29, hi31, cl22_15, cl23_11, cl23_14, cl26_19, cl27_15, cl28_15, cl30_7, cl30_11]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint14 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 14) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 14) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 14) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 14) s*v D s := by
  let W : List ℤ := [29, 15, 19, 5, 19, 5, 9, -5, 17, 3, 7, -7, 7, -7, -3, -17, 17, 3, 7, -7, 7, -7, -3, -17, 5, -9, -5, -19, -5, -19, -15, -29]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 14) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (29:ℤ)*v D 0 + (15:ℤ)*v D 1 + (19:ℤ)*v D 2 + (5:ℤ)*v D 3 + (19:ℤ)*v D 4 + (5:ℤ)*v D 5 + (9:ℤ)*v D 6 + (-5:ℤ)*v D 7 + (17:ℤ)*v D 8 + (3:ℤ)*v D 9 + (7:ℤ)*v D 10 + (-7:ℤ)*v D 11 + (7:ℤ)*v D 12 + (-7:ℤ)*v D 13 + (-3:ℤ)*v D 14 + (-17:ℤ)*v D 15 + (17:ℤ)*v D 16 + (3:ℤ)*v D 17 + (7:ℤ)*v D 18 + (-7:ℤ)*v D 19 + (7:ℤ)*v D 20 + (-7:ℤ)*v D 21 + (-3:ℤ)*v D 22 + (-17:ℤ)*v D 23 + (5:ℤ)*v D 24 + (-9:ℤ)*v D 25 + (-5:ℤ)*v D 26 + (-19:ℤ)*v D 27 + (-5:ℤ)*v D 28 + (-19:ℤ)*v D 29 + (-15:ℤ)*v D 30 + (-29:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have yes2 : 1 ≤ v D 2 := one2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) sing 1 (by decide +kernel)
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo5 : 0 ≤ v D 5 := vlo D 5
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have lo10 : 0 ≤ v D 10 := vlo D 10
  have no1_11 : v D 11 ≤ 0 := zero2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have hi14 : v D 14 ≤ 1 := vhi D 14
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no1_19 : v D 19 ≤ 0 := zero2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have hi20 : v D 20 ≤ 1 := vhi D 20
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no1_25 : v D 25 ≤ 0 := zero2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have no1_27 : v D 27 ≤ 0 := zero2 D (@selector 4 14) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl21_7 : v D 21 + v D 7 ≤ 1 + v D 5 := vmeet D closed 21 7
  have cl22_21 : v D 22 + v D 21 ≤ 1 + v D 20 := vmeet D closed 22 21
  have cl23_15 : v D 23 + v D 15 ≤ 1 + v D 7 := vmeet D closed 23 15
  have cl26_23 : v D 26 + v D 23 ≤ 1 + v D 18 := vmeet D closed 26 23
  have cl28_23 : v D 28 + v D 23 ≤ 1 + v D 20 := vmeet D closed 28 23
  have cl30_7 : v D 30 + v D 7 ≤ 1 + v D 6 := vmeet D closed 30 7
  have cl30_13 : v D 30 + v D 13 ≤ 1 + v D 12 := vmeet D closed 30 13
  linarith only [yes0, lo1, yes2, lo3, yes4, lo5, lo6, yes8, lo9, lo10, no1_11, hi14, hi15, yes16, lo17, lo18, no1_19, hi20, lo24, no1_25, no1_27, hi29, hi31, cl21_7, cl22_21, cl23_15, cl26_23, cl28_23, cl30_7, cl30_13]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem disjoint15 (D : Finset (Finset (Fin 5))) (bot : ∅∈D)
    (sing : ∀i : Fin 5, (∀ l : Fin 2, pos (@selector 4 15) ((![0, 1] : Fin 2 → Fin 4) l) ≠ i.val) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D)
    (forces : ∀ X∈D,∀ l : Fin 2,∀ i:Fin 5,pos (@selector 4 15) ((![0, 1] : Fin 2 → Fin 4) l)=i.val → i∈X → ∃j∈X,pos (@selector 4 15) ((![2, 3] : Fin 2 → Fin 4) l)=j.val) :
    0 ≤ ∑ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 15) s*v D s := by
  let W : List ℤ := [30, 16, 16, 2, 20, 6, 6, -8, 20, 6, 6, -8, 10, -4, -4, -18, 18, 4, 4, -10, 8, -6, -6, -20, 8, -6, -6, -20, -2, -16, -16, -30]
  have co : ∀ s∈range 32, cf (![7, 7, 5, 5] : Fin 4 → ℤ) 6 (@selector 4 15) s = W[s]! := by decide +kernel
  rw [sum_congr rfl (fun s h => congrArg (· * v D s) (co s h))]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 ≤ (30:ℤ)*v D 0 + (16:ℤ)*v D 1 + (16:ℤ)*v D 2 + (2:ℤ)*v D 3 + (20:ℤ)*v D 4 + (6:ℤ)*v D 5 + (6:ℤ)*v D 6 + (-8:ℤ)*v D 7 + (20:ℤ)*v D 8 + (6:ℤ)*v D 9 + (6:ℤ)*v D 10 + (-8:ℤ)*v D 11 + (10:ℤ)*v D 12 + (-4:ℤ)*v D 13 + (-4:ℤ)*v D 14 + (-18:ℤ)*v D 15 + (18:ℤ)*v D 16 + (4:ℤ)*v D 17 + (4:ℤ)*v D 18 + (-10:ℤ)*v D 19 + (8:ℤ)*v D 20 + (-6:ℤ)*v D 21 + (-6:ℤ)*v D 22 + (-20:ℤ)*v D 23 + (8:ℤ)*v D 24 + (-6:ℤ)*v D 25 + (-6:ℤ)*v D 26 + (-20:ℤ)*v D 27 + (-2:ℤ)*v D 28 + (-16:ℤ)*v D 29 + (-16:ℤ)*v D 30 + (-30:ℤ)*v D 31
  have yes0 : 1 ≤ v D 0 := vbot D bot
  have lo1 : 0 ≤ v D 1 := vlo D 1
  have lo2 : 0 ≤ v D 2 := vlo D 2
  have lo3 : 0 ≤ v D 3 := vlo D 3
  have yes4 : 1 ≤ v D 4 := one2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) sing 2 (by decide +kernel)
  have lo6 : 0 ≤ v D 6 := vlo D 6
  have no1_7 : v D 7 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 7 (by decide +kernel)
  have yes8 : 1 ≤ v D 8 := one2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) sing 3 (by decide +kernel)
  have lo9 : 0 ≤ v D 9 := vlo D 9
  have no0_11 : v D 11 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 11 (by decide +kernel)
  have lo12 : 0 ≤ v D 12 := vlo D 12
  have hi15 : v D 15 ≤ 1 := vhi D 15
  have yes16 : 1 ≤ v D 16 := one2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) sing 4 (by decide +kernel)
  have lo17 : 0 ≤ v D 17 := vlo D 17
  have lo18 : 0 ≤ v D 18 := vlo D 18
  have no0_19 : v D 19 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 19 (by decide +kernel)
  have lo20 : 0 ≤ v D 20 := vlo D 20
  have no1_22 : v D 22 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 22 (by decide +kernel)
  have no1_23 : v D 23 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 23 (by decide +kernel)
  have lo24 : 0 ≤ v D 24 := vlo D 24
  have no0_25 : v D 25 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 25 (by decide +kernel)
  have no0_27 : v D 27 ≤ 0 := zero2 D (@selector 4 15) (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) forces 27 (by decide +kernel)
  have hi28 : v D 28 ≤ 1 := vhi D 28
  have hi29 : v D 29 ≤ 1 := vhi D 29
  have hi30 : v D 30 ≤ 1 := vhi D 30
  have hi31 : v D 31 ≤ 1 := vhi D 31
  have cl14_13 : v D 14 + v D 13 ≤ 1 + v D 12 := vmeet D closed 14 13
  have cl21_15 : v D 21 + v D 15 ≤ 1 + v D 5 := vmeet D closed 21 15
  have cl26_15 : v D 26 + v D 15 ≤ 1 + v D 10 := vmeet D closed 26 15
  linarith only [yes0, lo1, lo2, lo3, yes4, lo6, no1_7, yes8, lo9, no0_11, lo12, hi15, yes16, lo17, lo18, no0_19, lo20, no1_22, no1_23, lo24, no0_25, no0_27, hi28, hi29, hi30, hi31, cl14_13, cl21_15, cl26_15]

theorem disjoint_local : Local (![0, 1] : Fin 2 → Fin 4) (![2, 3] : Fin 2 → Fin 4) (![7, 7, 5, 5] : Fin 4 → ℤ) 6 := by
  intro M D bot sing closed forces
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  rw [expand2 D]
  have hn := mem_range.mp hr
  interval_cases r
  · exact disjoint0 D bot sing closed forces
  · exact disjoint1 D bot sing closed forces
  · exact disjoint2 D bot sing closed forces
  · exact disjoint3 D bot sing closed forces
  · exact disjoint4 D bot sing closed forces
  · exact disjoint5 D bot sing closed forces
  · exact disjoint6 D bot sing closed forces
  · exact disjoint7 D bot sing closed forces
  · exact disjoint8 D bot sing closed forces
  · exact disjoint9 D bot sing closed forces
  · exact disjoint10 D bot sing closed forces
  · exact disjoint11 D bot sing closed forces
  · exact disjoint12 D bot sing closed forces
  · exact disjoint13 D bot sing closed forces
  · exact disjoint14 D bot sing closed forces
  · exact disjoint15 D bot sing closed forces
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset
theorem missing_coatom_forces {α : Type} [DecidableEq α] (U : Finset α) (F : Finset (Finset α))
    (sub : ∀X∈F,X⊆U) (closed : ∀X∈F,∀Y∈F,X∪Y∈F) (size : 1<U.card)
    (a : α) (miss : U.erase a∉F) :
    ∃ b∈U, a≠b ∧ ∀X∈F,a∉X → b∉X := by
  classical
  let G := F.filter (a ∉ ·)
  by_cases h : G.Nonempty
  · obtain ⟨X,hX,hmax⟩ := G.exists_max_image Finset.card h
    obtain ⟨xF,ax⟩ := mem_filter.mp hX
    have xsub := subset_erase.mpr ⟨sub X xF,ax⟩
    have ns : ¬ U.erase a ⊆ X := fun rev => miss ((Subset.antisymm xsub rev) ▸ xF)
    obtain ⟨b,be,bx⟩ := not_subset.mp ns
    refine ⟨b,(mem_erase.mp be).2,(mem_erase.mp be).1.symm,?_⟩
    intro Y yF ay by'
    have xy : X∪Y∈G := mem_filter.mpr ⟨closed X xF Y yF,fun z => (mem_union.mp z).elim ax ay⟩
    have e := eq_of_subset_of_card_le (subset_union_left : X⊆X∪Y) (hmax _ xy)
    exact bx (e ▸ mem_union_right X by')
  · obtain ⟨b,bU,ne⟩ := exists_mem_ne size a
    exact ⟨b,bU,ne.symm,fun X xF ax => (h ⟨X,mem_filter.mpr ⟨xF,ax⟩⟩).elim⟩

theorem split_missing_pairs {α : Type} [DecidableEq α] {P : Prop} (R : α→α→Prop)
    (U : Finset α) (a c b d : α) (ac : a≠c) (ab : a≠b) (cd : c≠d)
    (aU : a∈U) (bU : b∈U) (cU : c∈U) (dU : d∈U) (r₀ : R a b) (r₁ : R c d)
    (tw : ∀ x y, x∈U → y∈U → x≠y → (x=a ∧ y=c ∨ x=c ∧ y=a) → R x y → R y x → P)
    (ch : ∀ x y z, x∈U → y∈U → z∈U → x≠y → x≠z → y≠z →
      (x=a ∧ y=c ∨ x=c ∧ y=a) → R x y → R y z → P)
    (co : ∀ x y z, x∈U → y∈U → z∈U → x≠y → x≠z → y≠z →
      (x=a ∧ y=c ∨ x=c ∧ y=a) → R x z → R y z → P)
    (di : ∀ x y z u, x∈U → y∈U → z∈U → u∈U → x≠y → x≠z → x≠u → y≠z → y≠u → z≠u →
      (x=a ∧ y=c ∨ x=c ∧ y=a) → R x z → R y u → P) : P := by
  by_cases bc : b=c
  · subst b
    by_cases da : d=a
    · subst d
      exact tw a c aU cU ac (.inl ⟨rfl,rfl⟩) r₀ r₁
    · exact ch a c d aU cU dU ac (Ne.symm da) cd (.inl ⟨rfl,rfl⟩) r₀ r₁
  · by_cases da : d=a
    · subst d
      exact ch c a b cU aU bU ac.symm (Ne.symm bc) ab (.inr ⟨rfl,rfl⟩) r₁ r₀
    · by_cases db : d=b
      · subst d
        exact co a c b aU cU bU ac ab cd (.inl ⟨rfl,rfl⟩) r₀ r₁
      · exact di a c b d aU cU bU dU ac ab (Ne.symm da) (Ne.symm bc) cd (Ne.symm db) (.inl ⟨rfl,rfl⟩) r₀ r₁
end OMA.TwoPartner

namespace OMA.TwoPartner
open Finset
set_option maxHeartbeats 2000000 in
theorem two_missing_coordinate {α : Type} [DecidableEq α] (U : Finset α) (F : Finset (Finset α))
    (hU : U∈F) (sub : ∀ X∈F,X⊆U) (union : ∀X∈F,∀Y∈F,X∪Y∈F)
    (m : ℕ) (size : U.card=m+5) (two : (U.filter (fun i => U.erase i∉F)).card=2)
    (wgt : Finset α→ℝ) (nn : ∀B,0≤wgt B) :
    ∃ k∈U, (∑ A∈F.filter (k ∉ ·),∑ B∈A.powersetCard m,wgt B) ≤
      ∑ A∈F.filter (k ∈ ·),∑ B∈(A.erase k).powersetCard m,wgt B := by
  obtain ⟨a,c,ac,eq⟩ := card_eq_two.mp two
  have hh (k) : k∈U ∧ U.erase k∉F ↔ k=a ∨ k=c := by
    have h := Finset.ext_iff.mp eq k
    simpa only [mem_filter,mem_insert,mem_singleton] using h
  obtain ⟨aU,ma⟩ := (hh a).mpr (.inl rfl)
  obtain ⟨cU,mc⟩ := (hh c).mpr (.inr rfl)
  obtain ⟨b,bU,ab,r₀⟩ := missing_coatom_forces U F sub union (by omega) a ma
  obtain ⟨d,dU,cd,r₁⟩ := missing_coatom_forces U F sub union (by omega) c mc
  let R (x y : α) := ∀ X∈F, x∉X → y∉X
  have others (x y) (order : x=a ∧ y=c ∨ x=c ∧ y=a) (i) (hi : i∈U) (nx : x≠i) (ny : y≠i) :
      U.erase i∈F := by
    by_contra missed
    rcases (hh i).mp ⟨hi,missed⟩ with rfl|rfl <;> rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  apply split_missing_pairs R U a c b d ac ab cd aU bU cU dU r₀ r₁
  · intro x y xU yU xy order rxy ryx
    let P : Fin 2 → α := ![x,y]
    have inj : Function.Injective P := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [P]
    apply marked_coordinate _ _ _ _ twins_local P inj (by decide +kernel) (by decide) U F hU sub union m size
      (fun j => by fin_cases j <;> simp_all [P]) _ _ wgt nn
    · intro i hi ne
      exact others x y order i hi (ne 0) (ne 1)
    · intro X xF l
      fin_cases l
      · exact rxy X xF
      · exact ryx X xF
  · intro x y z xU yU zU xy xz yz order rxy ryz
    let P : Fin 3 → α := ![x,y,z]
    have inj : Function.Injective P := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [P]
    apply marked_coordinate _ _ _ _ chain_local P inj (by decide +kernel) (by decide) U F hU sub union m size
      (fun j => by fin_cases j <;> simp_all [P]) _ _ wgt nn
    · intro i hi ne
      exact others x y order i hi (ne 0) (ne 1)
    · intro X xF l
      fin_cases l
      · exact rxy X xF
      · exact ryz X xF
  · intro x y z xU yU zU xy xz yz order rxz ryz
    let P : Fin 3 → α := ![x,y,z]
    have inj : Function.Injective P := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [P]
    apply marked_coordinate _ _ _ _ common_local P inj (by decide +kernel) (by decide) U F hU sub union m size
      (fun j => by fin_cases j <;> simp_all [P]) _ _ wgt nn
    · intro i hi ne
      exact others x y order i hi (ne 0) (ne 1)
    · intro X xF l
      fin_cases l
      · exact rxz X xF
      · exact ryz X xF
  · intro x y z u xU yU zU uU xy xz xu yz yu zu order rxz ryu
    let P : Fin 4 → α := ![x,y,z,u]
    have inj : Function.Injective P := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [P]
    apply marked_coordinate _ _ _ _ disjoint_local P inj (by decide +kernel) (by decide) U F hU sub union m size
      (fun j => by fin_cases j <;> simp_all [P]) _ _ wgt nn
    · intro i hi ne
      exact others x y order i hi (ne 0) (ne 1)
    · intro X xF l
      fin_cases l
      · exact rxz X xF
      · exact ryu X xF
end OMA.TwoPartner

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro n m F x _ hU closed _ hx
  obtain ⟨U,top,size,sub,two⟩ := hU
  obtain ⟨k,_,score⟩ := OMA.TwoPartner.two_missing_coordinate U F top sub closed m size two
    (fun B => ∏ i∈B,x i) (fun B => Finset.prod_nonneg (fun i _ => hx i))
  exact ⟨k,score⟩
