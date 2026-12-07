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

import Mathlib.Algebra.BigOperators.Fin

/-!
# Three missing coatoms in Phan's weighted union-closed inequality

In codimension five, three missing coatoms give ten possible loop-free
graphs of forced partners, up to relabeling. Two graphs also use membership of
three marked pairs. Each of the 24 regimes uses one positive weight vector on
every window. A rational linear certificate proves the window score using the
membership, implication and intersection inequalities. The kernel checks the
coefficients and scale of every certificate. Summing over all rank-m
coefficients gives the more general three_missing_coordinate theorem.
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

end OMA.TwoPartner

namespace OMA.FivePartner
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

end OMA.TwoPartner

namespace OMA.ThreeReplay
open Finset OMA.FivePartner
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

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

def pairs {k : ℕ} (M : Finset (Fin k)) (s t : Fin 3 → Fin k) (l : Fin 3) (i : I) : Bool :=
  decide (pos M (s l)<5 ∧ pos M (t l)<5 ∧ i.val = (2^(pos M (s l)) ||| 2^(pos M (t l))))

def knownY {k : ℕ} (M : Finset (Fin k)) (s t : Fin 3 → Fin k) (f : ℕ) (i : I) : Bool :=
  decide (i.val=0 ∨ (∃ j : Fin 5, i.val=2^j.val ∧ ∀ l,pos M (s l)≠j.val) ∨
    (f<8 ∧ ∃ l, f.testBit l.val=true ∧ pairs M s t l i=true))

def knownN {k : ℕ} (M : Finset (Fin k)) (s t : Fin 3 → Fin k) (f : ℕ) (i : I) : Bool :=
  decide ((∃ l, i.val.testBit (pos M (s l))=true ∧ i.val.testBit (pos M (t l))=false) ∨
    (f<8 ∧ ∃ l, f.testBit l.val=false ∧ pairs M s t l i=true))

def Window {k : ℕ} (s t : Fin 3 → Fin k) (f : ℕ) (w : Fin k → ℤ) (w₀ : ℤ)
    (M : Finset (Fin k)) : Prop :=
  ∀ D : Finset (Finset (Fin 5)),
    (∀ i : I, knownY M s t f i = true → mask i.val ∈ D) →
    (∀ i : I, knownN M s t f i = true → mask i.val ∉ D) →
    (∀ X∈D,∀Y∈D,X∩Y∈D) →
    0 ≤ ∑ i : I,cf w w₀ M i.val * v D i.val

def Local {k : ℕ} (s t : Fin 3 → Fin k) (f : ℕ) (w : Fin k → ℤ) (w₀ : ℤ) : Prop :=
  ∀ M : Finset (Fin k), M.card≤5 → Window s t f w w₀ M

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

def unpackRow (id : ℕ) : Row :=
  let i : I := Fin.ofNat 32 (id%32)
  let j : I := Fin.ofNat 32 ((id-160)/32)
  if id<32 then .lo i else if id<64 then .hi i else if id<96 then .yes i
  else if id<128 then .no i else if id<160 then .const else
    .meet i j (Fin.ofNat 32 (i.val &&& j.val))

def unpackTerms (codes : List ℕ) : Terms :=
  codes.map (fun n => (n/2048,unpackRow (n%2048)))

theorem byWindow {k : ℕ} (s t : Fin 3 → Fin k) (f : ℕ) (w : Fin k → ℤ) (w₀ : ℤ)
    (M : Finset (Fin k)) (y n d : ℕ) (codes : List ℕ)
    (check : (∀ i : I, y.testBit i.val=true → knownY M s t f i=true) ∧
       (∀ i : I, n.testBit i.val=true → knownN M s t f i=true) ∧
       0<d ∧ (unpackTerms codes).all (fun z => z.2.ok y n) ∧
       total (unpackTerms codes) Row.c=0 ∧
       ∀ i : I,total (unpackTerms codes) (fun r => r.a i)=(d:ℤ)*cf w w₀ M i.val) :
    Window s t f w w₀ M := by
  intro D py pn meet
  obtain ⟨yy,nn,hd,ok,hc,ha⟩ := check
  exact from_certificate y n D (fun i h => py i (yy i h)) (fun i h => pn i (nn i h))
    meet _ d (unpackTerms codes) hd ok hc ha
end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.PhanSupport OMA.PhanTransfer
open OMA.TwoPartner hiding Local
variable {α : Type} [DecidableEq α] {k : ℕ}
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


private theorem window_hyp (M : Finset (Fin k)) (s t : Fin 3 → Fin k) (f : ℕ)
    (D : Finset (Finset (Fin 5))) (bot : ∅ ∈ D)
    (sing : ∀ i:Fin 5, (∀ l, pos M (s l)≠i.val) → {i}∈D)
    (forces : ∀ X∈D,∀ l,∀ i:Fin 5,pos M (s l)=i.val → i∈X → ∃ j∈X,pos M (t l)=j.val)
    (pair : f<8 → ∀ l,∀ a b : Fin 5,pos M (s l)=a.val → pos M (t l)=b.val →
      (({a,b}:Finset (Fin 5))∈D ↔ f.testBit l.val=true)) :
    (∀ j : I, knownY M s t f j = true → mask j.val ∈ D) ∧
    (∀ j : I, knownN M s t f j = true → mask j.val ∉ D) := by
  have pm (l : Fin 3) (j : I) (h : pairs M s t l j=true) :
      ∃ a b : Fin 5,pos M (s l)=a.val ∧ pos M (t l)=b.val ∧ mask j.val={a,b} := by
    obtain ⟨ha,hb,hj⟩ := of_decide_eq_true h
    let a : Fin 5 := ⟨pos M (s l),ha⟩
    let b : Fin 5 := ⟨pos M (t l),hb⟩
    refine ⟨a,b,rfl,rfl,?_⟩
    have eq : ∀ a b : Fin 5,mask (2^a.val ||| 2^b.val)={a,b} := by decide +kernel
    rw [hj];exact eq a b
  constructor
  · intro j hj
    rcases of_decide_eq_true hj with h|⟨i,h,ns⟩|⟨hf,l,bit,pp⟩
    · simpa only [h,show mask 0=∅ by decide +kernel] using bot
    · have bitmask : ∀v : Fin 5,mask (2^v.val) = {v} := by decide +kernel
      simpa only [h,bitmask] using sing i ns
    · obtain ⟨a,b,aa,bb,hm⟩ := pm l j pp
      rw [hm];exact (pair hf l a b aa bb).mpr bit
  · intro j hj jD
    rcases of_decide_eq_true hj with ⟨l,hit,miss⟩|⟨hf,l,bit,pp⟩
    · have lt : pos M (s l) < 5 := by
        by_contra! h
        have low : 2^5 ≤ 2^(pos M (s l)) := Nat.pow_le_pow_right (by decide) h
        have hi := Nat.ge_two_pow_of_testBit hit
        omega
      let a : Fin 5 := ⟨pos M (s l),lt⟩
      have ha : a∈mask j.val := mem_filter.mpr ⟨mem_univ _,hit⟩
      obtain ⟨b,hb,e⟩ := forces _ jD l a rfl ha
      have yes := (mem_filter.mp hb).2
      change j.val.testBit b.val=true at yes
      rw [e] at miss
      simp_all
    · obtain ⟨a,b,aa,bb,hm⟩ := pm l j pp
      have hb := (pair hf l a b aa bb).mp (hm ▸ jD)
      simp_all
theorem local_to_fiber (s t : Fin 3→Fin k) (flag : ℕ) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t flag w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (D : Finset (Finset α)) (U C : Finset α) (hCU : C⊆U) (size : C.card=5)
    (bot : ∅∈D) (sing : ∀ i∈U, (∀ l, P (s l)≠i) → {i}∈D)
    (closed : ∀ X∈D,∀Y∈D,X∩Y∈D) (forces : ∀ X∈D,∀ l,P (s l)∈X → P (t l)∈X)
    (flags : flag<8 → ∀ l, ({P (s l),P (t l)} : Finset α) ∈ D ↔ flag.testBit l.val=true) :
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
  have flagsL (hf : flag<8) (l) (a b : Fin 5) (ea : pos M (s l)=a.val) (eb : pos M (t l)=b.val) :
      ({a,b} : Finset (Fin 5))∈L ↔ flag.testBit l.val=true := by
    rw [rows]
    simpa only [map_insert,map_singleton,←(labels _ _).mp ea,←(labels _ _).mp eb] using flags hf l
  obtain ⟨yy,nn⟩ := window_hyp M s t flag L empty one push flagsL
  have count : M.card≤5 := by
    rw [← card_image_of_injective M inj,←size]
    exact card_le_card (fun x hx => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2)
  have bd := good M count L yy nn meet
  have bound : 0 ≤ ∑ X∈L,∑ i : Fin 5, wt w w₀ M i*(if i∈X then -1 else 1) := by
    rw [expand2,← Fin.sum_univ_eq_sum_range]
    exact bd
  have weights (i : Fin 5) : wt w w₀ M i=ambientWeight P w w₀ (f i) := by
    simp [wt,ambientWeight,labels]
  rw [sum_comm] at bound
  rw [←same,←ran,sum_map]
  simp only [score_map]
  simpa only [weights,score_as_sum,mul_sum] using bound

theorem marked_weights (s t : Fin 3→Fin k) (flag : ℕ) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t flag w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (sub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5) (marks : ∀ j,P j∈U)
    (others : ∀ i∈U,(∀ l,P (s l)≠i) → U.erase i∈F)
    (rel : ∀ X∈F,∀ l,P (s l)∉X → P (t l)∉X)
    (flags : flag<8 → ∀ l, ({P (s l),P (t l)} : Finset α) ∈ complementFamily U F ↔ flag.testBit l.val=true) :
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
  have hs := local_to_fiber s t flag w w₀ good P inj D U (U \ B) sdiff_subset five
    (complement_empty hU) single (complement_closed union) push flags
  apply hs.trans_eq
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z : ℤ => ambientWeight P w w₀ i*z)
    (complement_score sub bSub (mem_sdiff.mp hi).1)

theorem marked_coordinate (s t : Fin 3→Fin k) (flag : ℕ) (w : Fin k→ℤ) (w₀ : ℤ)
    (good : Local s t flag w w₀) (P : Fin k→α) (inj : Function.Injective P)
    (hw : ∀ j,0<w j) (h₀ : 0<w₀)
    (U : Finset α) (F : Finset (Finset α)) (hU : U∈F) (sub : ∀ X∈F,X⊆U)
    (union : ∀ X∈F,∀ Y∈F,X∪Y∈F) (m : ℕ) (size : U.card=m+5) (marks : ∀ j,P j∈U)
    (others : ∀ i∈U,(∀ l,P (s l)≠i) → U.erase i∈F)
    (rel : ∀ X∈F,∀ l,P (s l)∉X → P (t l)∉X)
    (flags : flag<8 → ∀ l, ({P (s l),P (t l)} : Finset α) ∈ complementFamily U F ↔ flag.testBit l.val=true)
    (c : Finset α→ℝ) (hc : ∀ B, 0≤c B) :
    ∃ i∈U, (∑ A∈F.filter (i ∉ ·), ∑ B∈A.powersetCard m, c B) ≤
      ∑ A∈F.filter (i ∈ ·), ∑ B∈(A.erase i).powersetCard m, c B := by
  let W (i : α) := (ambientWeight P w w₀ i).toNat
  have pos (i : α) : 0 < ambientWeight P w w₀ i :=
    ambientWeight_positive P inj w w₀ hw h₀ i
  apply OMA.FiveTransport.weighted_transfer (card_pos.mp (by omega)) F sub m W
    (fun i _ => by dsimp [W]; have h := pos i; omega) _ c hc
  intro B hB
  change 0 ≤ ∑ i∈U \ B,(W i : ℤ)*balance F B i
  simpa only [W,Int.toNat_of_nonneg (pos _).le] using
    marked_weights s t flag w w₀ good P inj U F hU sub union m size marks others rel flags B hB

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_0 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [20544,12353,12354,12356,12360,4141,12368,4499,8855,5082,4763,4955,4987,5020,4509,4637,4733,4158,4510,4638,20543] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_1 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [18496,14337,10306,6147,10308,6149,2054,2151,10312,6153,2058,2155,2060,2157,6190,10351,10320,6161,2066,2163,2068,2165,6198,10359,2072,2169,6202,10363,6204,10365,14398,18559,20608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_2 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [18496,14337,10306,6147,10308,6149,2054,2151,10312,6153,2058,2155,2060,2157,6190,10351,10320,6161,2066,2163,2068,2165,6198,10359,2072,2169,6202,10363,6204,10365,14398,18559,20608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_3 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 3) := by
  exact byWindow _ _ _ _ _ _ 65809 1717592064 1 [16448,12289,12290,8260,4101,4102,8264,4105,4106,4205,4206,8272,4113,4114,4213,4214,8855,4217,4218,8603,8252,12413,12414,16447] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_4 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [20544,12289,12354,4099,12356,4101,4102,4199,12360,4105,4106,4203,4108,4205,4142,12399,12368,4113,4114,4211,4116,4213,4150,12407,4120,4217,4154,12411,4156,12413,12350,20607,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_5 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [18496,14337,10242,6147,10308,6149,2054,2151,10312,6153,2058,2155,2060,2157,6254,10351,10320,6161,2066,2163,2068,2165,6262,10359,2072,2169,6266,10363,6204,10365,14462,18559,43136] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_6 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [18496,14337,10242,6147,10308,6149,2054,2151,10312,6153,2058,2155,2060,2157,6254,10351,10320,6161,2066,2163,2068,2165,6262,10359,2072,2169,6266,10363,6204,10365,14462,18559,43136] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window0_7 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 (@selector 3 7) := by
  exact byWindow _ _ _ _ _ _ 65793 1986027520 1 [16448,12289,12290,8196,4101,4102,8264,4105,4106,4205,4206,8272,4113,4114,4213,4214,8855,4217,4218,8603,8316,12413,12414,16447] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime0 : Local (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) 8 (![1,1,2] : Fin 3 → ℤ) 2 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 3), ∃ r ∈ range 8, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window0_0
  · exact window0_1
  · exact window0_2
  · exact window0_3
  · exact window0_4
  · exact window0_5
  · exact window0_6
  · exact window0_7

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [92224,55361,55362,55364,55368,18477,55376,18835,37527,19418,19099,19291,19323,19356,18845,18973,19069,18494,18846,18974,92223] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [86080,61441,49218,24579,49220,24581,12294,12391,49224,24585,12298,12395,12300,12397,24622,49263,49232,24593,12306,12403,12308,12405,24630,49271,12312,12409,24634,49275,24636,49277,61502,86143,123008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [86080,61441,49218,24579,49220,24581,12294,12391,49224,24585,12298,12395,12300,12397,24622,49263,49232,24593,12306,12403,12308,12405,24630,49271,12312,12409,24634,49275,24636,49277,61502,86143,123008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 1717592064 1 [79936,55297,55298,43076,18437,18438,6183,43080,18441,18442,12332,18541,18542,43088,18449,18450,12339,6675,25235,18549,18550,18553,18554,37787,19100,7068,7196,55421,55422,79935] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [88128,59393,51266,22531,51268,22533,14342,14439,51272,22537,14346,14443,14348,14445,22574,51311,51280,22545,14354,14451,14356,14453,22582,51319,14360,14457,22586,51323,22588,51325,59454,88191,143488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [81984,57345,53250,28675,45124,20485,16390,8295,45128,20489,16394,8299,8204,16493,20590,45167,45136,20497,16402,8307,8212,16501,20598,45175,8216,16505,20602,45179,28732,53373,57470,82047,188544] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [81984,57345,53250,28675,45124,20485,16390,8295,45128,20489,16394,8299,8204,16493,20590,45167,45136,20497,16402,8307,8212,16501,20598,45175,8216,16505,20602,45179,28732,53373,57470,82047,188544] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4141932672 1 [75840,51201,51202,26627,47108,22533,22534,2151,38984,14345,14346,10283,10252,14445,14446,39023,38992,14353,14354,10291,10260,14453,14454,39031,2072,22649,22650,47163,26748,51325,51326,75903,86144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [86080,61505,49218,49220,49224,49232,25235,12949,12919,12953,13178,12891,37787,13180,13308,12701,12925,25373,49214,12830,86079] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,55297,55362,30723,43076,18437,18438,6247,43080,18441,18442,6251,6156,18541,18478,43119,43088,18449,6259,6164,18549,43127,6168,18553,19322,43131,30780,55421,55358,79999,141440] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,55297,55362,30723,43076,18437,18438,6247,43080,18441,18442,6251,6156,18541,18478,43119,43088,18449,6259,6164,18549,43127,6168,18553,19322,43131,30780,55421,55358,79999,141440] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 1717592064 1 [73792,49153,49154,49220,24581,24582,36936,12297,12298,12331,12397,12398,36944,12305,12306,12339,12405,12406,25239,24697,24698,24635,24987,12956,13212,49277,49278,73791] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [81984,53249,57410,45124,16389,45128,16393,2090,6539,8204,20589,45136,16401,6162,2579,20597,2710,6934,21015,17015,20601,9114,2107,43675,12348,9084,9212,57469,28734,2462,23070,81983,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [75840,51201,47106,22531,51268,26629,22534,2151,38984,14345,10250,14443,14348,10349,14382,39023,38992,14353,10258,14451,14356,10357,14390,39031,2072,22649,26746,51323,22588,47229,51262,75903,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [75840,51201,47106,22531,51268,26629,22534,2151,38984,14345,10250,14443,14348,10349,14382,39023,38992,14353,10258,14451,14356,10357,14390,39031,2072,22649,26746,51323,22588,47229,51262,75903,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window1_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 65793 1725980800 1 [69696,45057,45058,4099,40964,16389,16390,8295,45128,20489,20490,4139,8301,8302,32848,8209,8210,16915,4116,20597,20598,45175,4120,16505,16506,20539,17051,17052,5148,45181,45182,69695] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime1 : Local (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) 8 (![6,6,7,6] : Fin 4 → ℤ) 9 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window1_0
  · exact window1_1
  · exact window1_2
  · exact window1_3
  · exact window1_4
  · exact window1_5
  · exact window1_6
  · exact window1_7
  · exact window1_8
  · exact window1_9
  · exact window1_10
  · exact window1_11
  · exact window1_12
  · exact window1_13
  · exact window1_14
  · exact window1_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_0 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_1 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [28736,20481,16450,8195,16452,8197,4102,4199,16456,8201,4106,4203,4108,4205,8238,16495,16464,8209,4114,4211,4116,4213,8246,16503,4120,4217,8250,16507,8252,16509,20542,28799,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_2 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [28736,20481,16450,8195,16452,8197,4102,4199,16456,8201,4106,4203,4108,4205,8238,16495,16464,8209,4114,4211,4116,4213,8246,16503,4120,4217,8250,16507,8252,16509,20542,28799,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_3 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [26688,18433,18434,10243,14404,6149,6150,2151,14408,6153,6154,2155,2060,6253,6254,14447,14416,6161,6162,2163,2068,6261,6262,14455,2072,6265,6266,14459,10300,18557,18558,26751,59520] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_4 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [28736,20481,16450,8195,16452,8197,4102,4199,16456,8201,4106,4203,4108,4205,8238,16495,16464,8209,4114,4211,4116,4213,8246,16503,4120,4217,8250,16507,8252,16509,20542,28799,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_5 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [26688,18433,18434,10243,14404,6149,6150,2151,14408,6153,6154,2155,2060,6253,6254,14447,14416,6161,6162,2163,2068,6261,6262,14455,2072,6265,6266,14459,10300,18557,18558,26751,59520] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_6 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [26688,18433,18434,10243,14404,6149,6150,2151,14408,6153,6154,2155,2060,6253,6254,14447,14416,6161,6162,2163,2068,6261,6262,14455,2072,6265,6266,14459,10300,18557,18558,26751,59520] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window2_7 : Window (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 (@selector 3 7) := by
  exact byWindow _ _ _ _ _ _ 65793 2120771584 1 [24640,16385,16386,8195,16388,8197,8198,12360,4105,4106,4203,4108,4205,4206,12335,12368,4113,4114,4211,4116,4213,4214,12343,8313,8314,16507,8316,16509,16510,24639] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime2 : Local (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) 8 (![2,2,2] : Fin 3 → ℤ) 3 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 3), ∃ r ∈ range 8, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window2_0
  · exact window2_1
  · exact window2_2
  · exact window2_3
  · exact window2_4
  · exact window2_5
  · exact window2_6
  · exact window2_7

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1720384,1032257,1032258,1032260,1032264,344109,1032272,344467,688791,345050,344731,344923,344955,344988,344477,344605,344701,344126,344478,344606,1720383] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1964096,788481,1275970,100355,1275972,100357,587782,587879,1275976,100361,587786,587883,587788,587885,100398,1276015,1275984,100369,587794,587891,587796,587893,100406,1276023,587800,587897,100410,1276027,100412,1276029,788542,1964159,5877888] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [2009152,743425,1321026,55299,1321028,55301,632838,632935,1321032,55305,632842,632939,632844,632941,55342,1321071,1321040,55313,632850,632947,632852,632949,55350,1321079,632856,632953,55354,1321083,55356,1321085,743486,2009215,6328448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2252864,1077249,987138,188515,1564740,389125,299014,876647,1564744,389129,299018,876651,876556,299117,389230,1564783,1564752,389137,299026,876659,876564,299125,389238,1564791,876568,299129,389242,1564795,188444,987261,1077374,2252927,6946944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1855552,897025,1167426,208899,1167428,208901,479238,479335,1167432,208905,479242,479339,479244,479341,208942,1167471,1167440,208913,479250,479347,479252,479349,208950,1167479,479256,479353,208954,1167483,208956,1167485,897086,1855615,4792448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2099264,923649,1140738,34915,1411140,235525,452614,723047,1411144,235529,452618,723051,722956,452717,235630,1411183,1411152,235537,452626,723059,722964,452725,235638,1411191,722968,452729,235642,1411195,34844,1140861,923774,2099327,6332544] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2144320,878593,1185794,79971,1456196,190469,497670,768103,1456200,190473,497674,768107,768012,497773,190574,1456239,1456208,190481,497682,768115,768020,497781,190582,1456247,768024,497785,190586,1456251,79900,1185917,878718,2144383,6512768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [2388032,1212417,1122306,53347,1429508,253957,163846,1011815,1699912,524297,434186,741483,741388,434285,524398,1699951,1699920,524305,434194,741491,741396,434293,524406,1699959,1011736,163961,254074,1429627,53276,1122429,1212542,2388095,5787776] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1708096,1044545,1019970,1019972,1019976,307790,1019984,283027,49811,24630,25111,25175,615063,25497,49818,308186,25211,307867,332635,332667,332700,25628,307261,332189,356893,25213,454718,332190,258590,1708095] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1951808,776193,1288258,112643,1263684,88069,600070,575591,1263688,88073,600074,575595,575500,600173,88110,1263727,1263696,88081,512018,575603,575508,600181,1263735,575512,600185,88954,1263739,112700,1288317,776254,1951871,5965952] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1996864,731137,1333314,67587,1308740,43013,645126,620647,1308744,43017,645130,620651,620556,645229,43054,1308783,1308752,43025,602130,620659,620564,645237,1308791,620568,645241,43898,1308795,67644,1333373,731198,1996927,6371456] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2240576,1064961,974850,200803,1577028,401413,311302,864359,1552456,376841,286730,888939,888844,286829,376942,1552495,1552464,376849,286738,888947,888852,286837,376950,1552503,864280,311417,401530,1577083,200732,974973,1065086,2240639,6922368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [1843264,884737,1179714,1155140,196613,1155144,196617,245772,491629,860207,1155152,196625,712755,172435,49683,466964,491637,197398,197239,466968,491641,74394,123674,196667,959387,221852,1179773,295326,418334,172830,1843263] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288776 1 [2086976,911361,1128450,47203,1423428,247813,464902,710759,1398856,223241,440330,735339,735244,440429,223278,1398895,1398864,223249,440338,735347,735252,440437,223286,1398903,710680,465017,247930,1423483,47132,1128573,911422,2087039,4950144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 774383624 1 [2132032,866305,1173506,92259,1468484,202757,712742,1155111,1443912,178185,485386,780395,780300,485485,1443920,178193,485394,780403,780308,485493,178838,178807,1266327,755736,510073,202874,1468539,92188,1173629,866718,2132031] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window3_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 65793 786966664 1 [2375744,1200129,1110018,65635,1417220,241669,151558,1024103,1712200,536585,446474,729195,753676,421997,512046,1687599,1687632,512017,421906,753779,729108,446581,536694,1712247,1024024,151673,241786,1417339,65564,1110141,1200190,2375743] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime3 : Local (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) 8 (![287,309,234,162] : Fin 4 → ℤ) 168 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window3_0
  · exact window3_1
  · exact window3_2
  · exact window3_3
  · exact window3_4
  · exact window3_5
  · exact window3_6
  · exact window3_7
  · exact window3_8
  · exact window3_9
  · exact window3_10
  · exact window3_11
  · exact window3_12
  · exact window3_13
  · exact window3_14
  · exact window3_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [122944,73793,73794,73796,73800,24621,73808,24979,49815,25562,25243,25435,25467,25500,24989,25117,25213,24638,24990,25118,122943] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [127040,69633,77890,20483,77892,20485,28678,28775,77896,20489,28682,28779,28684,28781,20526,77935,77904,20497,28690,28787,28692,28789,20534,77943,28696,28793,20538,77947,20540,77949,69694,127103,286848] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [116800,79873,67650,30723,67652,30725,18438,18535,67656,30729,18442,18539,18444,18541,30766,67695,67664,30737,18450,18547,18452,18549,30774,67703,18456,18553,30778,67707,30780,67709,79934,116863,184448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [120896,63489,83970,26627,71748,14341,34822,22631,71752,14345,34826,22635,22540,34925,14446,71791,71760,14353,34834,22643,22548,34933,14454,71799,22552,34937,14458,71803,26684,84093,63614,120959,309376] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [135232,61441,86082,12291,86084,12293,36870,36967,86088,12297,36874,36971,36876,36973,12334,86127,86096,12305,36882,36979,36884,36981,12342,86135,36888,36985,12346,86139,12348,86141,61502,135295,368768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [139328,81921,65538,8195,90180,32773,16390,41063,90184,32777,16394,41067,40972,16493,32878,90223,90192,32785,16402,41075,40980,16501,32886,90231,40984,16505,32890,90235,8252,65661,82046,139391,401536] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [129088,92161,55298,18435,79940,43013,6150,30823,79944,43017,6154,30827,30732,6253,43118,79983,79952,43025,6162,30835,30740,6261,43126,79991,30744,6265,43130,79995,18492,55421,92286,129151,350336] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [133184,75777,96258,38915,59396,2053,22534,34919,84040,26633,47114,10347,10252,47213,26734,84079,84048,26641,47122,10355,10260,47221,26742,84087,34840,22649,2170,59515,39036,96381,75902,133247,301184] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [116800,79937,67650,67652,67656,6670,67664,12949,6806,6998,31255,12951,6745,12953,6682,6778,19322,12891,25243,13211,13212,19484,18845,19069,31517,67646,12702,116799] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [120896,63489,84034,26627,71748,14341,34822,22631,71752,14345,34826,22635,22540,34925,14382,71791,71760,14353,20498,22643,22548,34933,71799,22552,34937,15226,71803,26684,84093,63550,120959,301184] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [110656,73729,73794,61508,24581,61512,24585,24685,12814,61520,24593,24693,12950,13078,12919,25239,24697,12954,13210,12347,37275,12956,13212,13340,73853,73790,110655] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 774383616 1 [114752,57345,77826,20483,77892,20485,45094,4103,65608,8201,28682,28779,8204,28781,12302,65616,8209,28690,28787,28692,28789,8598,21111,45719,16408,41081,20602,77947,21148,77949,57758,114751,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [129088,55297,92226,18435,79940,6149,43014,30823,79944,6153,43018,30827,30732,43117,6190,79983,79952,6161,36882,30835,30740,43125,79991,30744,43129,7034,79995,18492,92285,55358,129151,374912] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [133184,75777,59394,2051,96324,38917,22534,34919,84040,26633,10250,47211,47116,10349,26734,84079,84048,26641,10258,47219,47124,10357,26742,84087,34840,22649,39034,96379,2108,59517,75902,133247,395392] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 1313359872 1 [122944,86017,49154,12291,86084,49157,12294,98343,73800,36873,36971,36876,36974,73808,36881,36979,36884,36982,74391,24600,12409,49274,86139,12348,49213,86142,122943] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window4_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 65793 854073504 1 [127040,69633,90114,32771,53252,4197,16390,41063,90184,32777,16396,41069,21006,28719,77904,20497,40978,16499,4116,53365,32886,90231,40984,16505,49819,32892,90237,32830,33310,5150,127039] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime4 : Local (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) 8 (![14,9,18,9] : Fin 4 → ℤ) 12 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window4_0
  · exact window4_1
  · exact window4_2
  · exact window4_3
  · exact window4_4
  · exact window4_5
  · exact window4_6
  · exact window4_7
  · exact window4_8
  · exact window4_9
  · exact window4_10
  · exact window4_11
  · exact window4_12
  · exact window4_13
  · exact window4_14
  · exact window4_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863311528 1 [38976,10241,26690,2147,26692,2149,14342,14439,26696,2153,14346,14443,14348,14445,2062,26735,26704,2161,14354,14451,14356,14453,2070,26743,14360,14457,2074,26747,2076,26749,10302,39039,135296] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [34880,14337,22594,2051,22596,2053,10246,10343,22600,2057,10250,10347,10252,10349,2094,22639,22608,2065,10258,10355,10260,10357,2102,22647,10264,10361,2106,22651,2108,22653,14398,34943,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [43072,14337,22530,6243,30788,2053,10246,18535,30792,2057,10250,18539,18444,10349,2158,30831,30800,2065,10258,18547,18452,10357,2166,30839,18456,10361,2170,30843,6172,22653,14462,43135,135296] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [34880,14337,22594,2051,22596,2053,10246,10343,22600,2057,10250,10347,10252,10349,2094,22639,22608,2065,10258,10355,10260,10357,2102,22647,10264,10361,2106,22651,2108,22653,14398,34943,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [43072,14337,22530,6243,30788,2053,10246,18535,30792,2057,10250,18539,18444,10349,2158,30831,30800,2065,10258,18547,18452,10357,2166,30839,18456,10361,2170,30843,6172,22653,14462,43135,135296] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [38976,18433,18434,2147,26692,6149,6150,14439,26696,6153,6154,14443,14348,6253,6254,26735,26704,6161,6162,14451,14356,6261,6262,26743,14360,6265,6266,26747,2076,18557,18558,39039,118912] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 3941132456 1 [47168,18433,26626,2147,26628,2149,6150,22631,34888,6153,14346,14443,14348,14445,6254,34927,34896,6161,14354,14451,14356,14453,6262,34935,22552,6265,2074,26747,2076,26749,18558,47231,116864] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [28736,20545,16450,16452,16456,16464,8851,4757,4727,4761,4986,4699,13211,4988,5116,4509,4733,8989,16446,4638,28735] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 2863311520 1 [36928,8193,28738,24644,4197,16390,12391,24648,4201,16394,12395,12300,16493,4110,24687,24656,4209,16402,12403,12308,16501,4118,24695,12312,16505,4122,24699,28797,8254,36991,131200] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [32832,12289,24642,4131,20548,16423,20552,12298,8204,12397,20560,12306,8723,8212,12405,21143,8216,12409,20539,4156,24701,12702,32831] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 774383624 1 [41024,12289,20482,8291,32836,4101,12294,45095,28744,8202,20587,20492,8301,28752,8210,20595,20500,8309,29335,16408,12409,4218,32891,8220,20605,12350,41023,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [32832,12289,24642,4131,20548,16423,20552,12298,8204,12397,20560,12306,8723,8212,12405,21143,8216,12409,20539,4156,24701,12702,32831] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288776 1 [41024,12289,20482,8291,32836,4101,12294,16487,28744,8202,20587,20492,8301,28783,28752,8210,20595,20500,8309,28791,16408,12409,4218,32891,8220,20605,12350,41087,118912] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 235407368 1 [36928,16385,16386,4195,28740,16423,24648,4105,4106,16491,4108,24656,4113,4114,16499,12308,4950,4151,21143,12312,8313,8314,28795,4124,8605,4733,4765,8606,8798,36927] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window5_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 65793 585638056 1 [45120,16385,24578,4195,24580,4197,4102,24679,36936,8201,16427,16396,12397,4622,12335,32848,4113,12306,16499,12308,16501,8310,36983,24600,4217,21147,4124,24701,12830,5150,45119] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime5 : Local (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) 8 (![7,5,5,2] : Fin 4 → ℤ) 3 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window5_0
  · exact window5_1
  · exact window5_2
  · exact window5_3
  · exact window5_4
  · exact window5_5
  · exact window5_6
  · exact window5_7
  · exact window5_8
  · exact window5_9
  · exact window5_10
  · exact window5_11
  · exact window5_12
  · exact window5_13
  · exact window5_14
  · exact window5_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [389184,233537,233538,233540,233544,77869,233552,78227,156311,78810,78491,78683,78715,78748,78237,78365,78461,77886,78238,78366,389183] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [452672,169985,297026,14339,297028,14341,141318,141415,297032,14345,141322,141419,141324,141421,14382,297071,297040,14353,141330,141427,141332,141429,14390,297079,141336,141433,14394,297083,14396,297085,170046,452735,1413248] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,198657,268290,14435,325700,43013,112646,170087,325704,43017,112650,170091,169996,112749,43118,325743,325712,43025,112658,170099,170004,112757,43126,325751,170008,112761,43130,325755,14364,268413,198782,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,198657,268290,14435,325700,43013,112646,170087,325704,43017,112650,170091,169996,112749,43118,325743,325712,43025,112658,170099,170004,112757,43126,325751,170008,112761,43130,325755,14364,268413,198782,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [446528,233473,233474,20483,290884,77829,77830,135271,290888,77833,77834,135275,135180,77933,77934,290927,290896,77841,77842,135283,135188,77941,77942,290935,135192,77945,77946,290939,20540,233597,233598,446591,1298560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [510016,227329,296962,14339,296964,14341,83974,198759,354376,71689,141322,141419,141324,141421,71790,354415,354384,71697,141330,141427,141332,141429,71798,354423,198680,84089,14458,297083,14460,297085,227454,510079,1218688] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [448576,165889,301122,18435,292932,10245,145414,137319,292936,10249,145418,137323,137228,145517,10286,292975,292944,10257,135186,137331,137236,145525,292983,137240,145529,11130,292987,18492,301181,165950,448639,1423488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [413760,200705,266306,258116,45061,258120,45065,8203,49164,110701,188463,258128,45073,4146,147507,37267,17043,102420,110709,45846,45687,102424,110713,45850,45115,213915,53916,266365,65950,111134,25374,413759] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65809 774383624 1 [477248,194561,264194,18531,329796,47109,155686,253991,321608,38921,108554,174187,174092,108653,321616,38929,108562,174195,174100,108661,39574,39543,283287,165912,116857,47226,329851,18460,264317,194974,477247,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108653,39022,321647,321616,38929,108562,174195,174100,108661,39030,321655,165912,116857,47226,329851,18460,264317,194686,477311,1450112] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [442432,229377,229378,16387,294980,81925,81926,131175,286792,73737,73738,139371,139276,73773,73838,286831,286800,73745,73746,139379,139284,73781,73846,286839,131096,82041,82042,295035,16444,229437,229502,442495,917632] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 65793 4075348096 1 [505920,223233,292866,10243,292868,10245,79878,202855,358472,75785,145418,137259,145420,137325,67694,350319,350288,67601,137234,145523,137236,145525,75894,358519,202776,79993,10298,292923,10364,292989,223358,505983,774272] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [448576,165889,301122,18435,292932,10245,145414,137319,292936,10249,145418,137323,137228,145517,10286,292975,292944,10257,135186,137331,137236,145525,292983,137240,145529,11130,292987,18492,301181,165950,448639,1423488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108653,39022,321647,321616,38929,108562,174195,174100,108661,39030,321655,165912,116857,47226,329851,18460,264317,194686,477311,1450112] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [413760,200705,266306,258116,45061,258120,45065,8203,49164,110701,188463,258128,45073,4146,147507,37267,17043,102420,110709,45846,45687,102424,110713,45850,45115,213915,53916,266365,65950,111134,25374,413759] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288776 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108653,38958,321647,321616,38929,108562,174195,174100,108661,38966,321655,165912,116857,47226,329851,18460,264317,194622,477311,1177728] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [442432,229377,229378,16387,294980,81925,81926,131175,286792,73737,73738,139371,139276,73837,73774,286831,286800,73745,73746,139379,139284,73845,73782,286839,131096,82041,82042,295035,16444,229501,229438,442495,917632] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241280 1 [505920,223233,292866,10243,292868,10245,79878,202855,358472,75785,145418,137323,145420,137325,67694,350319,350288,67601,137234,145523,137236,145525,75894,358519,202776,79993,10362,292987,10300,292989,223358,505983,1204352] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [380992,233537,233538,225348,225352,53838,225360,86675,37654,17238,25207,62103,17305,17306,54234,8795,78491,62299,25467,54171,16988,54172,9180,9212,86077,78237,70173,102462,53662,78366,380991] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [444480,161793,297026,14339,297028,14341,143366,133223,288840,6153,141322,141419,141324,141421,288879,288848,6161,141330,141427,141332,141429,6774,288887,133144,149625,14394,297083,14396,297085,161854,444543,1419392] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [409664,196609,262210,262212,49157,254024,40969,49547,106508,106605,180271,254032,40977,57364,106613,41750,139319,66199,98328,114809,8858,41754,221243,41595,50076,262269,115102,57886,25374,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65809 774383624 1 [473152,190465,260098,22627,325700,43013,383015,325704,43017,112650,170091,178188,104557,27022,317520,34833,104466,178291,170004,112757,43414,8823,318103,170008,112761,43130,325755,22556,260221,155710,35230,473151] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65813 168298496 1 [409664,196609,262210,49155,262212,139303,254024,40969,106506,106603,49549,41358,254032,40977,57362,106611,41814,205463,98328,114809,50074,262267,49820,262205,74142,57950,66398,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 65809 2867374216 1 [473152,190465,260098,22627,325700,43013,112646,170087,325704,43017,112650,170091,178188,104557,34862,317551,317520,34833,104466,178291,170004,112757,43126,325751,170008,112761,43066,325755,22556,260221,190526,473215,1173632] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 65809 180881536 1 [438336,225281,225282,12291,290884,77830,135271,290888,77833,135275,73740,70222,127023,282704,69649,69650,143475,135188,78485,77942,290935,135192,77945,78490,290939,12348,225341,225342,438335,49280] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window6_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 65793 585687168 1 [501824,219137,288770,6147,288772,6149,75782,206951,354376,71689,141322,141355,141324,141421,71790,354415,354384,71697,141330,141427,141332,141429,71798,354423,206872,75897,6202,288827,6204,288893,219198,501823,47232] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime6 : Local (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) 8 (![69,52,52,36,36] : Fin 5 → ℤ) 38 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window6_0
  · exact window6_1
  · exact window6_2
  · exact window6_3
  · exact window6_4
  · exact window6_5
  · exact window6_6
  · exact window6_7
  · exact window6_8
  · exact window6_9
  · exact window6_10
  · exact window6_11
  · exact window6_12
  · exact window6_13
  · exact window6_14
  · exact window6_15
  · exact window6_16
  · exact window6_17
  · exact window6_18
  · exact window6_19
  · exact window6_20
  · exact window6_21
  · exact window6_22
  · exact window6_23
  · exact window6_24
  · exact window6_25
  · exact window6_26
  · exact window6_27
  · exact window6_28
  · exact window6_29
  · exact window6_30
  · exact window6_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [10304,6209,6210,6212,6216,2093,6224,2451,4759,3034,2715,2907,2939,2972,2461,2589,2685,2110,2462,2590,10303] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [12352,4097,8258,8260,4102,4199,8264,4106,4203,4108,4205,8303,8272,4114,4211,4116,4213,8311,4120,4217,8315,8317,4158,12415,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [12352,4097,8258,8260,4102,4199,8264,4106,4203,4108,4205,8303,8272,4114,4211,4116,4213,8311,4120,4217,8315,8317,4158,12415,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [14400,6145,6146,2147,10308,2053,2054,6247,10312,2057,2058,6251,6156,2157,2158,10351,10320,2065,2066,6259,6164,2165,2166,10359,6168,2169,2170,10363,2076,6269,6270,14463,45184] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [12352,4097,8258,8260,4102,4199,8264,4106,4203,4108,4205,8303,8272,4114,4211,4116,4213,8311,4120,4217,8315,8317,4158,12415,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [14400,6145,6146,2147,10308,2053,2054,6247,10312,2057,2058,6251,6156,2157,2158,10351,10320,2065,2066,6259,6164,2165,2166,10359,6168,2169,2170,10363,2076,6269,6270,14463,45184] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [14400,6145,6146,2147,10308,2053,2054,6247,10312,2057,2058,6251,6156,2157,2158,10351,10320,2065,2066,6259,6164,2165,2166,10359,6168,2169,2170,10363,2076,6269,6270,14463,45184] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 3907577984 1 [16448,8193,8194,8196,8295,12360,4105,4106,4203,4108,4205,4206,12399,12368,4113,4114,4211,4116,4213,4214,12407,8216,8315,8317,8318,16511,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [10304,6209,6210,6212,6216,2093,6224,2451,4759,3034,2715,2907,2939,2972,2461,2589,2685,2110,2462,2590,10303] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [12352,4097,8258,12387,8260,4102,4103,8264,4106,4108,4205,8239,8272,4114,8595,4627,4116,4213,4120,4217,9115,8317,4158,12351] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [12352,4097,8258,12387,8260,4102,4103,8264,4106,4108,4205,8239,8272,4114,8595,4627,4116,4213,4120,4217,9115,8317,4158,12351] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [14400,6145,6146,2147,10308,8293,8294,10312,2057,2058,6251,6156,2445,2446,4111,10320,2065,2066,6259,6164,2709,2710,10903,6168,2169,2170,10363,2076,6557,6558,14399] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [12352,4097,8258,12387,8260,4102,4103,8264,4106,4108,4205,8239,8272,4114,8595,4627,4116,4213,4120,4217,9115,8317,4158,12351] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [14400,6145,6146,2147,10308,8293,8294,10312,2057,2058,6251,6156,2445,2446,4111,10320,2065,2066,6259,6164,2709,2710,10903,6168,2169,2170,10363,2076,6557,6558,14399] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [14400,6145,6146,2147,10308,8293,8294,10312,2057,2058,6251,6156,2445,2446,4111,10320,2065,2066,6259,6164,2709,2710,10903,6168,2169,2170,10363,2076,6557,6558,14399] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window7_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 (@selector 4 15) := by
  let M := @selector 4 15
  let S := (![0,1,2] : Fin 3 → Fin 4)
  let T := (![3,3,3] : Fin 3 → Fin 4)
  intro D py pn closed
  let co : List ℤ := [8,4,4,0,4,0,0,-4,6,2,2,-2,2,-2,-2,-6,6,2,2,-2,2,-2,-2,-6,4,0,0,-4,0,-4,-4,-8]
  let score := fun i : I => co[i.val]!
  have same : ∀ i : I, cf (![2,2,2,1] : Fin 4 → ℤ) 1 M i.val = score i := by decide +kernel
  change 0 ≤ ∑ i : I, cf (![2,2,2,1] : Fin 4 → ℤ) 1 M i.val * v D i.val
  simp_rw [same]
  by_cases hb13 : mask 13 ∈ D
  ·
    have hY : ∀ j : I, (73985:ℕ).testBit j.val=true → mask j.val ∈ D := by
      have h : ∀ j : I, (73985:ℕ).testBit j.val=true → knownY M S T 0 j=true ∨ j.val=13 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact py j h
      · simpa only [h] using (show mask 13 ∈ D from hb13)
    have hN : ∀ j : I, (15209088:ℕ).testBit j.val=true → mask j.val ∉ D := by
      have h : ∀ j : I, (15209088:ℕ).testBit j.val=true → knownN M S T 0 j=true := by decide +kernel
      intro j hj
      exact pn j (h j hj)
    let ts : Terms := [(8,.yes 0),(4,.lo 1),(4,.lo 2),(4,.lo 4),(4,.no 7),(6,.yes 8),(4,.no 9),(2,.lo 10),(4,.no 12),(2,.meet 13 11 9),(2,.meet 14 13 12),(6,.hi 15),(6,.yes 16),(2,.lo 17),(2,.lo 18),(2,.no 19),(2,.lo 20),(2,.no 21),(2,.no 22),(6,.no 23),(4,.lo 24),(4,.meet 27 13 9),(4,.hi 29),(4,.meet 30 13 12),(8,.hi 31),(10,.yes 13)]
    apply from_certificate _ _ D hY hN closed score 1 ts <;> decide +kernel
  ·
    have hY : ∀ j : I, (65793:ℕ).testBit j.val=true → mask j.val ∈ D := by
      have h : ∀ j : I, (65793:ℕ).testBit j.val=true → knownY M S T 0 j=true := by decide +kernel
      intro j hj
      exact py j (h j hj)
    have hN : ∀ j : I, (15213696:ℕ).testBit j.val=true → mask j.val ∉ D := by
      have h : ∀ j : I, (15213696:ℕ).testBit j.val=true → knownN M S T 0 j=true ∨ j.val=13 := by decide +kernel
      intro j hj
      rcases h j hj with h|h
      · exact pn j h
      · simpa only [h] using (show mask 13 ∉ D from hb13)
    let ts : Terms := [(8,.yes 0),(4,.lo 1),(4,.lo 2),(4,.lo 4),(4,.no 7),(6,.yes 8),(2,.lo 9),(4,.no 10),(2,.lo 12),(6,.yes 16),(2,.lo 17),(2,.lo 18),(2,.no 19),(2,.lo 20),(2,.no 21),(2,.no 22),(6,.no 23),(4,.lo 24),(2,.meet 27 14 10),(2,.meet 27 15 11),(4,.meet 29 15 13),(4,.meet 30 11 10),(8,.hi 31),(6,.no 13)]
    apply from_certificate _ _ D hY hN closed score 1 ts <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime7 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 0 (![2,2,2,1] : Fin 4 → ℤ) 1 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window7_0
  · exact window7_1
  · exact window7_2
  · exact window7_3
  · exact window7_4
  · exact window7_5
  · exact window7_6
  · exact window7_7
  · exact window7_8
  · exact window7_9
  · exact window7_10
  · exact window7_11
  · exact window7_12
  · exact window7_13
  · exact window7_14
  · exact window7_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1720384,1032257,1032258,1032260,1032264,344109,1032272,344467,688791,345050,344731,344923,344955,344988,344477,344605,344701,344126,344478,344606,1720383] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1855552,897025,1167426,208899,1167428,208901,479238,479335,1167432,208905,479242,479339,479244,479341,208942,1167471,1167440,208913,479250,479347,479252,479349,208950,1167479,479256,479353,208954,1167483,208956,1167485,897086,1855615,4792448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [2009152,743425,1321026,55299,1321028,55301,632838,632935,1321032,55305,632842,632939,632844,632941,55342,1321071,1321040,55313,632850,632947,632852,632949,55350,1321079,632856,632953,55354,1321083,55356,1321085,743486,2009215,6328448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2144320,1185793,878594,79971,1456196,497669,190470,768103,1456200,497673,190474,768107,768012,190573,497774,1456239,1456208,497681,190482,768115,768020,190581,497782,1456247,768024,190585,497786,1456251,79900,878717,1185918,2144383,6512768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863311528 1 [2201664,550913,1513538,137315,1513540,137317,825350,825447,1513544,137321,825354,825451,825356,825453,137230,1513583,1513552,137329,825362,825459,825364,825461,137238,1513591,825368,825465,137242,1513595,137244,1513597,550974,2201727,7704704] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 3972844744 1 [2336832,1378305,686082,272483,1648708,690181,2150,960615,1648712,690185,2154,960619,960524,2061,690286,1648751,1648720,690193,2162,960627,960532,2069,690294,1648759,960536,2073,690298,1648763,272412,686205,1378430,2336895,7282816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2490432,1224705,839682,426083,1802308,536581,151558,1114215,1802312,536585,151562,1114219,1114124,151661,536686,1802351,1802320,536593,151570,1114227,1114132,151669,536694,1802359,1114136,151673,536698,1802363,426012,839805,1224830,2490495,7897216] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4243122368 1 [2625600,1667073,1359874,401411,974852,16389,290918,1249383,1937480,978953,671754,286827,286732,671853,979054,1937519,1937488,978961,671762,286835,286740,671861,979062,1937527,1249304,290841,16506,974971,401532,1359997,1667198,2625663,6500480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1708096,1044545,1019970,1019972,1019976,307790,1019984,283027,49811,24630,25111,25175,615063,25497,49818,308186,25211,307867,332635,332667,332700,25628,307261,332189,356893,25213,454718,332190,258590,1708095] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [1843264,884737,1179714,221251,1155140,196613,1155144,196617,245772,491629,197134,884783,1155152,196625,1105971,466964,491637,197398,25239,466968,491641,197402,25243,1131419,221852,1179773,491934,295454,99102,1843263] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [1996864,731137,1333314,3170403,1308740,43013,602118,688135,1308744,43017,172074,1505291,552972,645229,43534,577583,1308752,43025,645138,621203,620564,645237,43670,1309207,620568,645241,43546,1309083,68252,1333373,731678,1996863,344192] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [2132032,1173505,866306,92259,1468484,510021,1941606,55335,1443912,485385,178186,780395,780300,178221,485774,1443920,485393,178194,780403,780308,178229,485782,1444503,755736,202873,510074,1468539,92188,866365,1173918,2132031] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [2189376,538625,1525826,2439267,1501252,149605,837638,688135,1501256,149609,837642,813068,837741,149518,1501231,1501264,149617,837650,1501587,813587,813076,837749,149526,813080,837753,149530,1502107,124956,1525885,538686,2189375,174208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65841 235670600 1 [2324544,1366017,673794,284771,1660996,702533,3670118,417799,1636424,677897,14442,972907,972812,659501,958478,284719,1636432,677905,14450,972915,972820,14357,678550,1636983,948248,10361,702586,1661051,284700,674461,1366430,2324543,338048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [2478144,1212417,827394,438371,1814596,557157,2097254,188455,1790024,524297,139274,1126507,1126412,1790032,524305,139282,1126515,1126420,139925,524950,139863,524919,1127063,1101848,163961,548986,1814651,438300,827805,1212830,2478143,712832] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window8_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 66305 15209664 1 [2613312,1654785,1347586,389123,962564,4101,303206,1261671,1949768,991305,254058,1777772,811055,1925200,966673,659474,299123,274452,684149,991350,1949815,1261592,4762,660123,389788,16445,967293,62109,304157,934430,721502,2613311] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime8 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 1 (![234,309,403,162] : Fin 4 → ℤ) 168 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window8_0
  · exact window8_1
  · exact window8_2
  · exact window8_3
  · exact window8_4
  · exact window8_5
  · exact window8_6
  · exact window8_7
  · exact window8_8
  · exact window8_9
  · exact window8_10
  · exact window8_11
  · exact window8_12
  · exact window8_13
  · exact window8_14
  · exact window8_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1720384,1032257,1032258,1032260,1032264,344109,1032272,344467,688791,345050,344731,344923,344955,344988,344477,344605,344701,344126,344478,344606,1720383] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [2009152,743425,1321026,55299,1321028,55301,632838,632935,1321032,55305,632842,632939,632844,632941,55342,1321071,1321040,55313,632850,632947,632852,632949,55350,1321079,632856,632953,55354,1321083,55356,1321085,743486,2009215,6328448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1855552,897025,1167426,208899,1167428,208901,479238,479335,1167432,208905,479242,479339,479244,479341,208942,1167471,1167440,208913,479250,479347,479252,479349,208950,1167479,479256,479353,208954,1167483,208956,1167485,897086,1855615,4792448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2144320,878593,1185794,79971,1456196,190469,497670,768103,1456200,190473,497674,768107,768012,497773,190574,1456239,1456208,190481,497682,768115,768020,497781,190582,1456247,768024,497785,190586,1456251,79900,1185917,878718,2144383,6512768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863311528 1 [2201664,550913,1513538,137315,1513540,137317,825350,825447,1513544,137321,825354,825451,825356,825453,137230,1513583,1513552,137329,825362,825459,825364,825461,137238,1513591,825368,825465,137242,1513595,137244,1513597,550974,2201727,7704704] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2490432,1224705,839682,426083,1802308,536581,151558,1114215,1802312,536585,151562,1114219,1114124,151661,536686,1802351,1802320,536593,151570,1114227,1114132,151669,536694,1802359,1114136,151673,536698,1802363,426012,839805,1224830,2490495,7897216] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 3972844744 1 [2336832,1378305,686082,272483,1648708,690181,2150,960615,1648712,690185,2154,960619,960524,2061,690286,1648751,1648720,690193,2162,960627,960532,2069,690294,1648759,960536,2073,690298,1648763,272412,686205,1378430,2336895,7282816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4209567904 1 [2625600,1359873,1667074,401411,974852,290917,16390,1249383,1937480,671753,978954,286827,286732,979053,671854,1937519,1937488,671761,978962,286835,286740,979061,671862,1937527,1249304,16505,290842,974971,401532,1667197,1359998,2625663,6500480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1708096,1044545,1019970,1019972,1019976,307790,1019984,283027,49811,24630,25111,25175,615063,25497,49818,308186,25211,307867,332635,332667,332700,25628,307261,332189,356893,25213,454718,332190,258590,1708095] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [1996864,731137,1333314,3170403,1308740,43013,602118,688135,1308744,43017,172074,1505291,552972,645229,43534,577583,1308752,43025,645138,621203,620564,645237,43670,1309207,620568,645241,43546,1309083,68252,1333373,731678,1996863,344192] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [1843264,884737,1179714,221251,1155140,196613,1155144,196617,245772,491629,197134,884783,1155152,196625,1105971,466964,491637,197398,25239,466968,491641,197402,25243,1131419,221852,1179773,491934,295454,99102,1843263] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [2132032,866305,1173506,92259,1468484,1941605,510022,55335,1443912,178185,485386,780395,780300,485773,178222,1443920,178193,485394,780403,780308,485781,178230,1444503,755736,510073,202874,1468539,92188,1173917,866366,2132031] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [2189376,538625,1525826,2439267,1501252,149605,837638,688135,1501256,149609,837642,813068,837741,149518,1501231,1501264,149617,837650,1501587,813587,813076,837749,149526,813080,837753,149530,1502107,124956,1525885,538686,2189375,174208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [2478144,1212417,827394,438371,1814596,557157,2097254,188455,1790024,524297,139274,1126507,1126412,1790032,524305,139282,1126515,1126420,139925,524950,139863,524919,1127063,1101848,163961,548986,1814651,438300,827805,1212830,2478143,712832] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65841 235670600 1 [2324544,1366017,673794,284771,1660996,702533,3670118,417799,1636424,677897,14442,972907,972812,659501,958478,284719,1636432,677905,14450,972915,972820,14357,678550,1636983,948248,10361,702586,1661051,284700,674461,1366430,2324543,338048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window9_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 66817 15209120 1 [2613312,1347585,1654786,389123,962564,303205,4102,1261671,1949768,249961,991306,1781868,164365,647758,1925200,659473,966674,299123,274452,991349,684150,1949815,1261592,4633,660059,12924,377500,107037,1548957,1045086,304158,2613311] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime9 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 2 (![309,234,403,162] : Fin 4 → ℤ) 168 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window9_0
  · exact window9_1
  · exact window9_2
  · exact window9_3
  · exact window9_4
  · exact window9_5
  · exact window9_6
  · exact window9_7
  · exact window9_8
  · exact window9_9
  · exact window9_10
  · exact window9_11
  · exact window9_12
  · exact window9_13
  · exact window9_14
  · exact window9_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [71744,43073,43074,43076,43080,14381,43088,14739,29335,15322,15003,15195,15227,15260,14749,14877,14973,14398,14750,14878,71743] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [88128,43009,43010,2147,59460,14341,14342,30823,59464,14345,14346,30827,30732,14445,14446,59503,59472,14353,14354,30835,30740,14453,14454,59511,30744,14457,14458,59515,2076,43133,43134,88191,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [86080,28673,57410,57412,28678,28775,57416,28682,28779,28684,28781,57455,57424,28690,28787,28692,28789,57463,28696,28793,57467,57469,28734,86143,286848] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,49153,36866,8291,65604,20485,8198,36967,65608,20489,8202,36971,36876,8301,20590,65647,65616,20497,8210,36979,36884,8309,20598,65655,36888,8313,20602,65659,8220,36989,49278,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,49153,36866,8291,65604,20485,8198,36967,65608,20489,8202,36971,36876,8301,20590,65647,65616,20497,8210,36979,36884,8309,20598,65655,36888,8313,20602,65659,8220,36989,49278,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4176013440 1 [102464,57345,57346,12291,45060,45159,73800,28681,28682,16491,16396,28781,28782,73839,73808,28689,28690,16499,16404,28789,28790,73847,45080,45179,12412,57469,57470,102527,249984] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [69696,45121,41026,41028,41032,4622,4143,41040,4755,4758,8982,12823,12887,5017,8858,9178,21147,13147,4987,13212,5148,8253,4509,16925,12925,36926,8606,69695] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [86080,40961,40962,4195,61508,16453,16454,77863,57416,12297,12298,32875,57424,12305,12306,32883,49815,28696,16505,16506,61563,4124,12925,8861,13181,9117,21086,21342,86079] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [84032,26625,59458,51299,55364,2149,30726,55368,2153,30730,26636,30829,2062,55343,55376,2161,30738,28723,27027,27155,26644,30837,2070,26648,30841,2074,56219,2108,59517,26686,84031,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [92224,47105,34818,10339,67652,22597,73830,14375,63560,18441,6154,39019,38924,6189,18830,63568,18449,6162,39027,38932,6197,18838,64151,34840,10361,22650,67707,10268,34877,47518,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [92224,47105,34818,10339,67652,22597,73830,14375,63560,18441,6154,39019,38924,6189,18830,63568,18449,6162,39027,38932,6197,18838,64151,34840,10361,22650,67707,10268,34877,47518,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window10_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 67329 15208672 1 [100416,55297,55298,10243,43012,2149,2150,47207,75848,30793,30794,14379,71788,34863,71760,26641,26642,18547,14356,30837,30838,75895,47128,38971,10908,27261,27293,3101,53854,3102,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime10 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 3 (![11,11,14,6] : Fin 4 → ℤ) 7 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window10_0
  · exact window10_1
  · exact window10_2
  · exact window10_3
  · exact window10_4
  · exact window10_5
  · exact window10_6
  · exact window10_7
  · exact window10_8
  · exact window10_9
  · exact window10_10
  · exact window10_11
  · exact window10_12
  · exact window10_13
  · exact window10_14
  · exact window10_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1720384,1032257,1032258,1032260,1032264,344109,1032272,344467,688791,345050,344731,344923,344955,344988,344477,344605,344701,344126,344478,344606,1720383] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [2009152,743425,1321026,55299,1321028,55301,632838,632935,1321032,55305,632842,632939,632844,632941,55342,1321071,1321040,55313,632850,632947,632852,632949,55350,1321079,632856,632953,55354,1321083,55356,1321085,743486,2009215,6328448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863311528 1 [2201664,550913,1513538,137315,1513540,137317,825350,825447,1513544,137321,825354,825451,825356,825453,137230,1513583,1513552,137329,825362,825459,825364,825461,137238,1513591,825368,825465,137242,1513595,137244,1513597,550974,2201727,7704704] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2490432,1224705,839682,426083,1802308,536581,151558,1114215,1802312,536585,151562,1114219,1114124,151661,536686,1802351,1802320,536593,151570,1114227,1114132,151669,536694,1802359,1114136,151673,536698,1802363,426012,839805,1224830,2490495,7897216] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [1855552,897025,1167426,208899,1167428,208901,479238,479335,1167432,208905,479242,479339,479244,479341,208942,1167471,1167440,208913,479250,479347,479252,479349,208950,1167479,479256,479353,208954,1167483,208956,1167485,897086,1855615,4792448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [2144320,878593,1185794,79971,1456196,190469,497670,768103,1456200,190473,497674,768107,768012,497773,190574,1456239,1456208,190481,497682,768115,768020,497781,190582,1456247,768024,497785,190586,1456251,79900,1185917,878718,2144383,6512768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 3937053352 1 [2336832,686081,1378306,272483,1648708,2149,690182,960615,1648712,2153,690186,960619,960524,690285,2062,1648751,1648720,2161,690194,960627,960532,690293,2070,1648759,960536,690297,2074,1648763,272412,1378429,686206,2336895,7282816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [2625600,1359873,974850,290915,1667076,401413,16390,1249383,1937480,671753,286730,979051,978956,286829,671854,1937519,1937488,671761,286738,979059,978964,286837,671862,1937527,1249304,16505,401530,1667195,290844,974973,1359998,2625663,6500480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [1708096,1044545,1019970,1019972,1019976,307790,1019984,283027,49811,24630,25111,25175,615063,25497,49818,308186,25211,307867,332635,332667,332700,25628,307261,332189,356893,25213,454718,332190,258590,1708095] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [1996864,731137,1333314,3170403,1308740,43013,602118,688135,1308744,43017,172074,1505291,552972,645229,43534,577583,1308752,43025,645138,621203,620564,645237,43670,1309207,620568,645241,43546,1309083,68252,1333373,731678,1996863,344192] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [2189376,538625,1525826,2439267,1501252,149605,837638,688135,1501256,149609,837642,813068,837741,149518,1501231,1501264,149617,837650,1501587,813587,813076,837749,149526,813080,837753,149530,1502107,124956,1525885,538686,2189375,174208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65809 235407464 1 [2478144,1212417,827394,438371,1814596,557157,2097254,188455,1790024,524297,139274,1126507,1126412,1790032,524305,139282,1126515,1126420,139925,524950,139863,524919,1127063,1101848,163961,548986,1814651,438300,827805,1212830,2478143,712832] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [1843264,884737,1179714,221251,1155140,196613,1155144,196617,245772,491629,197134,884783,1155152,196625,1105971,466964,491637,197398,25239,466968,491641,197402,25243,1131419,221852,1179773,491934,295454,99102,1843263] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [2132032,866305,1173506,92259,1468484,1941605,510022,55335,1443912,178185,485386,780395,780300,485773,178222,1443920,178193,485394,780403,780308,485781,178230,1444503,755736,510073,202874,1468539,92188,1173917,866366,2132031] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65873 235538984 1 [2324544,673793,1366018,284771,1660996,3670117,702534,417799,1636424,14441,677898,972907,972812,958477,659502,284719,1636432,14449,677906,972915,972820,678549,14358,1636951,948248,702585,10362,1661051,284700,1366429,674462,2324543,338048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window11_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 69889 15206024 1 [2613312,1347585,962562,303203,1654788,389125,4102,1261671,1949768,237673,1794154,991308,16429,795149,1925200,659473,274450,991347,966676,299125,684150,1949815,1261592,4761,389786,123483,660091,873115,660125,1045022,304222,2613311] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime11 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 4 (![309,403,234,162] : Fin 4 → ℤ) 168 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window11_0
  · exact window11_1
  · exact window11_2
  · exact window11_3
  · exact window11_4
  · exact window11_5
  · exact window11_6
  · exact window11_7
  · exact window11_8
  · exact window11_9
  · exact window11_10
  · exact window11_11
  · exact window11_12
  · exact window11_13
  · exact window11_14
  · exact window11_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [71744,43073,43074,43076,43080,14381,43088,14739,29335,15322,15003,15195,15227,15260,14749,14877,14973,14398,14750,14878,71743] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [86080,28673,57410,57412,28678,28775,57416,28682,28779,28684,28781,57455,57424,28690,28787,28692,28789,57463,28696,28793,57467,57469,28734,86143,286848] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,49153,36866,8291,65604,20485,8198,36967,65608,20489,8202,36971,36876,8301,20590,65647,65616,20497,8210,36979,36884,8309,20598,65655,36888,8313,20602,65659,8220,36989,49278,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [88128,43009,43010,2147,59460,14341,14342,30823,59464,14345,14346,30827,30732,14445,14446,59503,59472,14353,14354,30835,30740,14453,14454,59511,30744,14457,14458,59515,2076,43133,43134,88191,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,36865,49154,8291,65604,8197,20486,36967,65608,8201,20490,36971,36876,20589,8302,65647,65616,8209,20498,36979,36884,20597,8310,65655,36888,20601,8314,65659,8220,49277,36990,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 3974686848 1 [102464,57345,45058,57348,12293,45159,73800,28681,16394,28779,28684,16493,28782,73839,73808,28689,16402,28787,28692,16501,28790,73847,45080,12410,57467,45181,57470,102527,249984] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [69696,45121,41026,41028,41032,4622,4143,41040,4755,4758,8982,12823,12887,5017,8858,9178,21147,13147,4987,13212,5148,8253,4509,16925,12925,36926,8606,69695] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [84032,26625,59458,51299,55364,2149,30726,55368,2153,30730,26636,30829,2062,55343,55376,2161,30738,28723,27027,27155,26644,30837,2070,26648,30841,2074,56219,2108,59517,26686,84031,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [92224,47105,34818,10339,67652,22597,73830,14375,63560,18441,6154,39019,38924,6189,18830,63568,18449,6162,39027,38932,6197,18838,64151,34840,10361,22650,67707,10268,34877,47518,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [86080,40961,40962,4195,61508,16453,16454,77863,57416,12297,12298,32875,57424,12305,12306,32883,49815,28696,16505,16506,61563,4124,12925,8861,13181,9117,21086,21342,86079] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [92224,34817,47106,10339,67652,73829,22598,14375,63560,6153,18442,39019,38924,18829,6190,63568,6161,18450,39027,38932,18837,6198,64151,34840,22649,10362,67707,10268,47517,34878,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window12_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 70401 15205576 1 [100416,55297,43010,2147,55300,10245,2150,47207,75848,30793,32874,30796,14381,27150,47151,71760,26641,14354,30835,26644,18549,30838,75895,8216,10906,15003,39964,3101,14878,42078,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime12 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 5 (![11,14,11,6] : Fin 4 → ℤ) 7 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window12_0
  · exact window12_1
  · exact window12_2
  · exact window12_3
  · exact window12_4
  · exact window12_5
  · exact window12_6
  · exact window12_7
  · exact window12_8
  · exact window12_9
  · exact window12_10
  · exact window12_11
  · exact window12_12
  · exact window12_13
  · exact window12_14
  · exact window12_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [71744,43073,43074,43076,43080,14381,43088,14739,29335,15322,15003,15195,15227,15260,14749,14877,14973,14398,14750,14878,71743] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [86080,28673,57410,57412,28678,28775,57416,28682,28779,28684,28781,57455,57424,28690,28787,28692,28789,57463,28696,28793,57467,57469,28734,86143,286848] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,36865,49154,8291,65604,8197,20486,36967,65608,8201,20490,36971,36876,20589,8302,65647,65616,8209,20498,36979,36884,20597,8310,65655,36888,20601,8314,65659,8220,49277,36990,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [79936,34817,51266,6147,51268,6149,22534,22631,51272,6153,22538,22635,22540,22637,6190,51311,51280,6161,22546,22643,22548,22645,6198,51319,22552,22649,6202,51323,6204,51325,34878,79999,225408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [94272,36865,49154,8291,65604,8197,20486,36967,65608,8201,20490,36971,36876,20589,8302,65647,65616,8209,20498,36979,36884,20597,8310,65655,36888,20601,8314,65659,8220,49277,36990,94335,290944] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [88128,43009,43010,2147,59460,14341,14342,30823,59464,14345,14346,30827,30732,14445,14446,59503,59472,14353,14354,30835,30740,14453,14454,59511,30744,14457,14458,59515,2076,43133,43134,88191,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 3941132416 1 [102464,45057,57346,57348,12294,45159,73800,16393,28682,28779,28684,28781,16494,73839,73808,16401,28690,28787,28692,28789,16502,73847,45080,12409,57467,57469,45182,102527,249984] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [69696,45121,41026,41028,41032,4622,4143,41040,4755,4758,8982,12823,12887,5017,8858,9178,21147,13147,4987,13212,5148,8253,4509,16925,12925,36926,8606,69695] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572662312 1 [84032,26625,59458,51299,55364,2149,30726,55368,2153,30730,26636,30829,2062,55343,55376,2161,30738,28723,27027,27155,26644,30837,2070,26648,30841,2074,56219,2108,59517,26686,84031,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [92224,34817,47106,10339,67652,73829,22598,14375,63560,6153,18442,39019,38924,18829,6190,63568,6161,18450,39027,38932,18837,6198,64151,34840,22649,10362,67707,10268,47517,34878,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [77888,32769,53314,8259,49220,4101,49224,4105,8202,8235,12300,24685,4622,32815,49232,4113,20498,61491,20500,24693,4886,4759,20504,24697,4634,4763,45979,8860,53373,24990,8734,77887] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [92224,34817,47106,10339,67652,73829,22598,14375,63560,6153,18442,39019,38924,18829,6190,63568,6161,18450,39027,38932,18837,6198,64151,34840,22649,10362,67707,10268,47517,34878,92223,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [86080,40961,40962,4195,61508,16453,16454,77863,57416,12297,12298,32875,57424,12305,12306,32883,49815,28696,16505,16506,61563,4124,12925,8861,13181,9117,21086,21342,86079] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window13_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 70913 15205032 1 [100416,43009,55298,2147,55300,2149,10246,47207,75848,32873,30794,30796,12813,14382,61487,71760,14353,26642,30835,26644,30837,18550,75895,8216,10905,14939,14877,39933,42014,3166,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime13 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 6 (![14,11,11,6] : Fin 4 → ℤ) 7 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window13_0
  · exact window13_1
  · exact window13_2
  · exact window13_3
  · exact window13_4
  · exact window13_5
  · exact window13_6
  · exact window13_7
  · exact window13_8
  · exact window13_9
  · exact window13_10
  · exact window13_11
  · exact window13_12
  · exact window13_13
  · exact window13_14
  · exact window13_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_0 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [92224,55361,55362,55364,55368,18477,55376,18835,37527,19418,19099,19291,19323,19356,18845,18973,19069,18494,18846,18974,92223] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_1 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,40961,69698,4099,69700,4101,32774,32871,69704,4105,32778,32875,32780,32877,4142,69743,69712,4113,32786,32883,32788,32885,4150,69751,32792,32889,4154,69755,4156,69757,41022,106623,327808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_2 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [98368,49153,61506,12291,61508,12293,24582,24679,61512,12297,24586,24683,24588,24685,12334,61551,61520,12305,24594,24691,24596,24693,12342,61559,24600,24697,12346,61563,12348,61565,49214,98431,245888] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_3 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [112704,47105,63490,2147,75844,10245,26630,39015,75848,10249,26634,39019,38924,26733,10350,75887,75856,10257,26642,39027,38932,26741,10358,75895,38936,26745,10362,75899,2076,63613,47230,112767,340096] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_4 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,40961,69698,4099,69700,4101,32774,32871,69704,4105,32778,32875,32780,32877,4142,69743,69712,4113,32786,32883,32788,32885,4150,69751,32792,32889,4154,69755,4156,69757,41022,106623,327808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_5 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [120896,55297,55298,10339,84036,18437,18438,47207,84040,18441,18442,47211,47116,18541,18542,84079,84048,18449,18450,47219,47124,18549,18550,84087,47128,18553,18554,84091,10268,55421,55422,120959,372864] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_6 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [112704,63489,47106,2147,75844,26629,10246,39015,75848,26633,10250,39019,38924,10349,26734,75887,75856,26641,10258,39027,38932,10357,26742,75895,38936,10361,26746,75899,2076,47229,63614,112767,340096] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_7 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4209567904 1 [127040,61441,77826,12291,61444,4197,12294,53351,90184,24585,40970,24683,24588,41069,24686,90223,90192,24593,40978,24691,24596,41077,24694,90231,53272,12409,4122,61563,12412,77949,61566,127103,307328] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_8 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [86080,61505,49218,49220,49224,49232,25235,12949,12919,12953,13178,12891,37787,13180,13308,12701,12925,25373,49214,12830,86079] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_9 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572662304 1 [100416,34817,75842,10307,63556,2149,4102,45095,63560,2153,38922,26667,16396,39021,2062,63568,2161,38930,36915,26644,39029,2070,53911,26648,39033,2074,53307,11163,10908,75901,35230,100415,6272] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_10 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [92224,43009,67650,18499,55364,6149,12326,30759,55368,6153,24586,12331,30829,6670,18447,55376,6161,18450,6195,18452,30837,6934,55959,18456,30841,6938,55355,19100,67709,43422,92223] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_11 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 11) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [106560,40961,57346,8291,81988,16453,32838,81959,69704,4105,20490,45163,69712,4113,20498,45171,40980,16437,4950,20535,49815,32792,32889,16506,82043,8220,32829,4733,21149,41566,106559] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_12 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 12) := by
  exact byWindow _ _ _ _ _ _ 65821 572662304 1 [100416,34817,75842,10307,63556,2149,4102,45095,63560,2153,38922,26667,16396,39021,2062,63568,2161,38930,36915,26644,39029,2070,53911,26648,39033,2074,53307,11163,10908,75901,35230,100415,6272] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_13 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 13) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [114752,49153,49154,16483,90180,24645,24646,40999,77896,12297,12298,53355,53260,12333,12334,77871,77904,12305,12306,53363,8244,41015,40984,24697,24698,90235,16412,13181,37789,50014,114751,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_14 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 14) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [106560,57345,40962,8291,81988,32837,16454,61479,69704,20489,4106,45163,20526,69712,20497,4114,45171,24596,16405,21334,41015,29335,32792,16505,32890,82043,8220,41629,12350,45662,106559] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window14_15 : Window (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 (@selector 4 15) := by
  exact byWindow _ _ _ _ _ _ 71425 15204512 1 [120896,55297,71682,6147,55300,10341,6150,59495,96328,30793,47178,18475,30796,34861,18478,84015,84048,18449,34834,30835,18452,47221,30838,96375,8218,7196,24637,48157,54238,3102,120895] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime14 : Local (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) 7 (![16,12,16,6] : Fin 4 → ℤ) 9 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 4), ∃ r ∈ range 16, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window14_0
  · exact window14_1
  · exact window14_2
  · exact window14_3
  · exact window14_4
  · exact window14_5
  · exact window14_6
  · exact window14_7
  · exact window14_8
  · exact window14_9
  · exact window14_10
  · exact window14_11
  · exact window14_12
  · exact window14_13
  · exact window14_14
  · exact window14_15

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [30784,18433,18498,6147,18500,6149,6150,6247,18504,6153,6154,6251,6156,6253,6190,18543,18512,6161,6162,6259,6164,6261,6198,18551,6168,6265,6202,18555,6204,18557,18494,30847,61568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [34880,14337,22594,2051,22596,2053,10246,10343,22600,2057,10250,10347,10252,10349,2094,22639,22608,2065,10258,10355,10260,10357,2102,22647,10264,10361,2106,22651,2108,22653,14398,34943,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [34880,22529,14338,2051,22596,10245,2054,10343,22600,10249,2058,10347,10252,2157,10350,22639,22608,10257,2066,10355,10260,2165,10358,22647,10264,2169,10362,22651,2108,14461,22654,34943,100480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [36928,12289,24642,24644,12294,12391,24648,12298,12395,12300,12397,24687,24656,12306,12403,12308,12405,24695,12312,12409,24699,24701,12350,36991,123008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 3972581504 1 [36928,24577,12290,24644,12293,12391,24648,12297,12395,12300,12398,24687,24656,12305,12403,12308,12406,24695,12312,12410,24699,12413,24702,36991,110720] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [41024,20481,16386,4195,28740,8197,4102,16487,28744,8201,4106,16491,16396,4205,8302,28783,28752,8209,4114,16499,16404,4213,8310,28791,16408,4217,8314,28795,4124,16509,20606,41087,127104] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4243122368 1 [41024,28673,20482,8195,16388,4101,4198,16487,28744,16393,8202,4203,4108,8301,16494,28783,28752,16401,8210,4211,4116,8309,16502,28791,16408,4121,4218,16507,8316,20605,28798,41087,98432] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [30784,18433,18498,18531,18500,6149,18504,6153,6156,6253,18512,6161,6803,6164,6261,6806,6679,6807,6168,6265,7066,12699,6779,6204,18557,18494,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [34880,14337,22594,30819,22596,2053,8198,10279,22600,2057,6154,2059,10252,10349,2062,22608,2065,10258,10771,10260,10357,2710,23063,10264,10361,2682,2683,21147,2108,22653,14398,34879,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65809 235407424 3 [104512,67585,43010,6147,67652,10245,88166,67656,30729,6154,30827,10252,67664,30737,6162,30835,10260,6805,10902,6743,17015,45719,30744,6265,30842,67707,6812,8605,14973,21373,67998,104511,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [36928,12289,24642,24644,12294,12391,24648,12298,12395,12300,12397,24687,24656,12306,12403,12308,12405,24695,12312,12409,24699,24701,12350,36991,123008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65809 3435710592 1 [36928,24577,12290,24644,12293,12391,24648,12297,12395,12300,12398,24687,24656,12305,12403,12308,12406,24695,12312,12410,24699,12349,24702,36991,98432] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265032 1 [41024,20481,16386,4195,28740,8197,4102,16487,28744,8201,4106,16491,16396,4141,8302,28783,28752,8209,4114,16499,16404,4149,8310,28791,16408,4217,8314,28795,4124,16445,20606,41087,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 65793 4041793728 1 [41024,28673,20482,8195,16388,4101,4198,16487,28744,16393,8202,4139,4108,8301,16494,28783,28752,16401,8210,4211,4116,8309,16502,28791,16408,4121,4154,16443,8316,20605,28798,41087,73856] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [30784,18433,18498,6147,18500,6149,6150,6247,18504,6153,6154,6251,6156,6253,6190,18543,18512,6161,6162,6259,6164,6261,6198,18551,6168,6265,6202,18555,6204,18557,18494,30847,61568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [34880,14337,22594,2051,22596,2053,10246,10343,22600,2057,10250,10347,10252,10349,2094,22639,22608,2065,10258,10355,10260,10357,2102,22647,10264,10361,2106,22651,2108,22653,14398,34943,102528] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [34880,22529,14338,2051,22596,10245,2054,10343,22600,10249,2058,10347,10252,2157,10350,22639,22608,10257,2066,10355,10260,2165,10358,22647,10264,2169,10362,22651,2108,14461,22654,34943,100480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [36928,12289,24642,36963,24644,12294,12295,24648,12298,12300,12397,24623,24656,12306,24979,12819,12308,12405,12312,12409,25499,24701,12350,36927] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65809 2894628992 1 [36928,24577,12290,24644,12293,12391,24648,12297,12395,12300,12334,24687,24656,12305,12403,12308,12342,24695,12312,12410,24699,12413,24638,36991,61568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288776 1 [41024,20481,16386,4195,28740,8197,4102,16487,28744,8201,4106,16491,16396,4205,8238,28783,28752,8209,4114,16499,16404,4213,8246,28791,16408,4217,8314,28795,4124,16509,20542,41087,90240] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 65793 3974686912 1 [41024,28673,20482,8195,16388,4101,4198,16487,28744,16393,8202,4203,4108,8301,16494,28783,28752,16401,8210,4211,4116,8309,16502,28791,16408,4121,4218,16507,8252,20605,28798,41087,90240] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [30784,18497,18498,18500,18504,6189,18512,6547,12951,7130,6811,7003,7035,7068,6557,6685,6781,6206,6558,6686,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [30784,18433,18498,18531,18500,6149,18504,6153,6156,6253,18512,6161,6803,6164,6261,6806,6679,6807,6168,6265,7066,12699,6779,6204,18557,18494,30783] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [34880,14337,22594,30819,22596,2053,8198,10279,22600,2057,6154,2059,10252,10349,2062,22608,2065,10258,10771,10260,10357,2710,23063,10264,10361,2682,2683,21147,2108,22653,14398,34879,4224] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65809 235407424 3 [104512,67585,43010,6147,67652,10245,88166,67656,30729,6154,30827,10252,67664,30737,6162,30835,10260,6805,10902,6743,17015,45719,30744,6265,30842,67707,6812,8605,14973,21373,67998,104511,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65813 168298528 1 [36928,12289,24642,24644,24677,12294,24648,12298,12395,12300,12685,12335,24656,12306,12403,12308,12949,24631,12312,12409,24699,24637,12350,36927] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 65809 147328128 1 [36928,24577,12290,24644,12293,12391,24648,12297,12394,12395,12300,24623,24656,12305,12403,12308,12406,24695,12312,12922,24699,12349,24638,36927] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 65809 180881544 1 [41024,20481,16386,4195,28740,8197,4102,16487,28744,8201,4106,16491,12300,4142,4686,28719,28752,8209,4114,16499,16404,4149,8310,28791,16408,4217,8250,28795,4124,16445,20542,41023] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window15_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 65793 15261888 1 [41024,28673,20482,8195,16388,4101,4198,16487,28744,12297,8202,4108,8301,16494,28783,28752,16401,8210,4211,4116,8309,16502,28791,5084,5116,4637,17437,20542,9182,41023] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime15 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 0 (![3,5,6,3,3] : Fin 5 → ℤ) 3 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window15_0
  · exact window15_1
  · exact window15_2
  · exact window15_3
  · exact window15_4
  · exact window15_5
  · exact window15_6
  · exact window15_7
  · exact window15_8
  · exact window15_9
  · exact window15_10
  · exact window15_11
  · exact window15_12
  · exact window15_13
  · exact window15_14
  · exact window15_15
  · exact window15_16
  · exact window15_17
  · exact window15_18
  · exact window15_19
  · exact window15_20
  · exact window15_21
  · exact window15_22
  · exact window15_23
  · exact window15_24
  · exact window15_25
  · exact window15_26
  · exact window15_27
  · exact window15_28
  · exact window15_29
  · exact window15_30
  · exact window15_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [669760,247809,440386,18435,440388,18437,210950,211047,440392,18441,210954,211051,210956,211053,18478,440431,440400,18449,210962,211059,210964,211061,18486,440439,210968,211065,18490,440443,18492,440445,247870,669823,2109568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [714816,395265,292866,26723,485444,165893,63494,256103,485448,165897,63498,256107,256012,63597,165998,485487,485456,165905,63506,256115,256020,63605,166006,485495,256024,63609,166010,485499,26652,292989,395390,714879,2171008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [569408,348161,340034,118787,340036,118789,110598,110695,340040,118793,110602,110699,110604,110701,118830,340079,340048,118801,110610,110707,110612,110709,118838,340087,110616,110713,118842,340091,118844,340093,348222,569471,1106048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [614464,294913,393218,73731,385092,65541,163846,155751,385096,65545,163850,155755,155660,163949,65646,385135,385104,65553,163858,155763,155668,163957,65654,385143,155672,163961,65658,385147,73788,393341,295038,614527,1695872] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [665664,243713,444418,22531,436292,14341,215046,206951,436296,14345,215050,206955,206860,215149,14446,436335,436304,14353,215058,206963,206868,215157,14454,436343,206872,215161,14458,436347,22588,444541,243838,665727,1951872] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [710720,391169,288770,30819,489476,169989,67590,252007,481352,161801,59402,260203,260108,59501,161902,481391,481360,161809,59410,260211,260116,59509,161910,481399,251928,67705,170106,489595,30748,288893,391294,710783,1673344] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,348225,340034,340036,340040,102990,340048,94611,17043,8246,8727,8791,205463,9113,17050,103386,8827,103067,111451,111483,111516,9244,102461,111005,119325,8829,151614,111006,86558,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [614464,294913,393282,73795,385092,65541,385096,65545,81932,163949,66062,294959,385104,65553,368691,155668,163957,66326,8855,155672,163961,66330,8859,377755,74396,393341,164254,98846,33566,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [665664,243713,444482,1056867,436292,14341,200710,229383,436296,14345,57386,501771,184332,215149,14862,192559,436304,14353,215058,207507,206868,215157,14998,436759,206872,215161,14874,436635,23196,444541,244254,665663,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [710720,391169,288770,30819,489540,170053,647270,18471,481352,161801,59402,260203,260108,59437,162190,481360,161809,59410,260211,260116,59445,162198,481943,251928,67705,170106,489595,30748,288829,391582,710719] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [565312,344065,344130,122883,335940,114693,114694,106599,335944,114697,114698,106603,106508,114797,114734,335983,335952,114705,106611,106516,114805,335991,106520,114809,115578,335995,122940,344189,344126,565375,1220736] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [610368,290817,389122,69635,389188,69701,167942,151655,381000,61449,159754,159851,159756,159789,61550,381039,381008,61457,159762,159859,159764,159797,61558,381047,151576,168057,69754,389243,69692,389181,290942,610431,1052800] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [661568,239617,440322,18435,440388,18437,219142,202855,432200,10249,210954,211051,210956,210989,10350,432239,432208,10257,210962,211059,210964,210997,10358,432247,202776,219257,18554,440443,18492,440381,239742,661631,1085568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 66305 3773358216 1 [706624,387073,284674,34915,485380,165893,63494,256103,485448,165961,63498,256043,264204,55405,157806,477295,477264,157713,55314,264307,256020,63605,166006,485495,256024,63545,165946,485435,34844,284797,387198,706687,864384] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [669760,247809,440386,18435,440388,18437,210950,211047,440392,18441,210954,211051,210956,211053,18478,440431,440400,18449,210962,211059,210964,211061,18486,440439,210968,211065,18490,440443,18492,440445,247870,669823,2109568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [714816,395265,292866,26723,485444,165893,63494,256103,485448,165897,63498,256107,256012,63597,165998,485487,485456,165905,63506,256115,256020,63605,166006,485495,256024,63609,166010,485499,26652,292989,395390,714879,2171008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 3 [1708096,1044481,1019970,1097827,1019972,356357,153606,1019976,356361,204810,51212,331885,1019984,356369,332435,256020,331893,76406,103062,205335,586391,331800,331897,127514,230298,917915,103291,281212,76668,1020029,1044542,1708095,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [614464,294913,393218,73731,385092,65541,163846,155751,385096,65545,163850,155755,155660,163949,65582,385135,385104,65553,163858,155763,155668,163957,65590,385143,155672,163961,65658,385147,73788,393341,294974,614527,1269888] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [665664,243713,444418,22531,436292,14341,215046,206951,436296,14345,215050,206955,206860,215149,14382,436335,436304,14353,215058,206963,206868,215157,14390,436343,206872,215161,14458,436347,22588,444541,243774,665727,1679488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [710720,391169,288770,30819,489476,169989,67590,252007,481352,161801,59402,260203,260108,59501,161902,481391,481360,161809,59410,260211,260116,59509,161910,481399,251928,67705,170106,489595,30748,288893,391294,710783,1673344] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,348225,340034,340036,340040,102990,340048,94611,17043,8246,8727,8791,205463,9113,17050,103386,8827,103067,111451,111483,111516,9244,102461,111005,119325,8829,151614,111006,86558,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [614464,294913,393282,73795,385092,65541,385096,65545,81932,163949,66062,294959,385104,65553,368691,155668,163957,66326,8855,155672,163961,66330,8859,377755,74396,393341,164254,98846,33566,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [665664,243713,444482,1056867,436292,14341,200710,229383,436296,14345,57386,501771,184332,215149,14862,192559,436304,14353,215058,207507,206868,215157,14998,436759,206872,215161,14874,436635,23196,444541,244254,665663,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [710720,391169,288770,30819,489540,170053,647270,18471,481352,161801,59402,260203,260108,59437,162190,481360,161809,59410,260211,260116,59445,162198,481943,251928,67705,170106,489595,30748,288829,391582,710719] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65813 168298528 1 [565312,344065,344130,122883,335940,254053,8230,12327,335944,114697,53258,106603,335952,114705,61458,106611,8245,115350,115287,8823,160407,106520,114809,62106,54170,335995,17020,107356,254365,90749,344126,565311] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 65841 180881536 1 [610368,290817,389122,69635,389188,69701,167942,151655,381000,61449,90122,159851,41004,340013,8206,381008,61457,159762,159859,61558,381047,151576,168057,70266,389243,70492,8253,381597,201310,90974,610367,20608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 65809 180881568 1 [661568,239617,440322,18435,440388,192613,219142,202855,432200,10249,210954,211051,28716,10286,192559,432208,10257,210962,211059,210964,211541,10358,432247,202776,219257,18490,440443,18492,200765,240285,240222,661567,145536] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window16_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 66305 15262856 1 [706624,387073,284674,34915,485380,165893,63494,256103,485448,165961,198762,6155,264204,55405,157806,477295,477264,157713,55314,264307,256020,63605,166006,485495,57401,166426,235579,250909,96798,256990,35934,706623,32896] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime16 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 1 (![78,103,54,54,56] : Fin 5 → ℤ) 56 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window16_0
  · exact window16_1
  · exact window16_2
  · exact window16_3
  · exact window16_4
  · exact window16_5
  · exact window16_6
  · exact window16_7
  · exact window16_8
  · exact window16_9
  · exact window16_10
  · exact window16_11
  · exact window16_12
  · exact window16_13
  · exact window16_14
  · exact window16_15
  · exact window16_16
  · exact window16_17
  · exact window16_18
  · exact window16_19
  · exact window16_20
  · exact window16_21
  · exact window16_22
  · exact window16_23
  · exact window16_24
  · exact window16_25
  · exact window16_26
  · exact window16_27
  · exact window16_28
  · exact window16_29
  · exact window16_30
  · exact window16_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [669760,247809,440386,18435,440388,18437,210950,211047,440392,18441,210954,211051,210956,211053,18478,440431,440400,18449,210962,211059,210964,211061,18486,440439,210968,211065,18490,440443,18492,440445,247870,669823,2109568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [714816,292865,395266,26723,485444,63493,165894,256103,485448,63497,165898,256107,256012,165997,63598,485487,485456,63505,165906,256115,256020,166005,63606,485495,256024,166009,63610,485499,26652,395389,292990,714879,2171008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [569408,348161,340034,118787,340036,118789,110598,110695,340040,118793,110602,110699,110604,110701,118830,340079,340048,118801,110610,110707,110612,110709,118838,340087,110616,110713,118842,340091,118844,340093,348222,569471,1106048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [665664,243713,444418,22531,436292,14341,215046,206951,436296,14345,215050,206955,206860,215149,14446,436335,436304,14353,215058,206963,206868,215157,14454,436343,206872,215161,14458,436347,22588,444541,243838,665727,1951872] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [614464,294913,393218,73731,385092,65541,163846,155751,385096,65545,163850,155755,155660,163949,65646,385135,385104,65553,163858,155763,155668,163957,65654,385143,155672,163961,65658,385147,73788,393341,295038,614527,1695872] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [710720,288769,391170,30819,489476,67589,169990,252007,481352,59401,161802,260203,260108,161901,59502,481391,481360,59409,161810,260211,260116,161909,59510,481399,251928,170105,67706,489595,30748,391293,288894,710783,1673344] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,348225,340034,340036,340040,102990,340048,94611,17043,8246,8727,8791,205463,9113,17050,103386,8827,103067,111451,111483,111516,9244,102461,111005,119325,8829,151614,111006,86558,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [665664,243713,444482,1056867,436292,14341,200710,229383,436296,14345,57386,501771,184332,215149,14862,192559,436304,14353,215058,207507,206868,215157,14998,436759,206872,215161,14874,436635,23196,444541,244254,665663,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [614464,294913,393282,73795,385092,65541,385096,65545,81932,163949,66062,294959,385104,65553,368691,155668,163957,66326,8855,155672,163961,66330,8859,377755,74396,393341,164254,98846,33566,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [710720,288769,391170,30819,489540,647269,170054,18471,481352,59401,161802,260203,260108,162189,59438,481360,59409,161810,260211,260116,162197,59446,481943,251928,170105,67706,489595,30748,391581,288830,710719] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [565312,344065,344130,122883,335940,114693,114694,106599,335944,114697,114698,106603,106508,114797,114734,335983,335952,114705,106611,106516,114805,335991,106520,114809,115578,335995,122940,344189,344126,565375,1220736] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [661568,239617,440322,18435,440388,18437,219142,202855,432200,10249,210954,211051,210956,210989,10350,432239,432208,10257,210962,211059,210964,210997,10358,432247,202776,219257,18554,440443,18492,440381,239742,661631,1085568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [610368,290817,389122,69635,389188,69701,167942,151655,381000,61449,159754,159851,159756,159789,61550,381039,381008,61457,159762,159859,159764,159797,61558,381047,151576,168057,69754,389243,69692,389181,290942,610431,1052800] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 66817 3773358216 1 [706624,284673,387074,34915,485380,63493,165894,256103,485448,63497,165962,256043,264204,157805,55406,477295,477264,55313,157714,264307,256020,166005,63606,485495,256024,165945,63546,485435,34844,387197,284798,706687,864384] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [669760,247809,440386,18435,440388,18437,210950,211047,440392,18441,210954,211051,210956,211053,18478,440431,440400,18449,210962,211059,210964,211061,18486,440439,210968,211065,18490,440443,18492,440445,247870,669823,2109568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [714816,292865,395266,26723,485444,63493,165894,256103,485448,63497,165898,256107,256012,165997,63598,485487,485456,63505,165906,256115,256020,166005,63606,485495,256024,166009,63610,485499,26652,395389,292990,714879,2171008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 3 [1708096,1044481,1019970,1097827,1019972,356357,153606,1019976,356361,204810,51212,331885,1019984,356369,332435,256020,331893,76406,103062,205335,586391,331800,331897,127514,230298,917915,103291,281212,76668,1020029,1044542,1708095,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [665664,243713,444418,22531,436292,14341,215046,206951,436296,14345,215050,206955,206860,215149,14382,436335,436304,14353,215058,206963,206868,215157,14390,436343,206872,215161,14458,436347,22588,444541,243774,665727,1679488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [614464,294913,393218,73731,385092,65541,163846,155751,385096,65545,163850,155755,155660,163949,65582,385135,385104,65553,163858,155763,155668,163957,65590,385143,155672,163961,65658,385147,73788,393341,294974,614527,1269888] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241288 1 [710720,288769,391170,30819,489476,67589,169990,252007,481352,59401,161802,260203,260108,161901,59502,481391,481360,59409,161810,260211,260116,161909,59510,481399,251928,170105,67706,489595,30748,391293,288894,710783,1673344] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,348225,340034,340036,340040,102990,340048,94611,17043,8246,8727,8791,205463,9113,17050,103386,8827,103067,111451,111483,111516,9244,102461,111005,119325,8829,151614,111006,86558,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [665664,243713,444482,1056867,436292,14341,200710,229383,436296,14345,57386,501771,184332,215149,14862,192559,436304,14353,215058,207507,206868,215157,14998,436759,206872,215161,14874,436635,23196,444541,244254,665663,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [614464,294913,393282,73795,385092,65541,385096,65545,81932,163949,66062,294959,385104,65553,368691,155668,163957,66326,8855,155672,163961,66330,8859,377755,74396,393341,164254,98846,33566,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [710720,288769,391170,30819,489540,647269,170054,18471,481352,59401,161802,260203,260108,162189,59438,481360,59409,161810,260211,260116,162197,59446,481943,251928,170105,67706,489595,30748,391581,288830,710719] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65813 168298528 1 [565312,344065,344130,122883,335940,254053,8230,12327,335944,114697,53258,106603,335952,114705,61458,106611,8245,115350,115287,8823,160407,106520,114809,62106,54170,335995,17020,107356,254365,90749,344126,565311] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 65809 180881568 1 [661568,239617,440322,18435,440388,192613,219142,202855,432200,10249,210954,211051,28716,10286,192559,432208,10257,210962,211059,210964,211541,10358,432247,202776,219257,18490,440443,18492,200765,240285,240222,661567,145536] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 65841 180881536 1 [610368,290817,389122,69635,389188,69701,167942,151655,381000,61449,90122,159851,41004,340013,8206,381008,61457,159762,159859,61558,381047,151576,168057,70266,389243,70492,8253,381597,201310,90974,610367,20608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window17_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 66817 15262344 1 [706624,284673,387074,34915,485380,63493,165894,256103,485448,192617,165962,264204,157805,55406,477295,477264,55313,157714,264307,256020,166005,63606,485495,6168,256537,208955,13276,64508,175132,103453,285790,706623,26752] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime17 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 2 (![103,78,54,54,56] : Fin 5 → ℤ) 56 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window17_0
  · exact window17_1
  · exact window17_2
  · exact window17_3
  · exact window17_4
  · exact window17_5
  · exact window17_6
  · exact window17_7
  · exact window17_8
  · exact window17_9
  · exact window17_10
  · exact window17_11
  · exact window17_12
  · exact window17_13
  · exact window17_14
  · exact window17_15
  · exact window17_16
  · exact window17_17
  · exact window17_18
  · exact window17_19
  · exact window17_20
  · exact window17_21
  · exact window17_22
  · exact window17_23
  · exact window17_24
  · exact window17_25
  · exact window17_26
  · exact window17_27
  · exact window17_28
  · exact window17_29
  · exact window17_30
  · exact window17_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [645184,387137,387138,387140,387144,129069,387152,129427,258711,130010,129691,129883,129915,129948,129437,129565,129661,129086,129438,129566,645183] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [712768,319489,454722,61443,454724,61445,196614,196711,454728,61449,196618,196715,196620,196717,61486,454767,454736,61457,196626,196723,196628,196725,61494,454775,196632,196729,61498,454779,61500,454781,319550,712831,1966208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [712768,319489,454722,61443,454724,61445,196614,196711,454728,61449,196618,196715,196620,196717,61486,454767,454736,61457,196626,196723,196628,196725,61494,454775,196632,196729,61498,454779,61500,454781,319550,712831,1966208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [780352,387073,387074,6243,522308,129029,129030,264295,522312,129033,129034,264299,264204,129133,129134,522351,522320,129041,129042,264307,264212,129141,129142,522359,264216,129145,129146,522363,6172,387197,387198,780415,2347136] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [655424,376833,397378,118787,397380,118789,139270,139367,397384,118793,139274,139371,139276,139373,118830,397423,397392,118801,139282,139379,139284,139381,118838,397431,139288,139385,118842,397435,118844,397437,376894,655487,1392768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [723008,329729,444418,51203,464964,71685,186374,206951,464968,71689,186378,206955,206860,186477,71790,465007,464976,71697,186386,206963,206868,186485,71798,465015,206872,186489,71802,465019,51260,444541,329854,723071,2066560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [723008,329729,444418,51203,464964,71685,186374,206951,464968,71689,186378,206955,206860,186477,71790,465007,464976,71697,186386,206963,206868,186485,71798,465015,206872,186489,71802,465019,51260,444541,329854,723071,2066560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [790592,397313,397314,4099,512004,118789,118790,274535,532552,139273,139274,254059,253964,139373,139374,532591,532560,139281,139282,254067,253972,139381,139382,532599,274456,118905,118906,512123,4220,397437,397438,790655,1855616] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [626752,405569,368706,368708,368712,37390,36911,368720,37523,37526,74518,111127,111191,37785,74394,74714,184987,111451,37755,111516,37916,73789,37277,147997,111229,331838,74142,626751] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [694336,301057,473154,79939,436292,43013,436296,43017,43018,43051,98316,215149,43534,282671,436304,43025,172050,534579,178196,215157,43798,37527,178200,215161,43546,37531,400283,80540,473213,215454,86558,694335,18560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [694336,301057,473154,79939,436292,43013,436296,43017,43018,43051,98316,215149,43534,282671,436304,43025,172050,534579,178196,215157,43798,37527,178200,215161,43546,37531,400283,80540,473213,215454,86558,694335,18560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [761920,368641,368642,24675,540740,147525,147526,245799,503880,110601,110602,282731,111182,331823,503888,110609,110610,282739,442423,245784,147577,147578,540795,172701,111485,62365,172638,172894,25694,761919] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [636992,358401,415810,137219,378948,100357,157702,120935,378952,100361,157706,120939,120844,157805,100398,378991,378960,100369,57362,120947,120852,157813,378999,120856,157817,101242,379003,137276,415869,358462,637055,1493120] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [704576,311297,425986,32771,483396,90181,204806,188519,446536,53257,167946,225387,225292,167981,53358,446575,446544,53265,167954,225395,225300,167989,53366,446583,188440,204921,90234,483451,32828,426045,311422,704639,1376384] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [704576,311297,425986,32771,483396,90181,204806,188519,446536,53257,167946,225387,225292,167981,53358,446575,446544,53265,167954,225395,225300,167989,53366,446583,188440,204921,90234,483451,32828,426045,311422,704639,1376384] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 67329 3773358216 1 [772160,378881,378882,14435,493572,100357,100358,292967,550984,157769,157770,235563,272396,120941,120942,514159,514128,120849,120850,272499,235540,157813,157814,551031,292888,100409,100410,493627,14364,379005,379006,772223,1222784] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [645184,387137,387138,387140,387144,129069,387152,129427,258711,130010,129691,129883,129915,129948,129437,129565,129661,129086,129438,129566,645183] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [712768,319489,454722,61443,454724,61445,196614,196711,454728,61449,196618,196715,196620,196717,61486,454767,454736,61457,196626,196723,196628,196725,61494,454775,196632,196729,61498,454779,61500,454781,319550,712831,1966208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [712768,319489,454722,61443,454724,61445,196614,196711,454728,61449,196618,196715,196620,196717,61486,454767,454736,61457,196626,196723,196628,196725,61494,454775,196632,196729,61498,454779,61500,454781,319550,712831,1966208] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [780352,387073,387074,6243,522308,129029,129030,264295,522312,129033,129034,264299,264204,129133,129134,522351,522320,129041,129042,264307,264212,129141,129142,522359,264216,129145,129146,522363,6172,387197,387198,780415,2347136] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [655424,376833,397378,438371,397380,118789,20486,397384,118793,20490,139276,139373,397392,118801,20498,139923,139284,139381,119446,139799,139927,139288,139385,119706,278939,119419,118844,397437,376894,655423,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [723008,329729,444418,51203,464964,71685,186374,206951,464968,71689,186378,206955,206860,186477,71726,465007,464976,71697,186386,206963,206868,186485,71734,465015,206872,186489,71802,465019,51260,444541,329790,723071,1593472] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [723008,329729,444418,51203,464964,71685,186374,206951,464968,71689,186378,206955,206860,186477,71726,465007,464976,71697,186386,206963,206868,186485,71734,465015,206872,186489,71802,465019,51260,444541,329790,723071,1593472] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241280 1 [790592,397313,397314,4099,512004,118789,118790,274535,532552,139273,139274,254059,253964,139373,139374,532591,532560,139281,139282,254067,253972,139381,139382,532599,274456,118905,118906,512123,4156,397437,397438,790655,1851520] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [626752,405569,368706,368708,368712,37390,36911,368720,37523,37526,74518,111127,111191,37785,74394,74714,184987,111451,37755,111516,37916,73789,37277,147997,111229,331838,74142,626751] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [694336,301057,473154,79939,436292,43013,436296,43017,43018,43051,98316,215149,43534,282671,436304,43025,172050,534579,178196,215157,43798,37527,178200,215161,43546,37531,400283,80540,473213,215454,86558,694335,18560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [694336,301057,473154,79939,436292,43013,436296,43017,43018,43051,98316,215149,43534,282671,436304,43025,172050,534579,178196,215157,43798,37527,178200,215161,43546,37531,400283,80540,473213,215454,86558,694335,18560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [761920,368641,368642,24675,540740,147525,147526,245799,503880,110601,110602,282731,111182,331823,503888,110609,110610,282739,442423,245784,147577,147578,540795,172701,111485,62365,172638,172894,25694,761919] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65813 168298528 1 [636992,358401,415810,137219,378948,475237,57350,55303,378952,100361,157706,120939,16428,378960,100369,57362,120947,102420,139925,19286,21079,100983,240279,120856,157817,82810,19354,379003,137820,416157,358462,636991,6272] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 65841 180881536 1 [704576,311297,425986,32771,483396,90181,204806,188519,446536,53257,77834,225387,86060,282669,53294,69647,446544,53265,167954,225395,192532,135221,53366,446583,188440,204921,90778,483451,33628,426653,311902,704575,49280] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 65841 180881536 1 [704576,311297,425986,32771,483396,90181,204806,188519,446536,53257,77834,225387,86060,282669,53294,69647,446544,53265,167954,225395,192532,135221,53366,446583,188440,204921,90778,483451,33628,426653,311902,704575,49280] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window18_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 67329 15261832 1 [772160,378881,378882,14435,493572,100357,100358,292967,550984,157769,157770,235563,272396,120941,120942,514159,514128,120849,120850,272499,235540,157813,157814,551031,172088,229435,101373,265245,365534,15454,772159] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime18 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 3 (![96,96,68,54,63] : Fin 5 → ℤ) 63 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window18_0
  · exact window18_1
  · exact window18_2
  · exact window18_3
  · exact window18_4
  · exact window18_5
  · exact window18_6
  · exact window18_7
  · exact window18_8
  · exact window18_9
  · exact window18_10
  · exact window18_11
  · exact window18_12
  · exact window18_13
  · exact window18_14
  · exact window18_15
  · exact window18_16
  · exact window18_17
  · exact window18_18
  · exact window18_19
  · exact window18_20
  · exact window18_21
  · exact window18_22
  · exact window18_23
  · exact window18_24
  · exact window18_25
  · exact window18_26
  · exact window18_27
  · exact window18_28
  · exact window18_29
  · exact window18_30
  · exact window18_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [569408,348161,340034,118787,340036,118789,110598,110695,340040,118793,110602,110699,110604,110701,118830,340079,340048,118801,110610,110707,110612,110709,118838,340087,110616,110713,118842,340091,118844,340093,348222,569471,1106048] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [661568,256001,432194,26627,432196,26629,202758,202855,432200,26633,202762,202859,202764,202861,26670,432239,432208,26641,202770,202867,202772,202869,26678,432247,202776,202873,26682,432251,26684,432253,256062,661631,2027648] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [657472,436225,251906,30723,428100,206853,22534,198759,428104,206857,22538,198763,198668,22637,206958,428143,428112,206865,22546,198771,198676,22645,206966,428151,198680,22649,206970,428155,30780,252029,436350,657535,1910912] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [614464,393217,294914,73731,385092,163845,65542,155751,385096,163849,65546,155755,155660,65645,163950,385135,385104,163857,65554,155763,155668,65653,163958,385143,155672,65657,163962,385147,73788,295037,393342,614527,1695872] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [706624,301057,387074,18531,477252,71685,157702,247911,477256,71689,157706,247915,247820,157805,71790,477295,477264,71697,157714,247923,247828,157813,71798,477303,247832,157817,71802,477307,18460,387197,301182,706687,2138240] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4243122368 1 [702528,481281,296962,75779,382980,161797,22630,243815,473160,251913,67594,153707,153612,67693,252014,473199,473168,251921,67602,153715,153620,67701,252022,473207,243736,22553,161914,383099,75900,297085,481406,702591,1648768] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [573504,344129,344130,344132,344136,114733,344144,115091,230039,115674,115355,115547,115579,115612,115101,115229,115325,114750,115102,115230,573503] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 3 [1708096,1044481,1019970,1097827,1019972,356357,153606,1019976,356361,204810,51212,331885,1019984,356369,332435,256020,331893,76406,103062,205335,586391,331800,331897,127514,230298,917915,103291,281212,76668,1020029,1044542,1708095,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [661568,256001,432194,608355,432196,26629,176134,202791,432200,26633,149514,26635,202764,202861,26638,432208,26641,202770,203283,202772,202869,27286,432663,202776,202873,27258,27259,406171,26684,432253,256062,661567,123008] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65809 235407424 4 [2629696,1744897,1007618,122883,1712196,526341,2422886,1712200,827401,90122,794731,395276,211341,1712208,827409,90130,794739,184340,90773,340630,828023,762519,794648,90233,827514,1712251,123804,520861,488317,1345950,399966,2629695,30848] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [618560,299009,389186,69635,389188,69637,159750,159847,389192,69641,159754,159851,159756,159853,69678,389231,389200,69649,159762,159859,159764,159861,69686,389239,159768,159865,69690,389243,69692,389245,299070,618623,1597568] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [614464,393217,294914,73731,385092,163845,65542,155751,385096,163849,65546,155755,155660,65581,163950,385135,385104,163857,65554,155763,155668,65589,163958,385143,155672,65657,163962,385147,73788,294973,393342,614527,1269888] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265032 1 [706624,301057,387074,18531,477252,71685,157702,247911,477256,71689,157706,247915,247820,157741,71790,477295,477264,71697,157714,247923,247828,157749,71798,477303,247832,157817,71802,477307,18460,387133,301182,706687,1435776] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 65793 4041793728 1 [702528,481281,296962,75779,382980,161797,22630,243815,473160,251913,67594,153643,153612,67693,252014,473199,473168,251921,67602,153715,153620,67701,252022,473207,243736,22553,161850,383035,75900,297085,481406,702591,950400] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,348225,340034,340036,340040,102990,340048,94611,17043,8246,8727,8791,205463,9113,17050,103386,8827,103067,111451,111483,111516,9244,102461,111005,119325,8829,151614,111006,86558,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [565312,344065,344130,122883,335940,114693,114694,106599,335944,114697,114698,106603,106508,114797,114734,335983,335952,114705,106611,106516,114805,335991,106520,114809,115578,335995,122940,344189,344126,565375,1220736] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [657472,251905,436290,30723,428100,22533,206854,198759,428104,22537,206858,198763,198668,206957,22574,428143,428112,22545,184338,198771,198676,206965,428151,198680,206969,23418,428155,30780,436349,251966,657535,2050176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [653376,432129,247810,26627,432196,210949,26630,194663,424008,202761,18442,202859,202764,18541,202862,424047,424016,202769,18450,202867,202772,18549,202870,424055,194584,26745,211066,432251,26684,247933,432254,653439,1906816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [614464,294913,393282,73795,385092,65541,385096,65545,81932,163949,66062,294959,385104,65553,368691,155668,163957,66326,8855,155672,163961,66330,8859,377755,74396,393341,164254,98846,33566,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288768 1 [610368,389121,290818,69635,389188,167941,69702,151655,381000,159753,61450,159851,159756,61549,159790,381039,381008,159761,61458,159859,159764,61557,159798,381047,151576,69753,168058,389243,69692,290941,389182,610431,1052800] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288776 1 [702528,296961,382978,22627,481348,75781,161862,243815,473160,67593,153610,252011,251916,153709,67630,473199,473168,67601,153618,252019,251924,153717,67638,473207,243736,161913,75898,481403,22556,383101,297022,702591,1859712] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 69889 3974686912 1 [698432,477185,292866,71683,378884,157701,26726,247911,477256,256009,71690,149611,157772,63597,247918,469103,469072,247825,63506,157811,149524,71797,256118,477303,247832,26649,157818,379003,71740,292989,477310,698495,1730688] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [569408,340033,348226,340036,340040,102442,340048,111251,103254,8727,111191,8855,8793,17241,95129,111514,221851,9083,9116,111644,135229,102941,111229,119198,221726,569407] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [565312,344065,335938,356451,344132,122885,4134,335944,114697,24586,114700,106605,335952,114705,69650,250515,106516,106613,70294,37654,115223,49783,114809,17050,106907,66171,172955,9084,107516,335997,344126,565311,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [657472,251905,428098,620643,436292,30725,206854,190503,428104,22537,190474,8587,206860,198765,14382,8207,428112,22545,176146,207379,206868,198773,428567,198680,206969,8826,23418,436891,22588,428157,251966,657471,131200] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65809 235407424 1 [653376,432129,247810,26627,424004,116741,639078,432200,210953,26634,194667,116748,18477,424016,202769,18450,202867,65556,27285,82582,143991,289431,202776,18553,202874,424059,27292,59805,60029,129917,432542,653375,14464] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65845 168298496 1 [614464,294913,385090,65539,393284,73797,303143,385096,65545,81930,163947,57389,385104,65553,155666,163955,57750,73783,311959,155672,163961,74394,393339,66140,311357,66173,9085,106910,33374,156510,614463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 66833 180881536 1 [610368,389121,290818,69635,380996,90117,61446,159847,389192,167945,69706,151659,28685,90702,311343,381008,159761,61458,159859,151572,70293,168054,389239,61561,381051,70268,131133,160765,389182,610367] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 66833 180881544 1 [702528,296961,382978,22627,473156,67589,153606,252007,481352,75785,161866,243819,184332,86061,68174,473135,473168,67601,153618,252019,243732,161845,75894,481399,251928,153721,67642,473211,22556,383037,297022,702527,53376] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window19_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 1114369 15262912 1 [698432,477185,292866,71683,378884,157701,26726,247911,469064,247817,94314,149516,71789,256110,477295,477264,256017,71698,149619,157780,63605,247926,469111,18488,158234,86075,71740,293917,211006,267230,698431] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime19 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 4 (![54,99,78,56,54] : Fin 5 → ℤ) 56 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window19_0
  · exact window19_1
  · exact window19_2
  · exact window19_3
  · exact window19_4
  · exact window19_5
  · exact window19_6
  · exact window19_7
  · exact window19_8
  · exact window19_9
  · exact window19_10
  · exact window19_11
  · exact window19_12
  · exact window19_13
  · exact window19_14
  · exact window19_15
  · exact window19_16
  · exact window19_17
  · exact window19_18
  · exact window19_19
  · exact window19_20
  · exact window19_21
  · exact window19_22
  · exact window19_23
  · exact window19_24
  · exact window19_25
  · exact window19_26
  · exact window19_27
  · exact window19_28
  · exact window19_29
  · exact window19_30
  · exact window19_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [389184,233537,233538,233540,233544,77869,233552,78227,156311,78810,78491,78683,78715,78748,78237,78365,78461,77886,78238,78366,389183] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [452672,169985,297026,14339,297028,14341,141318,141415,297032,14345,141322,141419,141324,141421,14382,297071,297040,14353,141330,141427,141332,141429,14390,297079,141336,141433,14394,297083,14396,297085,170046,452735,1413248] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,268289,198658,14435,325700,112645,43014,170087,325704,112649,43018,170091,169996,43117,112750,325743,325712,112657,43026,170099,170004,43125,112758,325751,170008,43129,112762,325755,14364,198781,268414,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [446528,233473,233474,20483,290884,77829,77830,135271,290888,77833,77834,135275,135180,77933,77934,290927,290896,77841,77842,135283,135188,77941,77942,290935,135192,77945,77946,290939,20540,233597,233598,446591,1298560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,198657,268290,14435,325700,43013,112646,170087,325704,43017,112650,170091,169996,112749,43118,325743,325712,43025,112658,170099,170004,112757,43126,325751,170008,112761,43130,325755,14364,268413,198782,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [510016,296961,227330,14339,296964,83973,14342,198759,354376,141321,71690,141419,141324,71789,141422,354415,354384,141329,71698,141427,141332,71797,141430,354423,198680,14457,84090,297083,14460,227453,297086,510079,1218688] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [413760,200705,266306,53315,258116,45061,4134,258120,45065,4139,49164,110701,45582,180271,258128,45073,237619,102420,110709,45846,12951,102424,110713,45850,12955,246683,53916,266365,115102,66078,21278,413759,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [448576,165889,301122,704611,292932,10245,135174,155655,292936,10249,41002,342027,118796,145517,10766,127023,292944,10257,145426,137875,137236,145525,10902,293399,137240,145529,10778,293275,19100,301181,166430,448575,73856] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [477248,264193,194562,18531,329796,116805,434278,6183,321608,108553,38922,174187,174092,38957,108942,321616,108561,38930,174195,174100,38965,108950,322199,165912,47225,116858,329851,18460,194621,264606,477247,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [442432,229377,229378,16387,294980,81989,81926,131175,286792,73737,73738,139371,139276,73773,73838,286831,286800,73745,73746,139379,139284,73781,73846,286839,131096,82041,82042,295035,16444,229437,229502,442495,999552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265032 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108589,39022,321647,321616,38929,108562,174195,174100,108597,39030,321655,165912,116857,47226,329851,18460,264253,194686,477311,968832] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 66305 4041793664 1 [505920,292865,223234,10243,292868,79877,10246,202855,358472,145481,75786,137259,145420,67693,137326,350319,350288,137233,67602,145523,137236,75893,145526,358519,202776,10297,79930,292923,10364,223357,292990,505983,839808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [448576,165889,301122,18435,292932,10245,145414,137319,292936,10249,145418,137323,137228,145517,10286,292975,292944,10257,135186,137331,137236,145525,292983,137240,145529,11130,292987,18492,301181,165950,448639,1423488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [477248,264193,194562,18531,329796,116741,47110,165991,321608,108553,38922,174187,174092,39021,108654,321647,321616,108561,38930,174195,174100,39029,108662,321655,165912,47225,116858,329851,18460,194685,264318,477311,1450112] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [413760,200705,266306,53315,258116,45061,4134,258120,45065,4139,49164,110701,45582,180271,258128,45073,237619,102420,110709,45846,12951,102424,110713,45850,12955,246683,53916,266365,115102,66078,21278,413759,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288768 1 [442432,229377,229378,16387,294980,81925,81990,131175,286792,73737,73738,139371,139276,73837,73774,286831,286800,73745,73746,139379,139284,73845,73782,286839,131096,82041,82042,295035,16444,229501,229438,442495,999552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288776 1 [477248,194561,264194,18531,329796,47109,116806,165991,321608,38921,108554,174187,174092,108653,38958,321647,321616,38929,108562,174195,174100,108661,38966,321655,165912,116857,47226,329851,18460,264317,194622,477311,1294464] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 69889 4008241280 1 [505920,292865,223234,10243,292868,79877,10246,202855,358472,145417,75786,137323,145484,67693,137326,350319,350288,137233,67602,145523,137236,75893,145526,358519,202776,10361,79994,292987,10300,223357,292990,505983,1349760] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [380992,233537,233538,225348,225352,53838,225360,86675,37654,17238,25207,62103,17305,17306,54234,8795,78491,62299,25467,54171,16988,54172,9180,9212,86077,78237,70173,102462,53662,78366,380991] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [409664,196609,262210,49219,262212,49157,24615,254024,40969,106508,106605,253999,254032,40977,57364,106613,41750,163895,41591,98328,114809,49946,262203,50076,262269,74142,107038,17182,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [444480,161793,297026,415843,297028,14341,143366,288840,6153,141322,141324,141421,6542,127023,288848,6161,141330,127379,150035,154259,141332,141429,6198,133144,149625,14394,8859,289691,14396,297085,161854,444479,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65841 235407432 1 [473152,260097,190466,22627,325700,112709,356454,325704,112649,43018,170091,143372,70030,35406,88111,317520,104465,34834,178291,126996,70038,43862,96311,230039,170008,43129,112762,325755,22556,190525,260510,473151] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65845 168298496 1 [409664,196609,262210,49155,262212,49221,188455,254024,40969,57354,106603,41358,254032,40977,106514,106611,41814,49207,205463,98328,114809,49818,262267,50012,262205,74142,107102,17246,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 66865 180881536 1 [438336,225281,225282,12291,290884,77893,77830,135271,290888,77833,77898,135275,73740,70222,282671,282704,69649,69650,143475,135188,77877,77942,290935,135192,77945,77882,290939,12348,225341,225342,438335,49280] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 66833 180881576 1 [473152,190465,260098,22627,325700,69733,112646,170087,325704,43017,112714,170091,143372,69677,35406,204847,317520,34833,104466,178291,170004,113301,43126,325751,170008,112761,43066,325755,22556,260157,190526,473151,166016] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window20_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 1114881 15262848 1 [501824,288769,219138,6147,288772,75781,6150,206951,354376,141385,4202,65579,141324,71789,141422,354415,354384,141329,71698,141427,141396,71797,141430,354423,206872,6201,76314,288827,6204,219197,288830,501823,41088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime20 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 5 (![52,69,52,36,36] : Fin 5 → ℤ) 38 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window20_0
  · exact window20_1
  · exact window20_2
  · exact window20_3
  · exact window20_4
  · exact window20_5
  · exact window20_6
  · exact window20_7
  · exact window20_8
  · exact window20_9
  · exact window20_10
  · exact window20_11
  · exact window20_12
  · exact window20_13
  · exact window20_14
  · exact window20_15
  · exact window20_16
  · exact window20_17
  · exact window20_18
  · exact window20_19
  · exact window20_20
  · exact window20_21
  · exact window20_22
  · exact window20_23
  · exact window20_24
  · exact window20_25
  · exact window20_26
  · exact window20_27
  · exact window20_28
  · exact window20_29
  · exact window20_30
  · exact window20_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [389184,233537,233538,233540,233544,77869,233552,78227,156311,78810,78491,78683,78715,78748,78237,78365,78461,77886,78238,78366,389183] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [452672,169985,297026,14339,297028,14341,141318,141415,297032,14345,141322,141419,141324,141421,14382,297071,297040,14353,141330,141427,141332,141429,14390,297079,141336,141433,14394,297083,14396,297085,170046,452735,1413248] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,198657,268290,14435,325700,43013,112646,170087,325704,43017,112650,170091,169996,112749,43118,325743,325712,43025,112658,170099,170004,112757,43126,325751,170008,112761,43130,325755,14364,268413,198782,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [417856,204801,262210,49155,262212,49157,106502,106599,262216,49161,106506,106603,106508,106605,49198,262255,262224,49169,106514,106611,106516,106613,49206,262263,106520,106617,49210,262267,49212,262269,204862,417919,1065088] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [481344,198657,268290,14435,325700,43013,112646,170087,325704,43017,112650,170091,169996,112749,43118,325743,325712,43025,112658,170099,170004,112757,43126,325751,170008,112761,43130,325755,14364,268413,198782,481407,1458304] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [446528,233473,233474,20483,290884,77829,77830,135271,290888,77833,77834,135275,135180,77933,77934,290927,290896,77841,77842,135283,135188,77941,77942,290935,135192,77945,77946,290939,20540,233597,233598,446591,1298560] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [510016,227329,296962,14339,296964,14341,83974,198759,354376,71689,141322,141419,141324,141421,71790,354415,354384,71697,141330,141427,141332,141429,71798,354423,198680,84089,14458,297083,14460,297085,227454,510079,1218688] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [448576,165889,301122,704611,292932,10245,135174,155655,292936,10249,41002,342027,118796,145517,10766,127023,292944,10257,145426,137875,137236,145525,10902,293399,137240,145529,10778,293275,19100,301181,166430,448575,73856] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [413760,200705,266306,53315,258116,45061,4134,258120,45065,4139,49164,110701,45582,180271,258128,45073,237619,102420,110709,45846,12951,102424,110713,45850,12955,246683,53916,266365,115102,66078,21278,413759,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [477248,194561,264194,18531,329796,434277,116806,6183,321608,38921,108554,174187,174092,108941,38958,321616,38929,108562,174195,174100,108949,38966,322199,165912,116857,47226,329851,18460,264605,194622,477247,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265032 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108589,39022,321647,321616,38929,108562,174195,174100,108597,39030,321655,165912,116857,47226,329851,18460,264253,194686,477311,968832] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [442432,229377,229378,16387,294980,81989,81926,131175,286792,73737,73738,139371,139276,73773,73838,286831,286800,73745,73746,139379,139284,73781,73846,286839,131096,82041,82042,295035,16444,229437,229502,442495,999552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 66817 4041793664 1 [505920,223233,292866,10243,292868,10245,79878,202855,358472,75785,145482,137259,145420,137325,67694,350319,350288,67601,137234,145523,137236,145525,75894,358519,202776,79929,10298,292923,10364,292989,223358,505983,839808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [385088,237633,229442,229444,229448,66126,229456,57747,17043,8246,8727,8791,131735,9113,17050,66522,8827,66203,74587,74619,74652,9244,65597,74141,82461,8829,114750,74142,49694,385087] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [448576,165889,301122,18435,292932,10245,145414,137319,292936,10249,145418,137323,137228,145517,10286,292975,292944,10257,135186,137331,137236,145525,292983,137240,145529,11130,292987,18492,301181,165950,448639,1423488] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [413760,200705,266306,53251,258116,45061,110598,102503,258120,45065,110602,102507,102412,110701,45102,258159,258128,45073,65554,102515,102420,110709,258167,102424,110713,45946,258171,53308,266365,200766,413823,1110144] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241288 1 [477248,194561,264194,18531,329796,47109,116742,165991,321608,38921,108554,174187,174092,108653,39022,321647,321616,38929,108562,174195,174100,108661,39030,321655,165912,116857,47226,329851,18460,264317,194686,477311,1450112] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [413760,200705,266306,53315,258116,45061,4134,258120,45065,4139,49164,110701,45582,180271,258128,45073,237619,102420,110709,45846,12951,102424,110713,45850,12955,246683,53916,266365,115102,66078,21278,413759,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288776 1 [477248,194561,264194,18531,329796,47109,116806,165991,321608,38921,108554,174187,174092,108653,38958,321647,321616,38929,108562,174195,174100,108661,38966,321655,165912,116857,47226,329851,18460,264317,194622,477311,1294464] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288768 1 [442432,229377,229378,16387,294980,81925,81990,131175,286792,73737,73738,139371,139276,73837,73774,286831,286800,73745,73746,139379,139284,73845,73782,286839,131096,82041,82042,295035,16444,229501,229438,442495,999552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 69889 4008241280 1 [505920,223233,292866,10243,292868,10245,79878,202855,358472,75785,145418,137323,145484,137325,67694,350319,350288,67601,137234,145523,137236,145525,75894,358519,202776,79993,10362,292987,10300,292989,223358,505983,1349760] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [380992,233537,233538,225348,225352,53838,225360,86675,37654,17238,25207,62103,17305,17306,54234,8795,78491,62299,25467,54171,16988,54172,9180,9212,86077,78237,70173,102462,53662,78366,380991] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65813 572530696 1 [444480,161793,297026,415843,297028,14341,143366,288840,6153,141322,141324,141421,6542,127023,288848,6161,141330,127379,150035,154259,141332,141429,6198,133144,149625,14394,8859,289691,14396,297085,161854,444479,114816] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [409664,196609,262210,49219,262212,49157,24615,254024,40969,106508,106605,253999,254032,40977,57364,106613,41750,163895,41591,98328,114809,49946,262203,50076,262269,74142,107038,17182,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65873 235407400 1 [473152,190465,260098,22627,325700,356453,112710,325704,43017,112650,170091,143372,35406,157743,317520,34833,104466,178291,126996,70293,43862,165943,70231,90775,170008,112761,43130,325755,22556,260509,190526,473151] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65845 168298496 1 [409664,196609,262210,49155,262212,49221,188455,254024,40969,57354,106603,41358,254032,40977,106514,106611,41814,49207,205463,98328,114809,49818,262267,50012,262205,74142,107102,17246,409663] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 66833 180881576 1 [473152,190465,260098,22627,325700,69733,112646,170087,325704,43017,112714,170091,143372,69677,35406,204847,317520,34833,104466,178291,170004,113301,43126,325751,170008,112761,43066,325755,22556,260157,190526,473151,166016] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 66865 180881536 1 [438336,225281,225282,12291,290884,77893,77830,135271,290888,77833,77898,135275,73740,70222,282671,282704,69649,69650,143475,135188,77877,77942,290935,135192,77945,77882,290939,12348,225341,225342,438335,49280] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window21_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 1115393 15262336 1 [501824,219137,288770,6147,288772,6149,75782,206951,354376,292969,141386,223243,141324,141421,71790,354415,354384,71697,141330,141427,141396,141429,71798,354423,206872,365081,6202,6204,289821,219198,501823,106624] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime21 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 6 (![69,52,52,36,36] : Fin 5 → ℤ) 38 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window21_0
  · exact window21_1
  · exact window21_2
  · exact window21_3
  · exact window21_4
  · exact window21_5
  · exact window21_6
  · exact window21_7
  · exact window21_8
  · exact window21_9
  · exact window21_10
  · exact window21_11
  · exact window21_12
  · exact window21_13
  · exact window21_14
  · exact window21_15
  · exact window21_16
  · exact window21_17
  · exact window21_18
  · exact window21_19
  · exact window21_20
  · exact window21_21
  · exact window21_22
  · exact window21_23
  · exact window21_24
  · exact window21_25
  · exact window21_26
  · exact window21_27
  · exact window21_28
  · exact window21_29
  · exact window21_30
  · exact window21_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_0 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [5191744,3115073,3115074,3115076,3115080,1038381,3115088,1038739,2077335,1039322,1039003,1039195,1039227,1039260,1038749,1038877,1038973,1038398,1038750,1038878,5191743] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_1 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5660736,2646017,3584066,569347,3584068,569349,1507334,1507431,3584072,569353,1507338,1507435,1507340,1507437,569390,3584111,3584080,569361,1507346,1507443,1507348,1507445,569398,3584119,1507352,1507449,569402,3584123,569404,3584125,2646078,5660799,15073408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_2 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5660736,2646017,3584066,569347,3584068,569349,1507334,1507431,3584072,569353,1507338,1507435,1507340,1507437,569390,3584111,3584080,569361,1507346,1507443,1507348,1507445,569398,3584119,1507352,1507449,569402,3584123,569404,3584125,2646078,5660799,15073408] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_3 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [6129728,3115009,3115010,100355,4053060,1038341,1038342,1976423,4053064,1038345,1038346,1976427,1976332,1038445,1038446,4053103,4053072,1038353,1038354,1976435,1976340,1038453,1038454,4053111,1976344,1038457,1038458,4053115,100412,3115133,3115134,6129791,18188416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_4 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5511232,2795521,3434562,718851,3434564,718853,1357830,1357927,3434568,718857,1357834,1357931,1357836,1357933,718894,3434607,3434576,718865,1357842,1357939,1357844,1357941,718902,3434615,1357848,1357945,718906,3434619,718908,3434621,2795582,5511295,13578368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_5 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [5980224,2965505,3264514,249859,3903556,888837,1187846,1826919,3903560,888841,1187850,1826923,1826828,1187949,888942,3903599,3903568,888849,1187858,1826931,1826836,1187957,888950,3903607,1826840,1187961,888954,3903611,249916,3264637,2965630,5980287,17440896] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_6 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [5980224,2965505,3264514,249859,3903556,888837,1187846,1826919,3903560,888841,1187850,1826923,1826828,1187949,888942,3903599,3903568,888849,1187858,1826931,1826836,1187957,888950,3903607,1826840,1187961,888954,3903611,249916,3264637,2965630,5980287,17440896] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_7 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [6449216,3434497,3434498,419843,3733508,718853,718854,2295911,4372552,1357833,1357834,1656939,1656844,1357933,1357934,4372591,4372560,1357841,1357842,1656947,1656852,1357941,1357942,4372599,2295832,718969,718970,3733627,419964,3434621,3434622,6449279,15194240] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_8 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [5001280,3305537,2924610,2924612,2924616,467534,2924624,762515,467798,1696407,848793,381466,86682,86810,467355,381531,381563,381595,381787,762747,381852,676860,173084,467005,1229213,848413,381565,2457662,848286,5001279] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_9 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 9) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [5470272,2455553,3774530,759875,3393604,378885,3393608,378889,182282,182315,557068,1697901,379406,1871919,3393616,378897,1318930,3950643,1316884,1697909,379670,381591,1316888,1697913,379418,381595,3013531,760476,3774589,1698206,758302,5470271,583808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_10 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 10) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [5470272,2455553,3774530,759875,3393604,378885,3393608,378889,182282,182315,557068,1697901,379406,1871919,3393616,378897,1318930,3950643,1316884,1697909,379670,381591,1316888,1697913,379418,381595,3013531,760476,3774589,1698206,758302,5470271,583808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_11 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 11) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [5939264,2924545,2924546,90211,4243524,1228869,1228870,4890663,3862600,847881,847882,2166891,286764,3862608,847889,847890,2166899,286775,3105431,1785880,1228921,1228922,4243579,90140,848509,758429,848765,471965,1606238,1319774,5939263,8320] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_12 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5320768,2605057,3625026,909315,3244100,528389,1548294,1167463,3244104,528393,1548298,1167467,1167372,1548397,528430,3244143,3244112,528401,1019922,1167475,1167380,1548405,3244151,1167384,1548409,529274,3244155,909372,3625085,2605118,5320831,14106752] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_13 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 13) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [5789760,2775041,3074050,59395,4094020,1079365,1378310,1636455,3713096,698377,997386,2017387,2017292,997421,698478,3713135,3713104,698385,997394,2017395,2017300,997429,698486,3713143,1636376,1378425,1079418,4094075,59452,3074109,2775166,5789823,13260928] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_14 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 14) := by
  exact byWindow _ _ _ _ _ _ 65841 3469265024 1 [5789760,2775041,3074050,59395,4094020,1079365,1378310,1636455,3713096,698377,997386,2017387,2017292,997421,698478,3713135,3713104,698385,997394,2017395,2017300,997429,698486,3713143,1636376,1378425,1079418,4094075,59452,3074109,2775166,5789823,13260928] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_15 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 15) := by
  exact byWindow _ _ _ _ _ _ 67329 4041793664 1 [6258752,3244033,3244034,229379,3543044,528389,528390,2486375,4563016,1548361,1548362,1466411,1847308,1167469,1167470,4182127,4182096,1167377,1167378,1847411,1466388,1548405,1548406,4563063,2486296,528441,528442,3543099,229500,3244157,3244158,6258815,12034176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_16 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [5093440,3213377,3016770,3016772,3016776,744014,3016784,547219,393875,196662,197143,197207,1487511,197529,393882,744410,197243,744091,940891,940923,940956,197660,743485,940445,1137181,197245,1923134,940446,350750,5093439] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_17 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5562432,2547713,3682370,667651,3485764,471045,1605638,1409127,3485768,471049,1605642,1409131,1409036,1605741,471086,3485807,3485776,471057,1134610,1409139,1409044,1605749,3485815,1409048,1605753,471930,3485819,667708,3682429,2547774,5562495,15544448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_18 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 18) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [5562432,2547713,3682370,667651,3485764,471045,1605638,1409127,3485768,471049,1605642,1409131,1409036,1605741,471086,3485807,3485776,471057,1134610,1409139,1409044,1605749,3485815,1409048,1605753,471930,3485819,667708,3682429,2547774,5562495,15544448] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_19 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 19) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [6031424,3016705,3016706,2051,4151364,1136645,1136646,1878119,3954760,940041,940042,2074731,2074636,940141,940142,3954799,3954768,940049,940050,2074739,2074644,940149,940150,3954807,1878040,1136761,1136762,4151419,2108,3016829,3016830,6031487,18090112] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_20 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 20) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [5412928,2697217,3532866,817219,3336260,620549,405542,3336264,620553,405547,442380,1456237,621070,1314863,3336272,620561,215058,2752563,1259540,1456245,621334,602775,1259544,1456249,621338,602779,2735003,817820,3532925,1862046,836126,5412927,166016] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_21 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 21) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288768 1 [5881920,2867201,3166210,151555,4001860,987141,1286214,1728615,3805256,790537,1089546,1925227,1925132,1089645,790574,3805295,3805264,790545,1089554,1925235,1925140,1089653,790582,3805303,1728536,1286265,987258,4001915,151612,3166333,2867262,5881983,14180480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_22 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 22) := by
  exact byWindow _ _ _ _ _ _ 65873 2930288768 1 [5881920,2867201,3166210,151555,4001860,987141,1286214,1728615,3805256,790537,1089546,1925227,1925132,1089645,790574,3805295,3805264,790545,1089554,1925235,1925140,1089653,790582,3805303,1728536,1286265,987258,4001915,151612,3166333,2867262,5881983,14180480] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_23 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 23) := by
  exact byWindow _ _ _ _ _ _ 69889 4008241280 1 [6350912,3336193,3336194,321539,3635204,620549,620550,2394215,4470856,1456137,1456138,1558635,1755212,1259629,1259630,4274287,4274256,1259537,1259538,1755251,1558548,1456245,1456246,4470903,2394136,620665,620666,3635323,321596,3336317,3336318,6350975,16529536] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_24 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [4902976,3207233,3022914,2826308,2826312,172622,2826320,750227,12918,172886,578071,602711,393847,320151,357273,799386,173018,148091,959131,775003,947067,172636,578460,418780,160764,958525,528797,1131037,406141,2666558,541086,4902975] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_25 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 25) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [5371968,2357249,3676226,661571,3491908,477189,3295304,280585,757770,2629675,753676,1599597,281102,3295312,280593,841746,657459,1415188,1599605,281366,2717751,578199,1218584,1796217,477978,1435707,2056859,662172,3676285,1796510,561694,5371967,288896] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_26 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 26) := by
  exact byWindow _ _ _ _ _ _ 65821 572530688 1 [5371968,2357249,3676226,661571,3491908,477189,3295304,280585,757770,2629675,753676,1599597,281102,3295312,280593,841746,657459,1415188,1599605,281366,2717751,578199,1218584,1796217,477978,1435707,2056859,662172,3676285,1796510,561694,5371967,288896] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_27 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 27) := by
  exact byWindow _ _ _ _ _ _ 65905 235407368 1 [5840960,2826241,2826242,188515,4145220,1130565,1130566,4882471,3960904,946185,946186,2068587,3764304,749585,749586,2265203,786487,2998935,1884184,1130617,1130618,4145275,750205,766621,947069,177053,1516126,1123166,189534,5840959] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_28 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 28) := by
  exact byWindow _ _ _ _ _ _ 65845 168298496 1 [5222464,2506753,3526722,811011,3342404,626757,3145800,430089,823306,1265771,2555949,3145808,430097,1450002,1265779,184373,283030,148118,2715703,430711,1069080,1646713,627354,3342459,811868,1155133,2372253,786846,1266270,455518,5222463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_29 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 29) := by
  exact byWindow _ _ _ _ _ _ 66865 180881544 1 [5691456,2676737,2975746,39011,3995716,981061,1280006,1734759,3811400,796681,1095754,1919083,1515532,299053,600654,3614767,3614800,600081,899090,2115699,1918996,1095733,796790,3811447,1734680,1280121,981050,3995771,38940,2975805,2676798,5691455,1255552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_30 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 30) := by
  exact byWindow _ _ _ _ _ _ 66865 180881544 1 [5691456,2676737,2975746,39011,3995716,981061,1280006,1734759,3811400,796681,1095754,1919083,1515532,299053,600654,3614767,3614800,600081,899090,2115699,1918996,1095733,796790,3811447,1734680,1280121,981050,3995771,38940,2975805,2676798,5691455,1255552] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window22_31 : Window (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 (@selector 5 31) := by
  exact byWindow _ _ _ _ _ _ 1115905 15261824 1 [6160448,3145729,3145730,131075,3444740,430085,430086,2584679,4464712,1450057,1450058,1564715,1749004,1265773,1265774,4280431,4280400,1265681,1265682,1749107,1564756,1450101,1450102,4464759,2154520,431066,3444795,131132,3145789,3145790,6160447,1347712] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime22 : Local (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) 7 (![736,736,663,414,459] : Fin 5 → ℤ) 507 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 5), ∃ r ∈ range 32, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window22_0
  · exact window22_1
  · exact window22_2
  · exact window22_3
  · exact window22_4
  · exact window22_5
  · exact window22_6
  · exact window22_7
  · exact window22_8
  · exact window22_9
  · exact window22_10
  · exact window22_11
  · exact window22_12
  · exact window22_13
  · exact window22_14
  · exact window22_15
  · exact window22_16
  · exact window22_17
  · exact window22_18
  · exact window22_19
  · exact window22_20
  · exact window22_21
  · exact window22_22
  · exact window22_23
  · exact window22_24
  · exact window22_25
  · exact window22_26
  · exact window22_27
  · exact window22_28
  · exact window22_29
  · exact window22_30
  · exact window22_31

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.FivePartner OMA.TwoPartner

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_0 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 0) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [102464,61505,61506,61508,61512,20525,61520,20883,41623,21466,21147,21339,21371,21404,20893,21021,21117,20542,20894,21022,102463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_1 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 1) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [108608,55297,67650,14339,67652,14341,26630,26727,67656,14345,26634,26731,26636,26733,14382,67695,67664,14353,26642,26739,26644,26741,14390,67703,26648,26745,14394,67707,14396,67709,55358,108671,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_2 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 2) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [108608,55297,67650,14339,67652,14341,26630,26727,67656,14345,26634,26731,26636,26733,14382,67695,67664,14353,26642,26739,26644,26741,14390,67703,26648,26745,14394,67707,14396,67709,55358,108671,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_3 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 3) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [114752,61441,61442,8195,73796,20485,20486,32871,73800,20489,20490,32875,32780,20589,20590,73839,73808,20497,20498,32883,32788,20597,20598,73847,32792,20601,20602,73851,8252,61565,61566,114815,327808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_4 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 4) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [108608,55297,67650,14339,67652,14341,26630,26727,67656,14345,26634,26731,26636,26733,14382,67695,67664,14353,26642,26739,26644,26741,14390,67703,26648,26745,14394,67707,14396,67709,55358,108671,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_5 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 5) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [114752,61441,61442,8195,73796,20485,20486,32871,73800,20489,20490,32875,32780,20589,20590,73839,73808,20497,20498,32883,32788,20597,20598,73847,32792,20601,20602,73851,8252,61565,61566,114815,327808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_6 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 6) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [114752,61441,61442,8195,73796,20485,20486,32871,73800,20489,20490,32875,32780,20589,20590,73839,73808,20497,20498,32883,32788,20597,20598,73847,32792,20601,20602,73851,8252,61565,61566,114815,327808] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_7 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 7) := by
  exact byWindow _ _ _ _ _ _ 65793 4276676736 1 [120896,67585,67586,14339,67588,14341,14342,39015,79944,26633,26634,26731,26636,26733,26734,79983,79952,26641,26642,26739,26644,26741,26742,79991,38936,14457,14458,67707,14460,67709,67710,120959,280704] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_8 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 8) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [100416,63553,59458,59460,59464,14926,59472,10643,8851,4150,4631,4695,29335,5017,8858,15322,4731,15003,19291,19323,19356,5148,14397,18845,23069,4733,38974,18846,6686,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_9 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 9) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [106560,53249,69698,20515,65604,12293,8230,65608,12297,4107,24588,28781,12814,16431,65616,12305,4114,8212,28789,13078,49815,24600,28793,13082,28731,37275,17308,69757,37278,16926,106559] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_10 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 10) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_11 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 11) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18477,18542,71791,71760,18449,18450,34931,34836,18485,18550,71799,30744,22649,22650,75899,6204,59453,59518,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_12 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 12) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_13 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 13) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18477,18542,71791,71760,18449,18450,34931,34836,18485,18550,71799,30744,22649,22650,75899,6204,59453,59518,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_14 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 14) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18542,71791,71760,18449,18450,34931,34836,18549,18550,71799,30744,22649,22650,75899,6204,59517,59518,112767,325760] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_15 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 15) := by
  exact byWindow _ _ _ _ _ _ 65793 4243122304 1 [118848,65537,65538,12291,65540,12293,12294,41063,81992,28681,28682,24683,28684,24685,24686,77935,77904,24593,24594,28787,24596,28789,28790,82039,40984,12345,12410,65659,12412,65661,65662,118911,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_16 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 16) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [100416,63553,59458,59460,59464,14926,59472,10643,8851,4150,4631,4695,29335,5017,8858,15322,4731,15003,19291,19323,19356,5148,14397,18845,23069,4733,38974,18846,6686,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_17 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 17) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_18 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 18) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [106560,53249,69698,20515,65604,12293,8230,65608,12297,4107,24588,28781,12814,16431,65616,12305,4114,8212,28789,13078,49815,24600,28793,13082,28731,37275,17308,69757,37278,16926,106559] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_19 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 19) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18478,71791,71760,18449,18450,34931,34836,18549,18486,71799,30744,22649,22650,75899,6204,59517,59454,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_20 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 20) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_21 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 21) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18542,71791,71760,18449,18450,34931,34836,18549,18550,71799,30744,22649,22650,75899,6204,59517,59518,112767,325760] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_22 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 22) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18477,18542,71791,71760,18449,18450,34931,34836,18485,18550,71799,30744,22649,22650,75899,6204,59453,59518,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_23 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 23) := by
  exact byWindow _ _ _ _ _ _ 65793 4209567872 1 [118848,65537,65538,12291,65540,12293,12294,41063,81992,28681,28682,24683,28684,24685,24686,77935,77904,24593,24594,28787,24596,28789,28790,82039,40984,12409,12346,65659,12412,65661,65662,118911,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_24 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 24) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [98368,61505,61506,57412,57416,8782,57424,25235,9046,12887,12919,9113,9114,9178,25243,13147,13179,9115,8860,9116,5084,5116,32829,8605,21021,32830,8606,21022,98367] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_25 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 25) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [104512,51201,67650,67652,14341,2055,63560,10249,26636,26733,4142,49199,63568,10257,2066,14995,12308,26741,11030,30775,6775,22552,30841,2842,13210,67643,15260,67709,24990,27166,104511] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_26 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 26) := by
  exact byWindow _ _ _ _ _ _ 65813 168298496 1 [104512,51201,67650,14339,67652,4134,10279,63560,10249,26634,26731,10638,26671,63568,10257,12306,26739,2068,14741,11094,37527,22552,30841,15258,67707,2908,13212,67645,24990,27230,104511,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_27 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 27) := by
  exact byWindow _ _ _ _ _ _ 65809 180881536 1 [110656,57345,57346,4099,73796,20486,32871,73800,20489,32875,20492,16974,28719,69712,16401,16402,36979,32788,21141,20598,73847,32792,20601,21146,73851,4156,57405,57406,110655,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_28 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 28) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [104512,51201,67650,14339,67652,14341,20486,22631,63560,10249,26634,26731,26636,26733,63599,63568,10257,26642,26739,26644,26741,10870,63607,22552,30841,14394,67707,14396,67709,51262,104575,276608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_29 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 29) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16429,16494,69743,69712,16401,16402,36979,32788,20533,20598,73847,32792,20601,20602,73851,4156,57405,57470,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_30 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 30) := by
  exact byWindow _ _ _ _ _ _ 65809 3437807744 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16429,16494,69743,69712,16401,16402,36979,32788,20597,20598,73847,32792,20537,20602,73851,4156,57405,57470,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_31 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 31) := by
  exact byWindow _ _ _ _ _ _ 65793 4041795712 1 [116800,63489,63490,10243,63492,10245,10246,43111,79944,26633,26634,26731,26636,26733,26734,79983,79952,26641,26642,26739,26644,26741,26742,79991,43032,10297,10298,63547,10364,63613,63614,116863,192640] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_32 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 32) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [100416,63553,59458,59460,59464,14926,59472,10643,8851,4150,4631,4695,29335,5017,8858,15322,4731,15003,19291,19323,19356,5148,14397,18845,23069,4733,38974,18846,6686,100415] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_33 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 33) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_34 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 34) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [106560,53249,69698,16387,65604,12293,28678,24679,65608,12297,28682,24683,24588,28781,12334,65647,65616,12305,16402,24691,24596,28789,65655,24600,28793,13178,65659,16444,69757,53310,106623,278656] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_35 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 35) := by
  exact byWindow _ _ _ _ _ _ 65809 4008241280 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18542,71791,71760,18449,18450,34931,34836,18549,18550,71799,30744,22649,22650,75899,6204,59517,59518,112767,325760] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_36 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 36) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [106560,53249,69698,20515,65604,12293,8230,65608,12297,4107,24588,28781,12814,16431,65616,12305,4114,8212,28789,13078,49815,24600,28793,13082,28731,37275,17308,69757,37278,16926,106559] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_37 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 37) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18478,71791,71760,18449,18450,34931,34836,18549,18486,71799,30744,22649,22650,75899,6204,59517,59454,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_38 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 38) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [112704,59393,59394,6147,75844,22533,22534,30823,71752,18441,18442,34923,34828,18541,18478,71791,71760,18449,18450,34931,34836,18549,18486,71799,30744,22649,22650,75899,6204,59517,59454,112767,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_39 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 39) := by
  exact byWindow _ _ _ _ _ _ 65793 4008241280 1 [118848,65537,65538,12291,65540,12293,12294,41063,81992,28681,28682,24683,28684,24685,24686,77935,77904,24593,24594,28787,24596,28789,28790,82039,40984,12409,12410,65659,12348,65661,65662,118911,266368] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_40 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 40) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [98368,61505,61506,57412,57416,8782,57424,25235,9046,12887,12919,9113,9114,9178,25243,13147,13179,9115,8860,9116,5084,5116,32829,8605,21021,32830,8606,21022,98367] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_41 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 41) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [104512,51201,67650,67652,14341,2055,63560,10249,26636,26733,4142,49199,63568,10257,2066,14995,12308,26741,11030,30775,6775,22552,30841,2842,13210,67643,15260,67709,24990,27166,104511] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_42 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 42) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [104512,51201,67650,14339,67652,14341,20486,22631,63560,10249,26634,26731,26636,26733,63599,63568,10257,26642,26739,26644,26741,10870,63607,22552,30841,14394,67707,14396,67709,51262,104575,276608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_43 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 43) := by
  exact byWindow _ _ _ _ _ _ 65809 3469265024 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16429,16494,69743,69712,16401,16402,36979,32788,20533,20598,73847,32792,20601,20602,73851,4156,57405,57470,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_44 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 44) := by
  exact byWindow _ _ _ _ _ _ 65813 168298496 1 [104512,51201,67650,14339,67652,4134,10279,63560,10249,26634,26731,10638,26671,63568,10257,12306,26739,2068,14741,11094,37527,22552,30841,15258,67707,2908,13212,67645,24990,27230,104511,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_45 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 45) := by
  exact byWindow _ _ _ _ _ _ 65809 180881536 1 [110656,57345,57346,4099,73796,20486,32871,73800,20489,32875,20492,16974,28719,69712,16401,16402,36979,32788,21141,20598,73847,32792,20601,21146,73851,4156,57405,57406,110655,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_46 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 46) := by
  exact byWindow _ _ _ _ _ _ 65809 2867374208 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16493,16430,69743,69712,16401,16402,36979,32788,20597,20598,73847,32792,20601,20538,73851,4156,57469,57406,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_47 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 47) := by
  exact byWindow _ _ _ _ _ _ 65793 3437815936 1 [116800,63489,63490,10243,63492,10245,10246,43111,79944,26633,26634,26731,26636,26733,26734,79983,79952,26641,26642,26739,26644,26741,26742,79991,43032,10297,10362,63611,10300,63549,63614,116863,192640] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_48 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 48) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [98368,61505,61506,57412,57416,8782,57424,25235,9046,12887,12919,9113,9114,9178,25243,13147,13179,9115,8860,9116,5084,5116,32829,8605,21021,32830,8606,21022,98367] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_49 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 49) := by
  exact byWindow _ _ _ _ _ _ 65813 2863179904 1 [104512,51201,67650,14339,67652,14341,20486,22631,63560,10249,26634,26731,26636,26733,63599,63568,10257,26642,26739,26644,26741,10870,63607,22552,30841,14394,67707,14396,67709,51262,104575,276608] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_50 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 50) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [104512,51201,67650,67652,14341,2055,63560,10249,26636,26733,4142,49199,63568,10257,2066,14995,12308,26741,11030,30775,6775,22552,30841,2842,13210,67643,15260,67709,24990,27166,104511] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_51 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 51) := by
  exact byWindow _ _ _ _ _ _ 65809 2930288768 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16493,16430,69743,69712,16401,16402,36979,32788,20597,20534,73847,32792,20601,20602,73851,4156,57469,57406,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_52 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 52) := by
  exact byWindow _ _ _ _ _ _ 65813 168298496 1 [104512,51201,67650,14339,67652,4134,10279,63560,10249,26634,26731,10638,26671,63568,10257,12306,26739,2068,14741,11094,37527,22552,30841,15258,67707,2908,13212,67645,24990,27230,104511,2176] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_53 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 53) := by
  exact byWindow _ _ _ _ _ _ 65809 2867374208 1 [110656,57345,57346,4099,73796,20485,20486,32871,73800,20489,20490,32875,36876,16493,16430,69743,69712,16401,16402,36979,32788,20597,20598,73847,32792,20601,20538,73851,4156,57469,57406,110719,229504] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_54 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 54) := by
  exact byWindow _ _ _ _ _ _ 65809 180881536 1 [110656,57345,57346,4099,73796,20486,32871,73800,20489,32875,20492,16974,28719,69712,16401,16402,36979,32788,21141,20598,73847,32792,20601,21146,73851,4156,57405,57406,110655,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_55 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 55) := by
  exact byWindow _ _ _ _ _ _ 65793 2867390592 1 [116800,63489,63490,10243,63492,10245,10246,43111,79944,26633,26634,26731,26636,26733,26734,79983,79952,26641,26642,26739,26644,26741,26742,79991,43032,10361,10298,63611,10300,63613,63550,116863,192640] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_56 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 56) := by
  exact byWindow _ _ _ _ _ _ 65815 0 1 [96320,59457,59458,59460,55368,2638,55376,23187,6774,2902,6743,19095,8857,8986,15322,8251,10843,11131,31643,6812,17244,14397,16797,10877,19229,24638,16798,18974,96319] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_57 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 57) := by
  exact byWindow _ _ _ _ _ _ 65813 572530688 1 [102464,49153,65602,65604,12293,65608,12297,16396,24685,36911,61520,8209,8851,24596,28789,13078,53303,4631,4759,24600,28793,8986,5018,57403,8827,12956,65661,29086,21022,102463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_58 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 58) := by
  exact byWindow _ _ _ _ _ _ 65813 168298496 1 [102464,49153,65602,12291,65604,32807,65608,12297,16394,24683,4493,61520,8209,24594,28787,8597,13142,12343,49815,24600,28793,12954,65659,9052,5020,57405,8829,29086,21086,102463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_59 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 59) := by
  exact byWindow _ _ _ _ _ _ 65809 180881536 1 [108608,55297,55298,2051,71748,18438,34919,71752,18441,34923,16396,19022,34863,71760,18449,18450,34931,34836,19093,18550,71799,34840,18553,19098,71803,2108,55357,55358,108607,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_60 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 60) := by
  exact byWindow _ _ _ _ _ _ 65813 11010176 1 [102464,49153,65602,12291,65604,12293,16390,24679,65608,32811,4621,61520,8209,24594,28787,24596,28789,12950,65655,8729,13274,12347,49819,9180,5148,57405,8829,29214,21086,102463] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_61 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 61) := by
  exact byWindow _ _ _ _ _ _ 65809 168347776 1 [108608,55297,55298,2051,71748,18438,34919,71752,18441,18442,34923,34828,18542,71791,71760,18449,34931,16404,19286,34871,19031,34840,18553,19354,71803,2108,55357,55358,108607,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem window23_62 : Window (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 (@selector 6 62) := by
  exact byWindow _ _ _ _ _ _ 65809 11061376 1 [108608,55297,55298,2051,71748,18437,18438,34919,71752,18442,34923,34828,18542,71791,71760,18449,34931,34836,18549,71799,16408,19418,34875,19035,19323,2108,55357,55358,108607,12416] (by decide +kernel)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem regime23 : Local (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) 8 (![13,13,13,9,9,9] : Fin 6 → ℤ) 10 := by
  intro M hM
  have allM : ∀ X : Finset (Fin 6), ∃ r ∈ range 64, selector r = X := by decide +kernel
  obtain ⟨r,hr,rfl⟩ := allM M
  have hn := mem_range.mp hr
  interval_cases r
  · exact window23_0
  · exact window23_1
  · exact window23_2
  · exact window23_3
  · exact window23_4
  · exact window23_5
  · exact window23_6
  · exact window23_7
  · exact window23_8
  · exact window23_9
  · exact window23_10
  · exact window23_11
  · exact window23_12
  · exact window23_13
  · exact window23_14
  · exact window23_15
  · exact window23_16
  · exact window23_17
  · exact window23_18
  · exact window23_19
  · exact window23_20
  · exact window23_21
  · exact window23_22
  · exact window23_23
  · exact window23_24
  · exact window23_25
  · exact window23_26
  · exact window23_27
  · exact window23_28
  · exact window23_29
  · exact window23_30
  · exact window23_31
  · exact window23_32
  · exact window23_33
  · exact window23_34
  · exact window23_35
  · exact window23_36
  · exact window23_37
  · exact window23_38
  · exact window23_39
  · exact window23_40
  · exact window23_41
  · exact window23_42
  · exact window23_43
  · exact window23_44
  · exact window23_45
  · exact window23_46
  · exact window23_47
  · exact window23_48
  · exact window23_49
  · exact window23_50
  · exact window23_51
  · exact window23_52
  · exact window23_53
  · exact window23_54
  · exact window23_55
  · exact window23_56
  · exact window23_57
  · exact window23_58
  · exact window23_59
  · exact window23_60
  · exact window23_61
  · exact window23_62
  · exact False.elim ((by decide +kernel : ¬ (@selector 6 63).card ≤ 5) hM)

end OMA.ThreeReplay

namespace OMA.ThreeReplay
open Finset OMA.PhanSupport OMA.PhanTransfer

def Covered {k : ℕ} (s t : Fin 3 → Fin k) : Prop :=
  ∀ f : Fin 8, ∃ (g : ℕ) (w : Fin k→ℤ) (w₀ : ℤ), (g=f.val ∨ g=8) ∧
    (∀ i, 0<w i) ∧ 0<w₀ ∧ Local s t g w w₀

private theorem shape0 : Covered (![0,1,2] : Fin 3 → Fin 3) (![1,0,0] : Fin 3 → Fin 3) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime0⟩
private theorem shape1 : Covered (![0,1,2] : Fin 3 → Fin 4) (![1,0,3] : Fin 3 → Fin 4) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime1⟩
private theorem shape2 : Covered (![0,1,2] : Fin 3 → Fin 3) (![1,2,0] : Fin 3 → Fin 3) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime2⟩
private theorem shape3 : Covered (![0,1,2] : Fin 3 → Fin 4) (![1,2,3] : Fin 3 → Fin 4) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime3⟩
private theorem shape4 : Covered (![0,1,2] : Fin 3 → Fin 4) (![1,3,1] : Fin 3 → Fin 4) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime4⟩
private theorem shape5 : Covered (![0,1,2] : Fin 3 → Fin 4) (![1,3,3] : Fin 3 → Fin 4) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime5⟩
private theorem shape6 : Covered (![0,1,2] : Fin 3 → Fin 5) (![1,3,4] : Fin 3 → Fin 5) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime6⟩
private theorem shape7 : Covered (![0,1,2] : Fin 3 → Fin 4) (![3,3,3] : Fin 3 → Fin 4) := by
  intro f
  fin_cases f
  · exact ⟨0, _, _, (.inl rfl), by decide +kernel, by decide, regime7⟩
  · exact ⟨1, _, _, (.inl rfl), by decide +kernel, by decide, regime8⟩
  · exact ⟨2, _, _, (.inl rfl), by decide +kernel, by decide, regime9⟩
  · exact ⟨3, _, _, (.inl rfl), by decide +kernel, by decide, regime10⟩
  · exact ⟨4, _, _, (.inl rfl), by decide +kernel, by decide, regime11⟩
  · exact ⟨5, _, _, (.inl rfl), by decide +kernel, by decide, regime12⟩
  · exact ⟨6, _, _, (.inl rfl), by decide +kernel, by decide, regime13⟩
  · exact ⟨7, _, _, (.inl rfl), by decide +kernel, by decide, regime14⟩
private theorem shape8 : Covered (![0,1,2] : Fin 3 → Fin 5) (![3,3,4] : Fin 3 → Fin 5) := by
  intro f
  fin_cases f
  · exact ⟨0, _, _, (.inl rfl), by decide +kernel, by decide, regime15⟩
  · exact ⟨1, _, _, (.inl rfl), by decide +kernel, by decide, regime16⟩
  · exact ⟨2, _, _, (.inl rfl), by decide +kernel, by decide, regime17⟩
  · exact ⟨3, _, _, (.inl rfl), by decide +kernel, by decide, regime18⟩
  · exact ⟨4, _, _, (.inl rfl), by decide +kernel, by decide, regime19⟩
  · exact ⟨5, _, _, (.inl rfl), by decide +kernel, by decide, regime20⟩
  · exact ⟨6, _, _, (.inl rfl), by decide +kernel, by decide, regime21⟩
  · exact ⟨7, _, _, (.inl rfl), by decide +kernel, by decide, regime22⟩
private theorem shape9 : Covered (![0,1,2] : Fin 3 → Fin 6) (![3,4,5] : Fin 3 → Fin 6) := by
  intro f
  exact ⟨8, _, _, (.inr rfl), by decide +kernel, by decide, regime23⟩

private def Layout {α : Type} [DecidableEq α] (U S : Finset α) (R : α → α → Prop) : Prop :=
  ∃ (k : ℕ) (P : Fin k → α) (s t : Fin 3 → Fin k), Covered s t ∧ Function.Injective P ∧
    (∀ j, P j∈U) ∧ (univ.image (fun l => P (s l)) = S) ∧ (∀ l,R (P (s l)) (P (t l)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout0 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c : α) (uniq : ([a,b,c] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b a) (r2 : R c a) :
    Layout U S₀ R := by
  let P := (![a,b,c] : Fin 3 → α)
  let s := (![0,1,2] : Fin 3 → Fin 3)
  let t := (![1,0,0] : Fin 3 → Fin 3)
  refine ⟨3,P,s,t,shape0,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout1 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d : α) (uniq : ([a,b,c,d] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b a) (r2 : R c d) :
    Layout U S₀ R := by
  let P := (![a,b,c,d] : Fin 4 → α)
  let s := (![0,1,2] : Fin 3 → Fin 4)
  let t := (![1,0,3] : Fin 3 → Fin 4)
  refine ⟨4,P,s,t,shape1,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout2 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c : α) (uniq : ([a,b,c] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b c) (r2 : R c a) :
    Layout U S₀ R := by
  let P := (![a,b,c] : Fin 3 → α)
  let s := (![0,1,2] : Fin 3 → Fin 3)
  let t := (![1,2,0] : Fin 3 → Fin 3)
  refine ⟨3,P,s,t,shape2,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout3 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d : α) (uniq : ([a,b,c,d] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b c) (r2 : R c d) :
    Layout U S₀ R := by
  let P := (![a,b,c,d] : Fin 4 → α)
  let s := (![0,1,2] : Fin 3 → Fin 4)
  let t := (![1,2,3] : Fin 3 → Fin 4)
  refine ⟨4,P,s,t,shape3,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout4 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d : α) (uniq : ([a,b,c,d] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b d) (r2 : R c b) :
    Layout U S₀ R := by
  let P := (![a,b,c,d] : Fin 4 → α)
  let s := (![0,1,2] : Fin 3 → Fin 4)
  let t := (![1,3,1] : Fin 3 → Fin 4)
  refine ⟨4,P,s,t,shape4,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout5 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d : α) (uniq : ([a,b,c,d] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b d) (r2 : R c d) :
    Layout U S₀ R := by
  let P := (![a,b,c,d] : Fin 4 → α)
  let s := (![0,1,2] : Fin 3 → Fin 4)
  let t := (![1,3,3] : Fin 3 → Fin 4)
  refine ⟨4,P,s,t,shape5,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout6 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d e : α) (uniq : ([a,b,c,d,e] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d,e] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a b) (r1 : R b d) (r2 : R c e) :
    Layout U S₀ R := by
  let P := (![a,b,c,d,e] : Fin 5 → α)
  let s := (![0,1,2] : Fin 3 → Fin 5)
  let t := (![1,3,4] : Fin 3 → Fin 5)
  refine ⟨5,P,s,t,shape6,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout7 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d : α) (uniq : ([a,b,c,d] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a d) (r1 : R b d) (r2 : R c d) :
    Layout U S₀ R := by
  let P := (![a,b,c,d] : Fin 4 → α)
  let s := (![0,1,2] : Fin 3 → Fin 4)
  let t := (![3,3,3] : Fin 3 → Fin 4)
  refine ⟨4,P,s,t,shape7,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout8 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d e : α) (uniq : ([a,b,c,d,e] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d,e] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a d) (r1 : R b d) (r2 : R c e) :
    Layout U S₀ R := by
  let P := (![a,b,c,d,e] : Fin 5 → α)
  let s := (![0,1,2] : Fin 3 → Fin 5)
  let t := (![3,3,4] : Fin 3 → Fin 5)
  refine ⟨5,P,s,t,shape8,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem layout9 {α : Type} [DecidableEq α] (U S₀ : Finset α) (R : α → α → Prop)
    (a b c d e f : α) (uniq : ([a,b,c,d,e,f] : List α).Nodup)
    (inside : ∀ x ∈ ([a,b,c,d,e,f] : List α), x∈U) (same : {a,b,c} = S₀)
    (r0 : R a d) (r1 : R b e) (r2 : R c f) :
    Layout U S₀ R := by
  let P := (![a,b,c,d,e,f] : Fin 6 → α)
  let s := (![0,1,2] : Fin 3 → Fin 6)
  let t := (![3,4,5] : Fin 3 → Fin 6)
  refine ⟨6,P,s,t,shape9,?_,?_,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,not_or,List.nodup_nil,and_true] at uniq
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [P,eq_comm]
  · intro i
    apply inside
    fin_cases i <;> simp [P]
  · rw [← same]
    change (univ : Finset (Fin 3)).image (fun l => P (s l)) = {a,b,c}
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [P,s]
  · intro l
    fin_cases l
    · exact r0
    · exact r1
    · exact r2


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
private theorem classify {α : Type} [DecidableEq α] (U : Finset α) (R : α→α→Prop)
    (a b c x y z : α) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hax : a≠x) (hby : b≠y) (hcz : c≠z)
    (aU : a∈U) (bU : b∈U) (cU : c∈U) (xU : x∈U) (yU : y∈U) (zU : z∈U)
    (r0 : R a x) (r1 : R b y) (r2 : R c z) : Layout U {a,b,c} R := by
  by_cases exb : x=b
  · subst x
    by_cases eya : y=a
    · subst y
      by_cases eza : z=a
      · subst z
        apply layout0 U _ R a b c _ _ _ r0 r1 r2
        · simp_all [List.nodup_cons,eq_comm]
        · intro v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl|rfl|rfl <;> assumption
        · rfl
      ·
        by_cases ezb : z=b
        · subst z
          apply layout0 U _ R b a c _ _ _ r1 r0 r2
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl <;> assumption
          · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          apply layout1 U _ R a b c z _ _ _ r0 r1 r2
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl|rfl <;> assumption
          · rfl
    ·
      by_cases eyc : y=c
      · subst y
        by_cases eza : z=a
        · subst z
          apply layout2 U _ R a b c _ _ _ r0 r1 r2
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl <;> assumption
          · rfl
        ·
          by_cases ezb : z=b
          · subst z
            apply layout0 U _ R b c a _ _ _ r1 r2 r0
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            apply layout3 U _ R a b c z _ _ _ r0 r1 r2
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · rfl
      ·
        by_cases eza : z=a
        · subst z
          apply layout3 U _ R c a b y _ _ _ r2 r0 r1
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl|rfl <;> assumption
          · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          by_cases ezb : z=b
          · subst z
            apply layout4 U _ R a b c y _ _ _ r0 r1 r2
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · rfl
          ·
            by_cases ezy : z=y
            · subst z
              apply layout5 U _ R a b c y _ _ _ r0 r1 r2
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · rfl
            ·
              apply layout6 U _ R a b c y z _ _ _ r0 r1 r2
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
              · rfl
  ·
    by_cases exc : x=c
    · subst x
      by_cases eya : y=a
      · subst y
        by_cases eza : z=a
        · subst z
          apply layout0 U _ R a c b _ _ _ r0 r2 r1
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl <;> assumption
          · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          by_cases ezb : z=b
          · subst z
            apply layout2 U _ R a c b _ _ _ r0 r2 r1
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            apply layout3 U _ R b a c z _ _ _ r1 r0 r2
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
      ·
        by_cases eyc : y=c
        · subst y
          by_cases eza : z=a
          · subst z
            apply layout0 U _ R c a b _ _ _ r2 r0 r1
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            by_cases ezb : z=b
            · subst z
              apply layout0 U _ R c b a _ _ _ r2 r1 r0
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              apply layout4 U _ R a c b z _ _ _ r0 r2 r1
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          by_cases eza : z=a
          · subst z
            apply layout1 U _ R a c b y _ _ _ r0 r2 r1
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            by_cases ezb : z=b
            · subst z
              apply layout3 U _ R a c b y _ _ _ r0 r2 r1
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              by_cases ezy : z=y
              · subst z
                apply layout5 U _ R a c b y _ _ _ r0 r2 r1
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
              ·
                apply layout6 U _ R a c b z y _ _ _ r0 r2 r1
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
    ·
      by_cases eya : y=a
      · subst y
        by_cases eza : z=a
        · subst z
          apply layout4 U _ R b a c x _ _ _ r1 r0 r2
          · simp_all [List.nodup_cons,eq_comm]
          · intro v hv
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
            rcases hv with rfl|rfl|rfl|rfl <;> assumption
          · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          by_cases ezb : z=b
          · subst z
            apply layout3 U _ R c b a x _ _ _ r2 r1 r0
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            by_cases ezx : z=x
            · subst z
              apply layout5 U _ R b a c x _ _ _ r1 r0 r2
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              apply layout6 U _ R b a c x z _ _ _ r1 r0 r2
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
      ·
        by_cases eyc : y=c
        · subst y
          by_cases eza : z=a
          · subst z
            apply layout3 U _ R b c a x _ _ _ r1 r2 r0
            · simp_all [List.nodup_cons,eq_comm]
            · intro v hv
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
              rcases hv with rfl|rfl|rfl|rfl <;> assumption
            · ext v; simp only [mem_insert,mem_singleton]; tauto
          ·
            by_cases ezb : z=b
            · subst z
              apply layout1 U _ R b c a x _ _ _ r1 r2 r0
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              by_cases ezx : z=x
              · subst z
                apply layout5 U _ R b c a x _ _ _ r1 r2 r0
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
              ·
                apply layout6 U _ R b c a z x _ _ _ r1 r2 r0
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
        ·
          by_cases eyx : y=x
          · subst y
            by_cases eza : z=a
            · subst z
              apply layout5 U _ R c a b x _ _ _ r2 r0 r1
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              by_cases ezb : z=b
              · subst z
                apply layout5 U _ R c b a x _ _ _ r2 r1 r0
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
              ·
                by_cases ezx : z=x
                · subst z
                  apply layout7 U _ R a b c x _ _ _ r0 r1 r2
                  · simp_all [List.nodup_cons,eq_comm]
                  · intro v hv
                    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                    rcases hv with rfl|rfl|rfl|rfl <;> assumption
                  · rfl
                ·
                  apply layout8 U _ R a b c x z _ _ _ r0 r1 r2
                  · simp_all [List.nodup_cons,eq_comm]
                  · intro v hv
                    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                    rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                  · rfl
          ·
            by_cases eza : z=a
            · subst z
              apply layout6 U _ R c a b x y _ _ _ r2 r0 r1
              · simp_all [List.nodup_cons,eq_comm]
              · intro v hv
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
              · ext v; simp only [mem_insert,mem_singleton]; tauto
            ·
              by_cases ezb : z=b
              · subst z
                apply layout6 U _ R c b a y x _ _ _ r2 r1 r0
                · simp_all [List.nodup_cons,eq_comm]
                · intro v hv
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                  rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                · ext v; simp only [mem_insert,mem_singleton]; tauto
              ·
                by_cases ezx : z=x
                · subst z
                  apply layout8 U _ R a c b x y _ _ _ r0 r2 r1
                  · simp_all [List.nodup_cons,eq_comm]
                  · intro v hv
                    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                    rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                  · ext v; simp only [mem_insert,mem_singleton]; tauto
                ·
                  by_cases ezy : z=y
                  · subst z
                    apply layout8 U _ R b c a y x _ _ _ r1 r2 r0
                    · simp_all [List.nodup_cons,eq_comm]
                    · intro v hv
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                      rcases hv with rfl|rfl|rfl|rfl|rfl <;> assumption
                    · ext v; simp only [mem_insert,mem_singleton]; tauto
                  ·
                    apply layout9 U _ R a b c x y z _ _ _ r0 r1 r2
                    · simp_all [List.nodup_cons,eq_comm]
                    · intro v hv
                      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
                      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
                    · rfl

/- Exactly three missing coatoms suffice for arbitrary nonnegative rank-layer coefficients. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
theorem three_missing_coordinate {α : Type} [DecidableEq α] (U : Finset α) (F : Finset (Finset α))
    (hU : U∈F) (sub : ∀ X∈F,X⊆U) (union : ∀X∈F,∀Y∈F,X∪Y∈F)
    (m : ℕ) (size : U.card=m+5) (three : (U.filter (fun i => U.erase i∉F)).card=3)
    (c₀ : Finset α→ℝ) (nn : ∀B,0≤c₀ B) :
    ∃ i∈U, (∑ A∈F.filter (i ∉ ·),∑ B∈A.powersetCard m,c₀ B) ≤
      ∑ A∈F.filter (i ∈ ·),∑ B∈(A.erase i).powersetCard m,c₀ B := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp three
  have exactly (v) : (v∈U ∧ U.erase v∉F) ↔ v∈({a,b,c} : Finset α) := by
    rw [←eq,mem_filter]
  have hA := (exactly a).mpr (by simp)
  have hB := (exactly b).mpr (by simp)
  have hC := (exactly c).mpr (by simp)
  obtain ⟨x,xU,ax,rx⟩ := OMA.TwoPartner.missing_coatom_forces U F sub union (by omega) a hA.2
  obtain ⟨y,yU,by',ry⟩ := OMA.TwoPartner.missing_coatom_forces U F sub union (by omega) b hB.2
  obtain ⟨z,zU,cz,rz⟩ := OMA.TwoPartner.missing_coatom_forces U F sub union (by omega) c hC.2
  obtain ⟨k,P,s,t,cov,inj,inside,same,forces⟩ :=
    classify U (fun i j => ∀ X∈F,i∉X → j∉X) a b c x y z ab ac bc ax by' cz
      hA.1 hB.1 hC.1 xU yU zU rx ry rz
  let pairs := fun l => ({P (s l),P (t l)} : Finset α) ∈ complementFamily U F
  have encode : ∀ b : Fin 3 → Bool, ∃ f : Fin 8, ∀ l, f.val.testBit l.val=b l := by decide +kernel
  obtain ⟨f,bits⟩ := encode (fun l => decide (pairs l))
  obtain ⟨g,w,w₀,fg,positive,p₀,proved⟩ := cov f
  apply marked_coordinate s t g w w₀ proved P inj positive p₀ U F hU sub union m size inside _ (fun X hX l => forces l X hX) _ c₀ nn
  · intro v vU ne
    by_contra hm
    have mem := (exactly v).mp ⟨vU,hm⟩
    rw [← same] at mem
    obtain ⟨l,_,e⟩ := mem_image.mp mem
    exact ne l e
  · intro hg l
    rcases fg with rfl|rfl
    · rw [bits]
      exact (decide_eq_true_iff).symm
    · omega

end OMA.ThreeReplay

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2_H1_R1.H3 := by
  intro n m F x _ hU closed _ hx
  obtain ⟨U,top,size,sub,three⟩ := hU
  obtain ⟨i,_,bound⟩ := OMA.ThreeReplay.three_missing_coordinate U F top sub closed m size three
    (fun B => ∏ j∈B,x j) (fun B => Finset.prod_nonneg (fun j _ => hx j))
  exact ⟨i,bound⟩
