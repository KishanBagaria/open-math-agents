import OMAStatements.S_mo_250290
import Mathlib.Computability.RE
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Function.Iterate

namespace OMA.WordOverlap

/-- Every state of a deterministic finite orbit occurs before its cardinality. -/
theorem earlier_state {α : Type*} [Fintype α] (S : ℕ → α)
    (step : ∀ i j, S i = S j → S (i+1) = S (j+1)) (n : ℕ) :
    ∃ i < Fintype.card α, S i = S n := by
  let C := Fintype.card α
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C+1) => S t.val) (by simp [C])
  have rep : ∃ i j : ℕ, i < j ∧ j ≤ C ∧ S i = S j := by
    by_cases h : a.val < b.val
    · exact ⟨a.val,b.val,h,by omega,eq⟩
    · exact ⟨b.val,a.val,by have := Fin.val_ne_of_ne ne; omega,by omega,eq.symm⟩
  obtain ⟨i,j,ij,jc,hij⟩ := rep
  have shift (k : ℕ) : S (i+k) = S (j+k) := by
    induction k with
    | zero => simpa using hij
    | succ k ih => exact step _ _ ih
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < C
    · exact ⟨n,h,rfl⟩
    · have hs := shift (n-j)
      rw [show j+(n-j)=n by omega] at hs
      obtain ⟨t,ht,he⟩ := ih (i+(n-j)) (by omega)
      exact ⟨t,ht,he.trans hs⟩

private theorem take_clip {α : Type*} (K : ℕ) (l r : List α) :
    ((l.take K)++(r.take K)).take K = (l++r).take K := by
  rw [List.take_append, List.take_append, List.take_take, List.take_take, List.length_take]
  simp only [Nat.min_self]
  congr 1
  congr 1
  omega

private theorem take_flat_congr {α β : Type*} (K : ℕ) (w : List α) (f g : α → List β)
    (h : ∀ a ∈ w, (f a).take K = (g a).take K) :
    (w.flatMap f).take K = (w.flatMap g).take K := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.flatMap_cons]
    rw [← take_clip, ← take_clip K (g a) (w.flatMap g),h a (by simp),ih (by
      intro x hx; exact h x (by simp [hx]))]

private theorem word_letters (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (N : ℕ)
    (closed : ∀ a < N, ∀ x ∈ σ a, x < N) (t a : ℕ) (ha : a < N) :
    ∀ x ∈ W t a, x < N := by
  induction t generalizing a with
  | zero => simpa [initial] using ha
  | succ t ih =>
    intro x hx
    rw [expand] at hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatMap.mp hx
    exact ih b (closed a ha b hb) x hx

private theorem take_pigeon (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (N L : ℕ)
    (closed : ∀ a < N, ∀ x ∈ σ a, x < N) (n : ℕ) :
    ∃ i < ((N+1)^L)^N, ∀ a < N, (W i a).take L =
        (W n a).take L := by
  let cut (x : ℕ) := if hx : x < N then some (⟨x,hx⟩ : Fin N) else none
  let S (t : ℕ) (a : Fin N) (j : Fin L) := ((W t a.val)[j.val]?).bind cut
  have restore (t : ℕ) (a : Fin N) (j : Fin L) :
      (S t a j).map Fin.val = (W t a.val)[j.val]? := by
    dsimp [S]
    cases hx : (W t a.val)[j.val]? with
    | none => rfl
    | some x =>
      have hlt := word_letters σ W initial expand N closed t a.val a.isLt x (List.mem_of_getElem? hx)
      simp [cut,hlt]
  have decode {i j : ℕ} (h : S i = S j) (a : Fin N) :
      (W i a.val).take L = (W j a.val).take L := by
    apply List.ext_getElem?
    intro n
    simp only [List.getElem?_take]
    split
    · rename_i hlt
      rw [← restore i a ⟨n,hlt⟩, ← restore j a ⟨n,hlt⟩,h]
    · rfl
  have step : ∀ i j, S i = S j → S (i+1) = S (j+1) := by
    intro i j h
    funext a b
    have hw : (W (i+1) a.val).take L = (W (j+1) a.val).take L := by
      rw [expand,expand]
      exact take_flat_congr L (σ a.val) _ _ fun x hx => decode h ⟨x,closed _ a.isLt x hx⟩
    have he := congrArg (fun w : List ℕ => w[b.val]?) hw
    simp only [List.getElem?_take, if_pos b.isLt] at he
    exact congrArg (fun v => v.bind cut) he
  obtain ⟨i,hi,h⟩ := earlier_state S step n
  refine ⟨i,?_,fun a ha => decode h ⟨a,ha⟩⟩
  simpa using hi

theorem bounded_prefix {N L : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (closed : ∀ a < N, ∀ x ∈ σ a, x < N)
    (w : List ℕ) (hw : w.length ≤ L) (a : ℕ) (ha : a < N) (n : ℕ)
    (h : w.IsPrefix (W n a)) :
    ∃ i < ((N+1)^L)^N, w.IsPrefix (W i a) := by
  obtain ⟨i,hi,eq⟩ := take_pigeon σ W initial expand N L closed n
  refine ⟨i,hi,List.prefix_iff_eq_take.mpr ?_⟩
  have ee := congrArg (fun v : List ℕ => v.take w.length) (eq a ha)
  simp only [List.take_take, Nat.min_eq_left hw] at ee
  exact (List.prefix_iff_eq_take.mp h).trans ee.symm

theorem bounded_suffix {N L : ℕ} (σ : ℕ → List ℕ) (W : ℕ → ℕ → List ℕ)
    (initial : ∀ a, W 0 a = [a]) (expand : ∀ t a, W (t+1) a = (σ a).flatMap (W t)) (closed : ∀ a < N, ∀ x ∈ σ a, x < N)
    (w : List ℕ) (hw : w.length ≤ L) (a : ℕ) (ha : a < N) (n : ℕ)
    (h : w.IsSuffix (W n a)) :
    ∃ i < ((N+1)^L)^N, w.IsSuffix (W i a) := by
  have ht := List.reverse_prefix.mpr h
  obtain ⟨i,hi,h⟩ := bounded_prefix (L := L) (fun x => (σ x).reverse)
    (fun t b => (W t b).reverse) (fun b => by simp [initial])
    (fun t b => by simp only [expand,List.reverse_flatMap,Function.comp_def])
    (fun a ha x hx => closed a ha x (List.mem_reverse.mp hx)) w.reverse (by simpa using hw) a ha n ht
  exact ⟨i,hi,List.reverse_prefix.mp h⟩

end OMA.WordOverlap

namespace OMA.WordOverlap
open OMA.S_mo_250290

private theorem iterate_flat (rules : List (List ℕ)) (n : ℕ) (v : List ℕ) :
    (substitute rules)^[n] v = v.flatMap (fun a => (substitute rules)^[n] [a]) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih v]
    simp only [substitute,List.flatMap_assoc]

private theorem iterate_expand (r : List (List ℕ)) (n a : ℕ) :
    (substitute r)^[n+1] [a] = (r[a]?.getD []).flatMap (fun b => (substitute r)^[n] [b]) := by
  rw [Function.iterate_succ_apply]
  simpa [substitute] using iterate_flat r n (r[a]?.getD [])

theorem entry_closed (rules : List (List ℕ))
    (closed : ∀ v ∈ rules, ∀ i ∈ v, i < rules.length) :
    ∀ a < rules.length, ∀ x ∈ rules[a]?.getD [], x < rules.length := by
  intro a ha
  simp only [List.getElem?_eq_getElem ha, Option.getD_some]
  exact closed _ (List.getElem_mem ha)

theorem local_iff_test (rules : List (List ℕ)) (L : ℕ) (N2 : 2 ≤ rules.length)
    (closed : ∀ v ∈ rules, ∀ i ∈ v, i < rules.length) :
    (∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧ w.length ≤ L ∧
    w.IsPrefix ((substitute rules)^[m] [0]) ∧ w.IsSuffix ((substitute rules)^[k] [1])) ↔ (∃ m < ((rules.length+1)^L)^rules.length, ∃ k < ((rules.length+1)^L)^rules.length,
   ∃ j < L, let v := (substitute rules)^[m] [0]; let u := (substitute rules)^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse) := by
  constructor
  · rintro ⟨m,k,w,wn,wl,p,s⟩
    obtain ⟨m',hm,hp⟩ := bounded_prefix _ (fun n a => (substitute rules)^[n] [a]) (fun _ => rfl) (iterate_expand rules) (entry_closed rules closed) w wl 0 (by omega) m p
    obtain ⟨k',hk,hs⟩ := bounded_suffix _ (fun n a => (substitute rules)^[n] [a]) (fun _ => rfl) (iterate_expand rules) (entry_closed rules closed) w wl 1 (by omega) k s
    have wp := List.length_pos_iff.mpr wn
    refine ⟨m',hm,k',hk,w.length-1,by omega,?_⟩
    have e : w.length-1+1 = w.length := by have := List.length_pos_iff.mpr wn; omega
    dsimp
    rw [e]
    refine ⟨hp.length_le,hs.length_le,?_⟩
    have a := List.prefix_iff_eq_take.mp hp
    have b := List.prefix_iff_eq_take.mp (List.reverse_prefix.mpr hs)
    rw [List.length_reverse] at b
    rw [← a,← b, List.reverse_reverse]
  · rintro ⟨m,_,k,_,j,hj,hv,hu,he⟩
    let v := (substitute rules)^[m] [0]
    let u := (substitute rules)^[k] [1]
    change j+1 ≤ v.length at hv
    change j+1 ≤ u.length at hu
    change v.take (j+1) = (u.reverse.take (j+1)).reverse at he
    have le : (v.take (j+1)).length = j+1 := by simp [List.length_take, Nat.min_eq_left hv]
    refine ⟨m,k,v.take (j+1),?_,by omega,List.take_prefix _ _,?_⟩
    · intro hn
      simp [hn] at le
    · apply List.reverse_prefix.mp
      rw [he, List.reverse_reverse]
      exact List.take_prefix _ _

end OMA.WordOverlap

namespace OMA.WordOverlap
open OMA.S_mo_250290

theorem prim_substitute : Primrec₂ substitute := by
  apply Primrec.list_flatMap Primrec.snd
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const [])
  
theorem prim_power : Primrec₂ (fun x n : ℕ => x^n) := by
  have h : Primrec (fun v : ℕ × ℕ => (fun z => z*v.1)^[v.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  apply h.of_eq
  rintro ⟨x,n⟩
  induction n with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply', ih, pow_succ]

theorem prim_ex_lt {α : Type} [Primcodable α] {b : α → ℕ} {R : ℕ → α → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) : PrimrecPred (fun z => ∃ x < b z, R x z) :=
  (hR.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

theorem prim_valid₂ {α : Type} [Primcodable α] (r : α → List (List ℕ)) (hr : Primrec r) :
    PrimrecPred (fun x => 2 ≤ (r x).length ∧ ∀ rhs ∈ r x, ∀ i ∈ rhs, i < (r x).length) := by
  apply (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp hr)).and
  have h1 : PrimrecRel (fun i : ℕ => fun v : List (List ℕ) => i < v.length) :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.list_length.comp Primrec.snd)
  exact (h1.forall_mem_list.forall_mem_list.comp hr hr)

theorem prim_test {α : Type} [Primcodable α] (r : α → List (List ℕ)) (L : α → ℕ)
    (hr : Primrec r) (hL : Primrec L) : PrimrecPred (fun x => (∃ m < (((r x).length+1)^(L x))^(r x).length, ∃ k < (((r x).length+1)^(L x))^(r x).length,
   ∃ j < (L x), let v := (substitute (r x))^[m] [0]; let u := (substitute (r x))^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse)) := by
  have cut : Primrec (fun x => ((((r x).length+1)^(L x))^(r x).length)) :=
    prim_power.comp (prim_power.comp (Primrec.succ.comp (Primrec.list_length.comp hr)) hL)
      (Primrec.list_length.comp hr)
  have test3 {β : Type} [Primcodable β] (R : β → List (List ℕ)) (M K J : β → ℕ)
      (hR : Primrec R) (hM : Primrec M) (hK : Primrec K) (hJ : Primrec J) :
      PrimrecPred (fun z => let v := (substitute (R z))^[M z] [0]; let u := (substitute (R z))^[K z] [1]
        J z+1 ≤ v.length ∧ J z+1 ≤ u.length ∧ v.take (J z+1) = (u.reverse.take (J z+1)).reverse) := by
    have it : Primrec₂ (fun z w => substitute (R z) w) :=
      prim_substitute.comp (hR.comp Primrec.fst) Primrec.snd
    have v := Primrec.nat_iterate hM (Primrec.const [0]) it
    have u := Primrec.nat_iterate hK (Primrec.const [1]) it
    have j := Primrec.succ.comp hJ
    exact (Primrec.nat_le.comp j (Primrec.list_length.comp v)).and
      ((Primrec.nat_le.comp j (Primrec.list_length.comp u)).and
       (Primrec.eq.comp (Primrec.list_take.comp j v)
         (Primrec.list_reverse.comp (Primrec.list_take.comp j (Primrec.list_reverse.comp u)))))
  apply prim_ex_lt cut
  apply prim_ex_lt (cut.comp Primrec.snd)
  apply prim_ex_lt ((hL.comp Primrec.snd).comp Primrec.snd)
  exact test3 (β := ℕ × ℕ × ℕ × α) (fun z => r z.2.2.2) (fun z => z.2.2.1) (fun z => z.2.1) (fun z => z.1) (((hr.comp Primrec.snd).comp Primrec.snd).comp Primrec.snd)
    ((Primrec.fst.comp Primrec.snd).comp Primrec.snd) (Primrec.fst.comp Primrec.snd) Primrec.fst

end OMA.WordOverlap

namespace OMA.WordOverlap
open OMA.S_mo_250290

theorem pullback {α β : Type} [Primcodable α] [Primcodable β] (P : β → Prop)
    (f : α → β) (hp : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun x => P (f x)) := by
  classical
  apply Computable.computablePred
  exact hp.decide.comp hf

private theorem and_comp {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun x => p x ∧ q x) := by
  classical
  apply Computable.computablePred
  apply (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
  intro x
  simp

private theorem or_comp {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun x => p x ∨ q x) := by
  classical
  apply Computable.computablePred
  apply (Primrec.or.to_comp.comp hp.decide hq.decide).of_eq
  intro x
  simp

theorem bounded_computable (F : List (List ℕ) → ℕ) (hf : Computable F) :
    ComputablePred (fun r : List (List ℕ) =>
      (2 ≤ r.length ∧ ∀ v ∈ r, ∀ i ∈ v, i < r.length) ∧ (∃ m < ((r.length+1)^(F r))^r.length, ∃ k < ((r.length+1)^(F r))^r.length,
   ∃ j < (F r), let v := (substitute r)^[m] [0]; let u := (substitute r)^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse)) := by
  apply and_comp (prim_valid₂ id Primrec.id).computablePred
  exact pullback _ (fun r => (r,F r))
    (prim_test (α := List (List ℕ) × ℕ) Prod.fst Prod.snd Primrec.fst Primrec.snd).computablePred
    (Computable.id.pair hf)

/-- Uniform decidability is precisely a computable upper bound on the least overlap length. -/
theorem computable_iff_bound :
    ComputablePred HasOverlap ↔ ∃ F : List (List ℕ) → ℕ, Computable F ∧
      ∀ r, HasOverlap r → (∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧ w.length ≤ (F r) ∧
    w.IsPrefix ((substitute r)^[m] [0]) ∧ w.IsSuffix ((substitute r)^[k] [1])) := by
  classical
  constructor
  · intro hc
    let P (r : List (List ℕ)) (n : ℕ) := ¬HasOverlap r ∨ (∃ m < ((r.length+1)^n)^r.length, ∃ k < ((r.length+1)^n)^r.length,
   ∃ j < n, let v := (substitute r)^[m] [0]; let u := (substitute r)^[k] [1];
     j+1 ≤ v.length ∧ j+1 ≤ u.length ∧ v.take (j+1) = (u.reverse.take (j+1)).reverse)
    have cp : ComputablePred (fun z : List (List ℕ) × ℕ => P z.1 z.2) :=
      or_comp (pullback (fun r => ¬HasOverlap r) Prod.fst hc.not Computable.fst)
        (prim_test _ _ Primrec.fst Primrec.snd).computablePred
    have all (r : List (List ℕ)) : ∃ n, P r n := by
      by_cases h : HasOverlap r
      · obtain ⟨N2,closed,m,k,w,ne,p,s⟩ := h
        exact ⟨w.length,Or.inr ((local_iff_test r w.length N2 closed).mp
          ⟨m,k,w,ne,le_rfl,p,s⟩)⟩
      · exact ⟨0,Or.inl h⟩
    refine ⟨fun r => Nat.find (all r), Computable.find cp all, ?_⟩
    intro r h
    exact (local_iff_test r _ h.1 h.2.1).mpr ((Nat.find_spec (all r)).resolve_left (not_not_intro h))
  · rintro ⟨F,hf,h⟩
    apply (bounded_computable F hf).of_eq
    intro r
    constructor
    · rintro ⟨⟨N2,closed⟩,t⟩
      obtain ⟨m,k,w,ne,_,p,s⟩ := (local_iff_test r _ N2 closed).mpr t
      exact ⟨N2,closed,m,k,w,ne,p,s⟩
    · intro ho
      exact ⟨⟨ho.1,ho.2.1⟩,(local_iff_test r _ ho.1 ho.2.1).mp (h r ho)⟩

end OMA.WordOverlap

namespace OMA.WordOverlap
open OMA.S_mo_250290

/-- Every positive instance has a shortest overlap. Such a word has no nonempty proper border. -/
theorem minimal_overlap (r : List (List ℕ)) (ho : HasOverlap r) :
    ∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧ w.IsPrefix ((substitute r)^[m] [0]) ∧
      w.IsSuffix ((substitute r)^[k] [1]) ∧
      (∀ (i j : ℕ) (v : List ℕ), v ≠ [] → v.IsPrefix ((substitute r)^[i] [0]) →
        v.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ v.length) ∧
      (∀ v : List ℕ, v ≠ [] → v.IsPrefix w → v.IsSuffix w → v = w) := by
  classical
  obtain ⟨_,_,m,k,w,ne,p,s⟩ := ho
  have ex : ∃ n, (∃ (m k : ℕ) (w : List ℕ), w ≠ [] ∧ w.length ≤ n ∧
    w.IsPrefix ((substitute r)^[m] [0]) ∧ w.IsSuffix ((substitute r)^[k] [1])) := ⟨w.length,m,k,w,ne,le_rfl,p,s⟩
  obtain ⟨i,j,u,un,ul,up,us⟩ := Nat.find_spec ex
  have minimal (a b : ℕ) (v : List ℕ) (vn : v ≠ [])
      (vp : v.IsPrefix ((substitute r)^[a] [0])) (vs : v.IsSuffix ((substitute r)^[b] [1])) :
      u.length ≤ v.length := le_trans ul (Nat.find_min' ex ⟨a,b,v,vn,le_rfl,vp,vs⟩)
  refine ⟨i,j,u,un,up,us,minimal,?_⟩
  intro v vn vp vs
  exact vp.eq_of_length (le_antisymm vp.length_le (minimal i j v vn (vp.trans up) (vs.trans us)))

end OMA.WordOverlap

namespace OMA.R_mo_250290_R1
open OMA.S_mo_250290 OMA.WordOverlap

/-- Bound the length of a shortest overlap when it fills at least one iterate. -/
def H1 : Prop :=
  ∃ F : List (List ℕ) → ℕ, Computable F ∧ ∀ (r : List (List ℕ)) (m k : ℕ) (w : List ℕ),
    2 ≤ r.length → (∀ v ∈ r, ∀ i ∈ v, i < r.length) →
    w ≠ [] → w.IsPrefix ((substitute r)^[m] [0]) → w.IsSuffix ((substitute r)^[k] [1]) →
    (∀ (i j : ℕ) (v : List ℕ), v ≠ [] → v.IsPrefix ((substitute r)^[i] [0]) →
      v.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ v.length) →
    (w = (substitute r)^[m] [0] ∨ w = (substitute r)^[k] [1]) → w.length ≤ F r

/-- Bound the length of a shortest overlap when it is proper on both sides. -/
def H2 : Prop :=
  ∃ F : List (List ℕ) → ℕ, Computable F ∧ ∀ (r : List (List ℕ)) (m k : ℕ) (w : List ℕ),
    2 ≤ r.length → (∀ v ∈ r, ∀ i ∈ v, i < r.length) →
    w ≠ [] → w.IsPrefix ((substitute r)^[m] [0]) → w.IsSuffix ((substitute r)^[k] [1]) →
    (∀ (i j : ℕ) (v : List ℕ), v ≠ [] → v.IsPrefix ((substitute r)^[i] [0]) →
      v.IsSuffix ((substitute r)^[j] [1]) → w.length ≤ v.length) →
    w ≠ (substitute r)^[m] [0] → w ≠ (substitute r)^[k] [1] → w.length ≤ F r

theorem main : H1 → H2 → type_of% @OMA.S_mo_250290.main := by
  rintro ⟨F,hF,Fb⟩ ⟨G,hG,Gb⟩
  apply computable_iff_bound.mpr
  refine ⟨fun r => F r + G r, Primrec.nat_add.to_comp.comp hF hG, ?_⟩
  intro r h
  obtain ⟨m,k,w,ne,p,s,least,_⟩ := minimal_overlap r h
  refine ⟨m,k,w,ne,?_,p,s⟩
  change w.length ≤ F r + G r
  by_cases he : w = (substitute r)^[m] [0] ∨ w = (substitute r)^[k] [1]
  · have small := Fb r m k w h.1 h.2.1 ne p s least he
    omega
  · have small := Gb r m k w h.1 h.2.1 ne p s least (fun e => he (Or.inl e)) (fun e => he (Or.inr e))
    omega

end OMA.R_mo_250290_R1
