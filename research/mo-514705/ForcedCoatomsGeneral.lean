import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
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





namespace OMA.SevenSinks
open Finset OMA.PhanSupport
variable {α : Type*} [DecidableEq α]

/-- Cost of one forcing coordinate when the complement of a rank window has arbitrary size. -/
theorem general_local (D : Finset (Finset α)) (W S : Finset α) (a b : α)
    (h : ℕ) (size : W.card=h+2) (sinks : 2^h≤S.card+1) (aW : a∈W) (aS : a∉S) (bS : b∈S)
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
    rw [card_powerset,card_sdiff_of_subset kW,size,tw,show h+2-2=h by omega] at bound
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

/-- At codimension h+2, at least 2^h−1 forced present coatoms suffice whenever
there is at least one. All coefficients may be arbitrary nonnegative coordinate products. -/
theorem enough_coatoms (U : Finset α) (F : Finset (Finset α)) (hsub : ∀A∈F,A⊆U)
    (top : U∈F) (m h : ℕ) (size : U.card=m+(h+2)) (S : Finset α) (sU : S⊆U)
    (nonempty : S.Nonempty) (enough : 2^h≤S.card+1) (coat : ∀b∈S,U.erase b∈F)
    (links : ∀b∈S,∃a∈U,a≠b ∧ ∀X∈F,a∉X → b∉X)
    (x : α→ℝ) (hx : ∀i,0≤x i) :
    ∃ k∈U, (∑ A∈F.filter (k∉·), ∑ B∈A.powersetCard m, ∏i∈B,x i) ≤
      ∑ A∈F.filter (k∈·), ∑ B∈(A.erase k).powersetCard m, ∏ i∈B,x i := by
  classical
  obtain ⟨b,bS,great⟩ := S.exists_max_image x nonempty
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
    have z : (U\B).card=h+2 := by rw [card_sdiff_of_subset sub,size,sz];omega
    have h := general_local D (U\B) S a b h z enough (mem_sdiff.mpr ⟨aU,aB⟩) aS bS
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
#print axioms OMA.SevenSinks.enough_coatoms
