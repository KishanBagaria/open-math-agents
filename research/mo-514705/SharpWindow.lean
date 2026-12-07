import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! An intersection-closed extremizer for weighted finite traces with prescribed singletons
and a prescribed implication from a coordinate to a core of coordinates. -/
namespace SharpWindow
open Finset
variable {α : Type*} [DecidableEq α]

def low (S : Finset α) : Finset (Finset α) := insert ∅ (S.image fun i => {i})
def extreme (U S K : Finset α) : Finset (Finset α) := low S ∪ Icc K U
def misses (D : Finset (Finset α)) (W : Finset α) (a : α) := D.filter (fun X => X⊆W ∧ a∉X)
def hits (D : Finset (Finset α)) (W : Finset α) (a : α) := D.filter (fun X => X⊆W ∧ a∈X)
def score (D : Finset (Finset α)) (W : Finset α) (a : α) : ℤ :=
  ((misses D W a).card : ℤ) - ((hits D W a).card : ℤ)

lemma mem_low {X S : Finset α} : X ∈ low S ↔ X=∅ ∨ ∃i∈S, X={i} := by
  simp [low,eq_comm]
lemma low_down {X Y S : Finset α} (h : X ∈ low S) (yx : Y⊆X) : Y∈low S := by
  rcases mem_low.mp h with rfl|⟨i,hi,rfl⟩
  · exact mem_low.mpr (Or.inl (subset_empty.mp yx))
  · rcases subset_singleton_iff.mp yx with rfl|rfl
    · exact mem_low.mpr (Or.inl rfl)
    · exact mem_low.mpr (Or.inr ⟨i,hi,rfl⟩)
lemma low_misses {X S : Finset α} {a : α} (ha : a∉S) (hx : X∈low S) : a∉X := by
  rcases mem_low.mp hx with rfl|⟨i,hi,rfl⟩
  · simp
  · intro h; exact ha (mem_singleton.mp h ▸ hi)

theorem extreme_closed {U S K X Y : Finset α} (hx : X∈extreme U S K)
    (hy : Y∈extreme U S K) : X∩Y∈extreme U S K := by
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (low_down hx inter_subset_left)
  rcases mem_union.mp hy with hy|hy
  · exact mem_union_left _ (low_down hy inter_subset_right)
  exact mem_union_right _ (mem_Icc.mpr ⟨subset_inter (mem_Icc.mp hx).1 (mem_Icc.mp hy).1,
    inter_subset_left.trans (mem_Icc.mp hx).2⟩)

theorem extreme_admissible {U S K : Finset α} {a : α} (ha : a∉S) (su : S⊆U) :
    (∅∈extreme U S K) ∧ (∀i∈S,{i}∈extreme U S K) ∧
    (∀X∈extreme U S K,X⊆U) ∧ (∀X∈extreme U S K,a∈X→K⊆X) := by
  refine ⟨mem_union_left _ (mem_low.mpr (Or.inl rfl)),
    fun i hi => mem_union_left _ (mem_low.mpr (Or.inr ⟨i,hi,rfl⟩)),?_,?_⟩
  · intro X hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_low.mp hx with rfl|⟨i,hi,rfl⟩
      · exact empty_subset _
      · exact singleton_subset_iff.mpr (su hi)
    · exact (mem_Icc.mp hx).2
  · intro X hx ax
    rcases mem_union.mp hx with hx|hx
    · exact (low_misses ha hx ax).elim
    · exact (mem_Icc.mp hx).1

/-- Restricting large complementary rows preserves all scores on small windows. -/
theorem truncate_score (D : Finset (Finset α)) (a : α) (W : Finset α) (r : ℕ) (wr : W.card≤r) :
    score (D.filter (fun X => X.card≤r)) W a = score D W a := by
  have eqf (P : Finset α → Prop) [DecidablePred P] :
      (D.filter (fun X => X.card≤r)).filter (fun X => X⊆W ∧ P X)
      = D.filter (fun X => X⊆W ∧ P X) := by
    ext X
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(card_le_card h.2.1).trans wr⟩,h.2⟩⟩
  unfold score hits misses
  rw [eqf (fun X => a∉X),eqf (fun X => a∈X)]

theorem extreme_formula {U S K W : Finset α} {a : α} (ak : a∈K) (ha : a∉S) (wu : W⊆U) :
    score (extreme U S K) W a =
      1 + ((S∩W).card:ℤ) - (if K⊆W then (2:ℤ)^(W.card-K.card) else 0) := by
  classical
  have lo : misses (extreme U S K) W a=low (S∩W) := by
    ext X
    constructor
    · intro h
      obtain ⟨hx,xw,ax⟩ := mem_filter.mp h
      rcases mem_union.mp hx with hx|hx
      · rcases mem_low.mp hx with rfl|⟨i,hi,rfl⟩
        · exact mem_low.mpr (Or.inl rfl)
        · exact mem_low.mpr (Or.inr ⟨i,mem_inter.mpr ⟨hi,singleton_subset_iff.mp xw⟩,rfl⟩)
      · exact (ax ((mem_Icc.mp hx).1 ak)).elim
    · intro h
      rcases mem_low.mp h with rfl|⟨i,hi,rfl⟩
      · exact mem_filter.mpr ⟨mem_union_left _ (mem_low.mpr (Or.inl rfl)),empty_subset _,notMem_empty _⟩
      · have l := mem_low.mpr (Or.inr ⟨i,(mem_inter.mp hi).1,rfl⟩)
        exact mem_filter.mpr ⟨mem_union_left _ l,singleton_subset_iff.mpr (mem_inter.mp hi).2,low_misses ha l⟩
  have hi : hits (extreme U S K) W a=Icc K W := by
    ext X
    constructor
    · intro h
      obtain ⟨hx,xw,ax⟩ := mem_filter.mp h
      rcases mem_union.mp hx with hx|hx
      · exact (low_misses ha hx ax).elim
      · exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1,xw⟩
    · intro h
      obtain ⟨kx,xw⟩ := mem_Icc.mp h
      exact mem_filter.mpr ⟨mem_union_right _ (mem_Icc.mpr ⟨kx,xw.trans wu⟩),xw,kx ak⟩
  have lc (T : Finset α) : (low T).card=T.card+1 := by
    have inj : Function.Injective (fun i:α => ({i}:Finset α)) := by intro i j h;simpa using h
    simp [low,card_image_of_injective _ inj]
  rw [score,lo,hi,lc]
  by_cases kw : K⊆W
  · rw [if_pos kw,card_Icc_finset kw]; push_cast; ring
  · rw [if_neg kw,Finset.Icc_eq_empty kw];simp;omega

theorem lower {U S K W : Finset α} {D : Finset (Finset α)} {a : α}
    (ak : a∈K) (wu : W⊆U) (bot : ∅∈D) (sing : ∀i∈S,{i}∈D)
    (force : ∀X∈D,a∈X→K⊆X) : score (extreme U S K) W a ≤ score D W a := by
  have l : misses (extreme U S K) W a ⊆ misses D W a := by
    intro X h
    obtain ⟨hx,xw,ax⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨?_,xw,ax⟩
    rcases mem_union.mp hx with hx|hx
    · rcases mem_low.mp hx with rfl|⟨i,hi,rfl⟩
      · exact bot
      · exact sing i hi
    · exact (ax ((mem_Icc.mp hx).1 ak)).elim
  have h : hits D W a ⊆ hits (extreme U S K) W a := by
    intro X hX
    obtain ⟨dx,xw,ax⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_union_right _ (mem_Icc.mpr ⟨force X dx ax,xw.trans wu⟩),xw,ax⟩
  have := card_le_card l
  have := card_le_card h
  unfold score
  omega

theorem weighted_lower {U S K : Finset α} {D : Finset (Finset α)} {a : α}
    (windows : Finset (Finset α)) (w : Finset α→ℝ) (hw : ∀W∈windows,0≤w W)
    (sub : ∀W∈windows,W⊆U) (ak : a∈K) (bot : ∅∈D) (sing : ∀i∈S,{i}∈D)
    (force : ∀X∈D,a∈X→K⊆X) :
    (∑W∈windows,w W*(score (extreme U S K) W a:ℝ)) ≤ ∑W∈windows,w W*(score D W a:ℝ) := by
  apply sum_le_sum
  intro W hW
  apply mul_le_mul_of_nonneg_left _ (hw W hW)
  exact_mod_cast lower ak (sub W hW) bot sing force
#print axioms extreme_closed
#print axioms extreme_admissible
#print axioms truncate_score
#print axioms extreme_formula
#print axioms weighted_lower
end SharpWindow
