import OMAStatements.S_oeis_a023189
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

namespace OMA.PrimePatternProjection
open OMA.S_oeis_a023189

/-- An exact pattern remains recurrent after restriction to a subwindow with
both endpoints prime. -/
theorem restrict_recurring {W w d : ℕ} {P p : Finset ℕ}
    (h : recurring W P) (hw : d+w ≤ W)
    (hp : p ⊆ Finset.range w) (h0 : 0 ∈ p) (he : w-1 ∈ p)
    (match_ : ∀ i < w, d+i ∈ P ↔ i ∈ p) : recurring w p := by
  refine ⟨hp,h0,he,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨a,⟨a2,ha⟩,hB⟩ := Set.infinite_iff_exists_gt.mp h.2.2.2 B
  refine ⟨a+d,⟨by omega,?_⟩,by omega⟩
  intro i hi
  rw [Nat.add_assoc, ha (d+i) (by omega), match_ i hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem project_top (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 7) (p : Finset ℕ)
    (h : p ∈ table n) :
    p ⊆ Finset.range (2*n-1) ∧ 0 ∈ p ∧ (2*n-1)-1 ∈ p ∧
    ∃ q ∈ table 7, ∃ d, d+(2*n-1) ≤ 13 ∧ ∀ i < 2*n-1, d+i ∈ q ↔ i ∈ p := by
  have cert : ∀ m : Fin 8, 1 ≤ m.val → ∀ s ∈ table m.val,
      s ⊆ Finset.range (2*m.val-1) ∧ 0 ∈ s ∧ (2*m.val-1)-1 ∈ s ∧
      ∃ q ∈ table 7, ∃ d : Fin 13, d.val+(2*m.val-1) ≤ 13 ∧
        ∀ i : Fin 13, i.val < 2*m.val-1 → (d.val+i.val ∈ q ↔ i.val ∈ s) := by
    decide
  obtain ⟨hs,h0,he,q,hq,d,hd,hi⟩ := cert ⟨n,by omega⟩ hn p h
  refine ⟨hs,h0,he,q,hq,d.val,hd,?_⟩
  intro i hli
  exact hi ⟨i,by omega⟩ hli

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- Adapted from the all-width necessity sieve in the A023189 desk note 1009608 by nixhound. -/
theorem only_table (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 7) (s : Finset ℕ)
    (h : recurring (2*n-1) s) : s ∈ table n := by
  obtain ⟨hs,hzero,hend,hinf⟩ := h
  obtain ⟨a,ha,ha'⟩ := Set.infinite_iff_exists_gt.mp hinf 30
  let wheel := fun (w : ℕ) => (Finset.range 30).biUnion fun r =>
    (((Finset.range w).filter fun i => (r+i).Coprime 30).powerset).filter
      fun t => 0 ∈ t ∧ w-1 ∈ t
  have ht : wheel (2*n-1) = table n := by interval_cases n <;> decide
  rw [← ht]
  apply Finset.mem_biUnion.mpr
  refine ⟨a%30, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hzero,hend⟩⟩
  intro i hi
  have hr := hs hi
  have hp := (ha.2 i (Finset.mem_range.mp hr)).mpr hi
  apply Finset.mem_filter.mpr ⟨hr,?_⟩
  have hcop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 30) (by omega : 30 < a+i))
  have he : a%30+i ≡ a+i [MOD 30] := (Nat.mod_modEq _ _).add_right _
  exact he.gcd_eq.trans hcop


theorem all_widths_iff_widest : (∀ n : ℕ, 1 ≤ n → n ≤ 7 →
    ∀ p : Finset ℕ, recurring (2*n-1) p ↔ p ∈ table n) ↔
    ∀ q ∈ table 7, recurring 13 q := by
  constructor
  · intro all_ q hq
    exact (all_ 7 (by decide) (by decide) q).mpr hq
  · intro top n hl hu p
    refine ⟨only_table n hl hu p,?_⟩
    intro hp
    obtain ⟨hs,h0,he,q,hq,d,hd,hi⟩ := project_top n hl hu p hp
    exact restrict_recurring (top q hq) hd hs h0 he hi

end OMA.PrimePatternProjection

namespace OMA.PrimePatternProjection
open OMA.S_oeis_a023189

abbrev Projects (n : ℕ) (p q : Finset ℕ) : Prop :=
  ∃ d : Fin 13, d.val+(2*n-1) ≤ 13 ∧
  ∀ i : Fin 13, i.val < 2*n-1 → (d.val+i.val ∈ q ↔ i.val ∈ p)

abbrev CoversEarlier (S : Finset (Finset ℕ)) : Prop :=
  ∀ n : Fin 7, 1 ≤ n.val → ∀ p ∈ table n.val, ∃ q ∈ S, Projects n.val p q

def optimalFamilies : Finset (Finset (Finset ℕ)) :=
  {{{0,2,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,2,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,2,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,2,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,10,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,10,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,10,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,10,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}}}

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4000000 in
theorem five_necessary_and_sufficient (S : Finset (Finset ℕ)) (sub : S ⊆ table 7)
    (small : S.card ≤ 5) : CoversEarlier S ↔ S ∈ optimalFamilies := by
  constructor
  · intro cover
    let G0 : Finset (Finset ℕ) := {{0,2,12},{0,10,12}}
    have take0 : ∀ q ∈ table 7, Projects 6 {0,10} q → q ∈ G0 := by decide
    obtain ⟨q0,hs0,hp0⟩ := cover (⟨6,by decide⟩ : Fin 7) (by decide) {0,10} (by decide)
    have hg0 := take0 q0 (sub hs0) hp0
    let G1 : Finset (Finset ℕ) := {{0,4,12},{0,8,12}}
    have take1 : ∀ q ∈ table 7, Projects 5 {0,8} q → q ∈ G1 := by decide
    obtain ⟨q1,hs1,hp1⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,8} (by decide)
    have hg1 := take1 q1 (sub hs1) hp1
    let G2 : Finset (Finset ℕ) := {{0,2,8,12},{0,4,6,12}}
    have take2 : ∀ q ∈ table 7, Projects 5 {0,2,8} q → q ∈ G2 := by decide
    obtain ⟨q2,hs2,hp2⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,2,8} (by decide)
    have hg2 := take2 q2 (sub hs2) hp2
    let G3 : Finset (Finset ℕ) := {{0,4,10,12},{0,6,8,12}}
    have take3 : ∀ q ∈ table 7, Projects 5 {0,6,8} q → q ∈ G3 := by decide
    obtain ⟨q3,hs3,hp3⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,6,8} (by decide)
    have hg3 := take3 q3 (sub hs3) hp3
    let G4 : Finset (Finset ℕ) := {{0,2,6,8,12},{0,4,6,10,12}}
    have take4 : ∀ q ∈ table 7, Projects 5 {0,2,6,8} q → q ∈ G4 := by decide
    obtain ⟨q4,hs4,hp4⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,2,6,8} (by decide)
    have hg4 := take4 q4 (sub hs4) hp4
    have cert : ∀ x0 ∈ G0, ∀ x1 ∈ G1, ∀ x2 ∈ G2, ∀ x3 ∈ G3, ∀ x4 ∈ G4, 
      ({x0,x1,x2,x3,x4} : Finset (Finset ℕ)).card = 5 ∧
      (CoversEarlier {x0,x1,x2,x3,x4} ↔ {x0,x1,x2,x3,x4} ∈ optimalFamilies) := by
      simp only [G0,G1,G2,G3,G4, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      repeat' apply And.intro
      all_goals decide
    have hc := cert q0 hg0 q1 hg1 q2 hg2 q3 hg3 q4 hg4
    have incl : ({q0,q1,q2,q3,q4} : Finset (Finset ℕ)) ⊆ S := by
      simp [Finset.insert_subset_iff, hs0, hs1, hs2, hs3, hs4]
    have he := Finset.eq_of_subset_of_card_le incl (by omega : S.card ≤ ({q0,q1,q2,q3,q4} : Finset (Finset ℕ)).card)
    rw [← he] at cover ⊢
    exact hc.2.mp cover
  · intro h
    have checked : ∀ T ∈ optimalFamilies, CoversEarlier T := by decide
    exact checked S h

set_option maxRecDepth 4096 in
theorem eight_optimal_families : optimalFamilies.card = 8 ∧ ∀ T ∈ optimalFamilies, T.card = 5 := by
  decide

theorem minimum_cover_size (S : Finset (Finset ℕ)) (sub : S ⊆ table 7) (cover : CoversEarlier S) :
    5 ≤ S.card := by
  by_contra! tooFew
  have hit := (five_necessary_and_sufficient S sub (by omega)).mp cover
  have he := eight_optimal_families.2 S hit
  omega

end OMA.PrimePatternProjection
