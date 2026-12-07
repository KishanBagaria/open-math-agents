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
