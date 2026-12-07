import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace OMA.SmallWaringBases
open Finset

theorem square_fiber {K : Type*} [Field K] [DecidableEq K] (S : Finset K) (h : K) :
    (S.filter fun x => x^2+h=0).card ≤ 2 := by
  classical
  let T := S.filter fun x => x^2+h=0
  change T.card ≤ 2
  by_cases nonempty : T.Nonempty
  · obtain ⟨z,hz⟩ := nonempty
    have ht : T ⊆ {z,-z} := by
      intro x hx
      have eqz := (mem_filter.mp hz).2
      have eqx := (mem_filter.mp hx).2
      have fact : (x-z)*(x+z)=0 := by
        calc (x-z)*(x+z)=x^2-z^2 := by ring
             _=(x^2+h)-(z^2+h) := by ring
             _=0 := by rw [eqx,eqz,sub_self]
      rcases mul_eq_zero.mp fact with same|opp
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp same))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_neg_of_add_eq_zero_left opp)))
    exact (card_le_card ht).trans (card_le_two)
  · rw [not_nonempty_iff_eq_empty.mp nonempty,card_empty]; exact Nat.zero_le _

def localMass (p : ℕ) [Fact p.Prime] : ℕ :=
  let S := (univ : Finset (ZMod p)).erase 0
  ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, (S.filter fun a => a^2+(b^3+c^4+d^5)=0).card

set_option maxHeartbeats 1500000 in
theorem localMass_le (p : ℕ) [hp : Fact p.Prime] : localMass p ≤ 2*(p-1)^3 := by
  classical
  let S := (univ : Finset (ZMod p)).erase 0
  have hc : S.card=p-1 := by simp [S, card_univ, ZMod.card]
  calc
    localMass p ≤ ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, (2 : ℕ) := by
      change (∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, (S.filter fun a => a^2+(b^3+c^4+d^5)=0).card) ≤ _
      apply sum_le_sum; intro b _
      apply sum_le_sum; intro c _
      apply sum_le_sum; intro d _
      exact square_fiber S _
    _ = _ := by simp [hc]; ring

end OMA.SmallWaringBases
