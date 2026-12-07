import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A cyclic Sidon design for every block size and an exact threshold for negative excess. -/
namespace OMA.CyclicPowers
open Finset

private theorem strict (a b : ℕ) (h : a<b) : 2^a<2^b := Nat.pow_lt_pow_right (by decide) h
private theorem mono (a b : ℕ) (h : a≤b) : 2^a≤2^b := Nat.pow_le_pow_right (by decide) h

private theorem sorted_sum {a b c d : ℕ} (ab : a≤b) (cd : c≤d)
    (eq : 2^a+2^b=2^c+2^d) : a=c ∧ b=d := by
  have step (u v w : ℕ) (hu : u≤v) (hv : v<w) : 2^u+2^v≤2^w := by
    have t := mono (v+1) w hv
    have _ := mono u v hu
    rw [pow_succ] at t
    omega
  have pos₁ := Nat.two_pow_pos a
  have pos₂ := Nat.two_pow_pos c
  have bd : b=d := by
    rcases lt_trichotomy b d with h|h|h
    · have := step _ _ _ ab h;omega
    · exact h
    · have := step _ _ _ cd h;omega
  subst d
  have ac : a=c := by
    rcases lt_trichotomy a c with h|h|h
    · have := strict _ _ h;omega
    · exact h
    · have := strict _ _ h;omega
  exact ⟨ac,rfl⟩

theorem two_marks {a b c d : ℕ} (eq : 2^a+2^b=2^c+2^d) :
    a=c ∧ b=d ∨ a=d ∧ b=c := by
  rcases le_total a b with ab|ba <;> rcases le_total c d with cd|dc
  · exact Or.inl (sorted_sum ab cd eq)
  · rw [Nat.add_comm (2^c)] at eq;exact Or.inr (sorted_sum ab dc eq)
  · rw [Nat.add_comm (2^a)] at eq;exact Or.inr (sorted_sum ba cd eq).symm
  · rw [Nat.add_comm (2^a),Nat.add_comm (2^c)] at eq;exact Or.inl (sorted_sum ba dc eq).symm

def block (v h : ℕ) (s : ZMod v) : Finset (ZMod v) :=
  (range h).image (fun i => s+((2^i : ℕ):ZMod v))

private theorem below {h v a b : ℕ} (hv : 2^h<v) (ha : a<h) (hb : b<h) :
    2^a+2^b<v := by
  obtain ⟨h|h⟩ := h
  · omega
  have := mono _ _ (Nat.le_of_lt_succ ha)
  have := mono _ _ (Nat.le_of_lt_succ hb)
  rw [pow_succ] at hv
  omega

/-- The h powers of two in the cyclic group of order v yield distinct blocks
with pairwise intersection at most one when v exceeds 2^h. -/
theorem intersection_bound {v h : ℕ} (hv : 2^h<v) (s t : ZMod v) (st : s≠t) :
    ((block v h s)∩(block v h t)).card≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxs,hxt⟩ := mem_inter.mp hx
  obtain ⟨hys,hyt⟩ := mem_inter.mp hy
  obtain ⟨a,ha,ax⟩ := mem_image.mp hxs
  obtain ⟨b,hb,bx⟩ := mem_image.mp hxt
  obtain ⟨c,hc,cy⟩ := mem_image.mp hys
  obtain ⟨d,hd,dy⟩ := mem_image.mp hyt
  have e : ((2^a+2^d : ℕ):ZMod v)=((2^b+2^c : ℕ):ZMod v) := by
    push_cast at *
    linear_combination ax - bx - cy + dy
  have q := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  have eq := q.eq_of_lt_of_lt (below hv (mem_range.mp ha) (mem_range.mp hd))
    (below hv (mem_range.mp hb) (mem_range.mp hc))
  rcases two_marks eq with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact (st (add_right_cancel (ax.trans bx.symm))).elim
  · exact ax.symm.trans cy

theorem block_card {v h : ℕ} (hv : 2^h<v) (s : ZMod v) : (block v h s).card=h := by
  have inj : Set.InjOn (fun i : ℕ => s+((2^i : ℕ):ZMod v)) ↑(range h) := by
    intro a ha b hb eq
    have ea := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_left_cancel eq)
    have eqn := ea.eq_of_lt_of_lt ((strict _ _ (mem_range.mp ha)).trans hv)
      ((strict _ _ (mem_range.mp hb)).trans hv)
    rcases lt_trichotomy a b with h|h|h
    · have := strict _ _ h;omega
    · exact h
    · have := strict _ _ h;omega
  rw [block,card_image_of_injOn inj,card_range]

theorem excess_negative (h : ℕ) (hh : 6≤h) : h*(h-1)<2^(h-1) := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    have pred : h-1+1=h := by omega
    have e : 2^h=2^(h-1)*2 := by conv_lhs => rw [←pred,pow_succ]
    simp only [Nat.add_sub_cancel]
    have strict_step : (h+1)*h ≤ 2*(h*(h-1)) := by
      have := Nat.mul_le_mul_right h (show h+1≤2*(h-1) by omega)
      simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using this
    omega

#print axioms intersection_bound
#print axioms block_card
#print axioms excess_negative
end OMA.CyclicPowers
