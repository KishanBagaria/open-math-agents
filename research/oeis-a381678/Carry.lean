import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! A weighted digit automaton for simultaneous avoidance of digit one under multiplication by 11. -/
namespace OMA.ElevenSuffix.Carry

def weight (s : Fin 11) : ℕ :=
  [10000,8899,8899,9018,9018,9020,9020,9020,9035,9035,10000][s.val]!

def next (s : Fin 11) (a : Fin 10) : Fin 11 :=
  ⟨a.val+(a.val+s.val)/10,by have := s.isLt; have := a.isLt; omega⟩

def allowed (s : Fin 11) (a : Fin 10) : Bool :=
  decide (a.val≠1 ∧ (a.val+s.val)%10≠1)

theorem transfer : ∀ s : Fin 11,
    100*(∑ a : Fin 10, if allowed s a then weight (next s a) else 0) ≤
      821*weight s := by decide +kernel

theorem full_transfer : ∀ s : Fin 11,
    (∑ a : Fin 10, weight (next s a)) ≤ 12*weight s := by decide +kernel

theorem weight_bounds : ∀ s : Fin 11, 8899 ≤ weight s ∧ weight s ≤ 10000 := by decide +kernel

/-- The letters record whether the corresponding digit position allows a defect. -/
def paths : List Bool → Fin 11 → ℕ
  | [], _ => 1
  | flexible :: rest, s =>
      ∑ a : Fin 10, if flexible || allowed s a then paths rest (next s a) else 0

theorem path_bound (bits : List Bool) (s : Fin 11) :
    8899*100^(bits.count false)*paths bits s ≤
      821^(bits.count false)*12^(bits.count true)*weight s := by
  induction bits generalizing s with
  | nil => simpa [paths] using (weight_bounds s).1
  | cons bit rest ih =>
    cases bit with
    | false =>
      simp only [List.count_cons_self,List.count_cons_of_ne (by decide : false ≠ true),
        paths,Bool.false_or]
      let A := 8899*100^(rest.count false)
      let B := 821^(rest.count false)*12^(rest.count true)
      have h : A*(∑ a : Fin 10, if allowed s a then paths rest (next s a) else 0) ≤
          B*(∑ a : Fin 10, if allowed s a then weight (next s a) else 0) := by
        rw [Finset.mul_sum,Finset.mul_sum];apply Finset.sum_le_sum
        intro a _
        by_cases e : allowed s a <;> simp [e]
        exact ih _
      have f := (Nat.mul_le_mul_left 100 h).trans
        (show 100*(B*(∑ a : Fin 10, if allowed s a then weight (next s a) else 0)) ≤
          B*(821*weight s) by
            simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left B (transfer s))
      simpa [A,B,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using f
    | true =>
      simp only [List.count_cons_self,List.count_cons_of_ne (by decide : true ≠ false),
        paths,Bool.true_or,ite_true]
      let A := 8899*100^(rest.count false)
      let B := 821^(rest.count false)*12^(rest.count true)
      have h : A*(∑ a : Fin 10, paths rest (next s a)) ≤
          B*(∑ a : Fin 10, weight (next s a)) := by
        rw [Finset.mul_sum,Finset.mul_sum];exact Finset.sum_le_sum (fun a _ => ih _)
      simpa [A,B,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        h.trans (Nat.mul_le_mul_left B (full_transfer s))

/-- Ninth iterate of the defect-free transition matrix on the all-ones vector. -/
def spectralWeight (s : Fin 11) : ℕ :=
  [183272549,163095098,163095099,165282541,165282605,165316082,
    165320226,165320736,165591360,165591367,183272549][s.val]!

theorem spectral_bounds : ∀ s : Fin 11,
    0<spectralWeight s ∧
    82067530*spectralWeight s ≤
      10000000*(∑ a : Fin 10, if allowed s a then spectralWeight (next s a) else 0) ∧
    10000000*(∑ a : Fin 10, if allowed s a then spectralWeight (next s a) else 0) ≤
      82067533*spectralWeight s := by decide +kernel

end OMA.ElevenSuffix.Carry
