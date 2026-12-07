import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace CubeRecordGadget

abbrev Fiber := Fin 3 → ℕ

def mass (f : Fiber) : ℕ := f 0 + f 1 + f 2

def coeff (r s : Fin 3) : ℕ :=
  ((List.finRange 64).filter fun mask =>
    let chosen := ((List.range 6).filter fun i => (mask.val.testBit i))
    chosen.length % 3 = r.val ∧ (chosen.map (· / 2)).sum % 3 = s.val).length

theorem count_six (r s : Fin 3) :
    coeff r s = if r = 0 then (if s = 0 then 10 else 6) else 7 := by
  revert r s
  decide +kernel

/-- The three arguments are the preceding counts at quotient shifts 0, v and 2v.
The last two shifts contribute uniform rows, hence their internal rotations do not matter. -/
def block (a b c : Fiber) (s : Fin 3) : ℕ :=
  4 * a s + 6 * mass a + 7 * mass b + 7 * mass c

theorem mass_block (a b c : Fiber) :
    mass (block a b c) = 22 * mass a + 21 * mass b + 21 * mass c := by
  simp only [mass,block]
  ring

theorem gap_block (a b c : Fiber) (i j : Fin 3) :
    block a b c i - block a b c j = 4 * (a i - a j) := by
  unfold block
  omega

/-- The base function records the unrestricted remaining choices. Each pair of maps
records the other two quotient shifts for one disjoint six-element block. -/
def addBlocks {Q : Type*} (f : Q → Fiber) :
    List ((Q → Q) × (Q → Q)) → Q → Fiber
  | [], q => f q
  | h :: tail, q => block (addBlocks f tail q)
      (addBlocks f tail (h.1 q)) (addBlocks f tail (h.2 q))

theorem exact_gap {Q : Type*} (f : Q → Fiber)
    (shifts : List ((Q → Q) × (Q → Q))) (q : Q) (i j : Fin 3) :
    addBlocks f shifts q i - addBlocks f shifts q j =
      4^shifts.length * (f q i - f q j) := by
  induction shifts with
  | nil => simp [addBlocks]
  | cons h tail ih =>
    simp only [addBlocks,List.length_cons,gap_block,ih,pow_succ]
    ring

theorem relative_gap {Q : Type*} (f : Q → Fiber)
    (shifts : List ((Q → Q) × (Q → Q))) (q : Q) (i j : Fin 3) :
    11^shifts.length * (addBlocks f shifts q i - addBlocks f shifts q j) ≤
      2^shifts.length * mass (addBlocks f shifts q) := by
  induction shifts with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,addBlocks,mass]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> omega
  | cons h tail ih =>
    simp only [List.length_cons,pow_succ,addBlocks,gap_block,mass_block]
    calc
      _ = 44 * (11^tail.length * (addBlocks f tail q i - addBlocks f tail q j)) := by ring
      _ ≤ 44 * (2^tail.length * mass (addBlocks f tail q)) := Nat.mul_le_mul_left 44 ih
      _ ≤ _ := by
        rw [show 44 * (2^tail.length * mass (addBlocks f tail q)) =
          (2^tail.length * 2) * (22 * mass (addBlocks f tail q)) by ring]
        apply Nat.mul_le_mul_left
        omega

theorem numeric : 3*2^68*10^49 < 11^68-2*2^68 ∧
    3*2^117*10^86 < 11^117-2*2^117 := by decide +kernel

end CubeRecordGadget
