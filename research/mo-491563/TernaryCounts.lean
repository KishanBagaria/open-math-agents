import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Defs

namespace OMA.TrinomialCounts

/-- Entries are indexed by the number of carries (zero, one or two)
and by whether the last ternary digit produced an outgoing carry. -/
structure Counts where
  z0 : ℚ
  o0 : ℚ
  z1 : ℚ
  o1 : ℚ
  z2 : ℚ
  o2 : ℚ
  deriving DecidableEq

private def step (a : Counts) : Counts :=
  ⟨2*a.z0+a.o0, 0, 2*a.z1+a.o1, a.z0+2*a.o0,
    2*a.z2+a.o2, a.z1+2*a.o1⟩

def counts : ℕ → Counts
  | 0 => ⟨1,0,0,0,0,0⟩
  | n+1 => step (counts n)

private def formula (h t : ℚ) : Counts :=
  ⟨t,0,(h-1)*t/4,t/2,(h^2+3*h-10)*t/32,(h+2)*t/8⟩

private theorem formula_step (h t : ℚ) :
    step (formula h t) = formula (h+1) (2*t) := by
  unfold step formula
  congr 1 <;> ring

theorem count_formula (n : ℕ) :
    counts (n+2) = formula (n+2) (2^(n+2)) := by
  induction n with
  | zero => norm_num [counts, step, formula]
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,counts,ih,formula_step,pow_succ]
    push_cast
    congr 1 <;> ring

private def one (h : ℕ) := (counts h).z1 + (counts h).o1
private def two (h : ℕ) := (counts h).z2 + (counts h).o2

/-- Exact numbers in the valuation-one and valuation-two branches for d=n+3
ternary digits, after applying the last-digit formulas in the manuscript. -/
theorem valuation_branches (n : ℕ) :
    2*one (n+2) + 2^(n+2) = ((n+3:ℚ)+2)*2^(n+1) ∧
    4*(2*two (n+2)+2*one (n+1)) =
      ((n+3:ℚ)^2+9*(n+3)-12)*2^n := by
  cases n with
  | zero => norm_num [one, two, counts, step]
  | succ n =>
    unfold one two
    rw [show n+1+1=n+2 by omega,count_formula n,count_formula (n+1)]
    unfold formula
    push_cast
    simp only [pow_succ]
    constructor <;> ring

#print axioms count_formula
#print axioms valuation_branches
end OMA.TrinomialCounts
