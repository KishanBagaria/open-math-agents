import Mathlib.Algebra.Field.ZMod

namespace OMA.RecurrenceSieve

/-- After j modular updates, the result represents the term of index j+1. -/
def state {p : Nat} [Fact p.Prime] (a d : ZMod p) : Nat → ZMod p
  | 0 => a
  | j+1 => let x := state a d j
           x*(x+((j+1 : Nat):ZMod p)+d)/((j+1 : Nat):ZMod p)

theorem agrees {p : Nat} [Fact p.Prime] {d : Int} (x : Nat → Int)
    (h : ∀ j, 0 < j → j < p → (j : Int)*x (j+1) = x j*(x j+j+d)) :
    ∀ j, j < p → state (p := p) (x 1) d j = x (j+1) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [state,ih (by omega)]
    have nonzero : ((j+1 : Nat) : ZMod p) ≠ 0 := by
      intro bad
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((ZMod.natCast_eq_zero_iff _ _).mp bad)
    apply (div_eq_iff nonzero).mpr
    have hh := congrArg (fun z : Int => (z : ZMod p)) (h (j+1) (by omega) hj)
    simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast] at hh
    simpa only [mul_comm] using hh.symm

/-- An integer orbit surviving its p-th division must pass the finite field test. -/
theorem necessary {p : Nat} [Fact p.Prime] {d : Int} (x : Nat → Int)
    (h : ∀ j, 0 < j → j ≤ p → (j : Int)*x (j+1) = x j*(x j+j+d)) :
    let z := state (p := p) (x 1) d (p-1)
    z*(z+d)=0 := by
  have hp := (Fact.out : p.Prime).pos
  dsimp only
  have hx := agrees (p := p) x (fun i hi hlt => h i hi hlt.le) (p-1) (by omega)
  rw [show p-1+1=p by omega] at hx
  rw [hx]
  have hpstep := congrArg (fun z : Int => (z : ZMod p)) (h p hp le_rfl)
  simpa only [Int.cast_mul,Int.cast_add,Int.cast_natCast,ZMod.natCast_self,
    zero_mul,add_zero] using hpstep.symm

end OMA.RecurrenceSieve
