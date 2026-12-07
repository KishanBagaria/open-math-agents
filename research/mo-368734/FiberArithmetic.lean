import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

namespace OMA.QuinticCycles

private def signedPerms (m e : ℕ) : ℕ :=
  if 2 ≤ m then m.factorial / 2 else if e = 0 then 1 else 0

private def decorations (m s c : ℕ) : ℕ :=
  if m = 0 then (if c = 0 then 1 else 0) else s^(m-1)

def cleanFiber (r s e c : ℕ) : ℚ :=
  let terms := (List.range (r+1)).map fun j =>
    (-1 : ℤ)^j * (r.choose j : ℤ) * signedPerms (r-j) e * decorations (r-j) s c
  (terms.sum : ℚ) / ((r.factorial * s^(r-1) / 2 : ℕ) : ℚ)

def lowerFiber : ℚ :=
  24539518015114477014706107860893332801004876503256068070278846346878773 /
  169394519555794903876432285533152547991377079276173322893656064000000000

def upperFiber : ℚ :=
  3169396495048988660406119680097715933873535900104463807846401671638829 /
  18231762155419521151626140259978431882579362758435875208560640000000000

def jointFiber (a b c d e : ℕ) := cleanFiber 5 1 a 0 * cleanFiber 10 2 b c * cleanFiber 40 3 d e

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem fiber_bounds :
    (∀ a b c d : Fin 2, ∀ e : Fin 3, lowerFiber ≤ jointFiber a b c d e ∧ jointFiber a b c d e ≤ upperFiber) ∧
    jointFiber 1 0 1 0 1 = lowerFiber ∧ jointFiber 0 1 1 1 2 = upperFiber := by
  decide +kernel

end OMA.QuinticCycles
