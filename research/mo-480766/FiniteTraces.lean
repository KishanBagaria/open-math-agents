import Lean

namespace OMA.MordellFiber

/-- Base-seven encoding of three coefficients. Unused high digits are zero. -/
def pack (a b c : Nat) : Nat := a%7 + 7*(b%7) + 49*(c%7)

def mul (r x y : Nat) : Nat :=
  let a := x%7; let b := x/7%7; let c := x/49
  let d := y%7; let e := y/7%7; let f := y/49
  if r=1 then a*d%7
  else if r=2 then pack (a*d+6*b*e) (a*e+b*d) 0
  else pack (a*d+2*(b*f+c*e)) (a*e+b*d+2*c*f) (a*f+b*e+c*d)

/-- The target is cube minus fourth power minus one. -/
def rhs (u v : Nat) : Nat :=
  pack (u%7+13-v%7) (u/7%7+7-v/7%7) (u/49+7-v/49)

def hist (q : Nat) (f : Nat → Nat) : Array Nat := Id.run do
  let mut out := Array.replicate q 0
  for x in [:q] do
    let i := f x
    out := out.setIfInBounds i (out[i]!+1)
  return out

def affineCount (r : Nat) : Nat := Id.run do
  let q := 7^r
  let sq x := mul r x x
  let squares := hist q sq
  let cubes := hist q (fun x => mul r x (sq x))
  let fourths := hist q (fun x => sq (sq x))
  let mut acc := 0
  for x in [:q] do
    if cubes[x]! != 0 then
      for t in [:q] do
        if fourths[t]! != 0 then
          acc := acc + cubes[x]! * fourths[t]! * squares[rhs x t]!
  return acc

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem trace_counts : affineCount 1 = 35 ∧ affineCount 2 = 2303 ∧ affineCount 3 = 116963 := by
  decide +kernel

end OMA.MordellFiber
