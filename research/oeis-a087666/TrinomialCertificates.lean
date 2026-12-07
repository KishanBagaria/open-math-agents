import Lean

namespace OMA.PeriodWords.FiniteCertificate

/-- Insert a zero between successive bits, giving squaring in binary coefficient encoding. -/
def squareBits (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => x%2 + 4*squareBits (x/2) k

/-- Reduce all bits of degree ≥m using X^m = X^a+1. -/
def foldHigh (m a n : Nat) : Nat :=
  let hi := n >>> m
  (n % (1 <<< m)) ^^^ hi ^^^ (hi <<< a)

/-- For a≤m/2, two folds suffice for the square of a reduced polynomial. -/
def frob (m a n : Nat) : Nat := foldHigh m a (foldHigh m a (squareBits n m))

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1,x => iter f k (f x)

def lucasLehmer (m : Nat) : Nat :=
  let n := (1 <<< m)-1
  iter (fun s => (s*s+n-2)%n) (m-2) 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem trinomial_521 : iter (frob 521 32) 521 2=2 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem lucas_lehmer_521 : lucasLehmer 521=0 := by decide +kernel

end OMA.PeriodWords.FiniteCertificate
