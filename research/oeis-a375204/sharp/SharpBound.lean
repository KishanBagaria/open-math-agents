import SharpTransfer

namespace OMA.ThreeSquareSharp
open OMA.S_oeis_a375204

/-- Sharp least-coordinate bound for every radicand and each odd prime up to 4000. -/
theorem finite_prime_bound (p d : ℕ) (hp : p.Prime) (lo : 2 < p) (hi : p ≤ 4000) :
    507*(a (p^2*d)).toNat^2 ≤ 25*(p^2*d) :=
  prime_bound_of_cover p hp.pos (OMA.StrongCover.finite_integer_cover p hp lo hi) d

#print axioms finite_prime_bound
end OMA.ThreeSquareSharp
