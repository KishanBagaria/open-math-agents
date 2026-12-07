import ClusterCerts

namespace OMA.BooleClusters

/-- Coefficient identity modulo X^d - 1. All coefficients are packed with
sixteen-bit spacing as in ClusterCerts. Degree of the unreduced product is < 2d. -/
def quadraticTest (p d : Nat) (sign : Nat) : Bool :=
  let h := supports p d
  let sum := h.1 ||| h.2
  let ratioPlusOne := plus (0,1) (if p%3=1 then (sum,0) else (0,sum))
  let sq := pack (h.2,h.1)^2
  let cut := 1 <<< (16*d)
  let q := pack ((1 <<< d)-1,0)
  normalize 12 (sign*(sq%cut + sq/cut)+q) == pack ratioPlusOne

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem quadratic_orbit_tests :
    quadraticTest 83 499 2 = true ∧ quadraticTest 107 643 2 = true ∧
    quadraticTest 367 2203 1 = true := by decide +kernel

#print axioms quadratic_orbit_tests
end OMA.BooleClusters
