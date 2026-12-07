import Stopping

namespace OMA.FloorSquaring
open OMA.S_oeis_a087666

private lemma four_pow (k : ℕ) : 4^k % 3=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Every depth at least three occurs on an explicit full progression inside the official leaf. -/
theorem every_depth (s j : ℕ) (hs : 3≤s) :
    let n := 5+3^s*(2^(s%2)+3*j)
    6≤n ∧ n%27=5 ∧ (b n s).den=1 ∧ ∀ i<s, (b n i).den≠1 := by
  let u := 2^(s%2)+3*j
  have htwo : (2^s * 2^(s%2))%3=1 := by
    have e : s+s%2=2*((s+1)/2) := by omega
    rw [←pow_add, e, pow_mul]; exact four_pow _
  have hmod : (2+2^s*u)%3=0 := by
    dsimp [u]; rw [Nat.mul_add]
    have hm : 2^s * (3*j) = 3*(2^s*j) := by ring
    rw [hm]; omega
  have hit := first_integer (r:=2) (by decide) (by decide) hmod
  have e : s=3+(s-3) := by omega
  have mod27 : 3^s*u=27*(3^(s-3)*u) := by
    conv_lhs => lhs; rw [e, pow_add]; norm_num
    ring
  have hu : 0<u := by dsimp [u]; positivity
  have hn : 0<3^s*u := by positivity
  exact ⟨by change 6≤5+3^s*u; omega,by change (5+3^s*u)%27=5; rw [mod27]; omega,hit⟩

end OMA.FloorSquaring
