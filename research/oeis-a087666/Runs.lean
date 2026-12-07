import Itinerary

namespace OMA.FloorSquaring

/-- The first s residues agree with the fixed state 3+r. At step s the
unit of the displacement is transported by the multiplier r^s modulo 3. -/
theorem fixed_run (r : ℕ) (hr : r<3) (s u : ℕ) :
    (∀ i<s, orbit (3+r+3^s*u) i % 3 = r) ∧
    orbit (3+r+3^s*u) s ≡ r+r^s*u [MOD 3] := by
  induction s generalizing u with
  | zero => simp [orbit,Nat.ModEq, Nat.add_assoc]
  | succ s ih =>
    let e := 3^s*u
    let v := u*(6+r+3*e)
    have seed : 3+r+3^(s+1)*u=3+r+3*e := by dsimp [e]; ring
    have step : advance (3+r+3^(s+1)*u)=3+r+3^s*v := by
      rw [seed]
      unfold advance
      rw [show (3+r+3*e)/3 = 1+e by omega]
      dsimp [v,e]; ring
    obtain ⟨earlier,exit⟩ := ih v
    have vmod : v ≡ u*r [MOD 3] := by
      apply Nat.ModEq.mul_left
      change (6+r+3*e)%3=r%3
      omega
    constructor
    · intro i hi
      cases i with
      | zero => change (3+r+3^(s+1)*u)%3=r; rw [seed]; omega
      | succ i => rw [←orbit_shift, step]; exact earlier _ (by omega)
    · rw [←orbit_shift,step]
      apply exit.trans
      have heq : r+r^s*(u*r)=r+r^(s+1)*u := by ring
      rw [←heq]; exact (vmod.mul_left _).add_left _

/-- These positive seeds first reach a multiple of three at exactly s. -/
theorem first_hit {r s u : ℕ} (hr : 0<r) (hr' : r<3) (hu : (r+r^s*u)%3=0) :
    orbit (3+r+3^s*u) s%3=0 ∧ ∀ i<s, orbit (3+r+3^s*u) i%3≠0 := by
  obtain ⟨before, last⟩ := fixed_run r hr' s u
  constructor
  · exact Eq.trans last hu
  · intro i hi
    rw [before i hi]; omega

end OMA.FloorSquaring
