import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace OMA.DyadicWindow

/-- Residues at j steps before an inadmissible endpoint of index zero, modulo m. -/
def forbidden (m : ℕ) [NeZero m] (d : ZMod m) : ℕ → Finset (ZMod m)
  | 0 => Finset.univ.filter fun x => x * (x+d) ≠ 0
  | j + 1 =>
    let t : ZMod m := -((j+1 : ℕ) : ZMod m)
    let images := (forbidden m d j).image fun z => t*z
    Finset.univ.filter fun x => x*(x+t+d) ∈ images

/-- Any actual integer recurrence that fails at n gives a forbidden residue
at every earlier index covered by its history. -/
theorem pull_history {m n d : ℕ} [NeZero m] (x : ℕ → ℕ)
    (hn : (n : ZMod m) = 0)
    (bad : (x n : ZMod m) * ((x n : ZMod m)+(d : ZMod m)) ≠ 0) :
    ∀ j, j < n → (∀ k, n-j ≤ k → k < n → k*x (k+1) = x k*(x k+k+d)) →
      (x (n-j) : ZMod m) ∈ forbidden m (d : ZMod m) j := by
  intro j
  induction j with
  | zero =>
    intro _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using bad⟩
  | succ j ih =>
    intro hj hist
    have next : n-(j+1)+1 = n-j := by omega
    have it : (↑(n-(j+1)) : ZMod m) = -((j+1:ℕ):ZMod m) := by
      rw [Nat.cast_sub (by omega : j + 1 ≤ n), hn, zero_sub]
    have h := congrArg (fun z : ℕ => (z : ZMod m)) (hist (n-(j+1)) le_rfl (by omega))
    simp only [next, Nat.cast_mul, Nat.cast_add] at h
    rw [it] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨_, ih (by omega) (fun k hk hi => hist k (by omega) hi), h⟩⟩

/-- An empty set of forbidden starting residues certifies divisibility at all
multiples of the modulus, regardless of initial value and offset. -/
theorem suffix_divides {m n d j : ℕ} [NeZero m] (x : ℕ → ℕ)
    (hj : j < n) (hn : m ∣ n)
    (hist : ∀ k, n-j ≤ k → k < n → k*x (k+1) = x k*(x k+k+d))
    (empty : forbidden m (d : ZMod m) j = ∅) : m ∣ x n*(x n+d) := by
  by_contra no
  have bad : (x n : ZMod m) * ((x n : ZMod m)+(d : ZMod m)) ≠ 0 := by
    rw [←Nat.cast_add, ←Nat.cast_mul]
    exact fun h => no ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h := pull_history x ((ZMod.natCast_eq_zero_iff _ _).mpr hn) bad j hj hist
  rw [empty] at h
  exact Finset.notMem_empty _ h

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem one_bit : ∀ d : ZMod 2, forbidden 2 d 1 = ∅ := by decide
theorem two_bits : ∀ d : ZMod 4, forbidden 4 d 1 = ∅ := by decide
theorem three_bits : ∀ d : ZMod 8, forbidden 8 d 3 = ∅ := by decide
theorem four_bits : ∀ d : ZMod 16, forbidden 16 d 3 = ∅ := by decide
theorem five_bits : ∀ d : ZMod 32, forbidden 32 d 7 = ∅ := by decide

end OMA.DyadicWindow
