import Endpoint

namespace OMA.Xausa
open OMA.S_oeis_a380414

private theorem move {n j : ℕ} (h : j<n) :
    inner n (n-j) = (q j + inner n (n-(j+1))).totient := by
  have e : n-(j+1)+1=n-j := by omega
  conv_lhs => rw [←e,inner]
  rw [show n-(n-(j+1)+1)=j by omega]

/-- The possible tails after s steps from the deepest endpoint r. -/
noncomputable def blockStates (l r : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | s+1 =>
    let j := r-(s+1)
    let moved := (blockStates l r s).image (fun x => (q j + x).totient)
    if l≤j then insert 0 moved else moved

theorem block_covers {l r s n : ℕ} (hs : s≤r) (hl : l≤n) (hr : n≤r) (active : r-s≤n) :
    inner n (n-(r-s)) ∈ blockStates l r s := by
  induction s with
  | zero => have e : n=r := by omega
            subst n
            simp [blockStates,inner]
  | succ s ih =>
    let j := r-(s+1)
    have eq : r-s=j+1 := by dsimp [j]; omega
    change inner n (n-j) ∈ if l≤j then insert 0 _ else _
    by_cases h : n=j
    · have test : l≤j := h ▸ hl
      rw [if_pos test,h,Nat.sub_self]
      exact Finset.mem_insert_self _ _
    · have gt : j<n := by dsimp [j] at *; omega
      have done := ih (by omega) (by omega)
      rw [eq] at done
      have moved := Finset.mem_image_of_mem (fun x : ℕ => (q j + x).totient) done
      rw [move gt]
      split
      · exact Finset.mem_insert_of_mem moved
      · exact moved

/-- Equality of tails at a common depth persists through every shallower depth. -/
theorem shallower {d k m n : ℕ} (le : d≤k) (hm : k≤m) (hn : k≤n)
    (eq : inner m (m-k)=inner n (n-k)) : inner m (m-d)=inner n (n-d) := by
  induction k, le using Nat.le_induction with
  | base => exact eq
  | succ j _ ih =>
    apply ih (by omega) (by omega)
    rw [move (show j<m by omega),move (show j<n by omega),eq]

/-- An overlapping block may use its first endpoint as the reference for all its members. -/
theorem block_transfers {l r s d n z : ℕ} (hs : s≤r) (stop : r-s≤l) (hd : d≤r-s)
    (hl : l≤n) (hr : n≤r) (one : blockStates l r s={z}) :
    inner n (n-d)=inner l (l-d) := by
  have a := block_covers hs hl hr (stop.trans hl)
  have b := block_covers hs (le_refl l) (hl.trans hr) stop
  rw [one,Finset.mem_singleton] at a b
  exact shallower hd (stop.trans hl) stop (a.trans b.symm)

end OMA.Xausa
