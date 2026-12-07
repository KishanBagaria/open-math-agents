import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace OMA.MirrorSieve

/-- The centered differences of consecutive mirror weights expand by ten modulo q.
A nonzero starting frequency forces a large centered representative in a short block. -/
theorem block_escape (q a : ℤ) (L : ℕ) (r : ℕ → ℤ) (hq : 0 < q)
    (hlen : q ≤ 10^L) (hne : ¬ q ∣ a)
    (hr : ∀ i ≤ L, 10 * r (i+1) - r i ≡ a*10^i [ZMOD q]) :
    ∃ i ≤ L+1, q ≤ 121 * r i ∨ q ≤ -(121 * r i) := by
  by_contra! small
  let d (i : ℕ) := 10 * r (i+1) - r i
  have dbd {i : ℕ} (hi : i ≤ L) : -q < 11 * d i ∧ 11 * d i < q := by
    have b := small i (by omega)
    have c := small (i+1) (by omega)
    dsimp only [d]
    omega
  have step {i : ℕ} (hi : i < L) : d (i+1) = 10*d i := by
    have cong : d (i+1) ≡ 10*d i [ZMOD q] := (hr (i+1) (by omega)).trans (by
      change a * 10^(i+1) ≡ 10 * (10 * r (i+1) - r i) [ZMOD q]
      rw [pow_succ, show a * (10^i*10) = 10*(a*10^i) by ring]
      exact (hr i (by omega)).symm.mul_left 10)
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp cong
    have h1 := dbd (i:=i) (by omega)
    have h2 := dbd (i:=i+1) (by omega)
    by_cases k0 : k=0
    · subst k; simpa using hk.symm
    rcases lt_or_gt_of_ne k0 with neg | pos
    · have h := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hq.le
      rw [mul_neg_one] at h
      omega
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hq.le
      rw [mul_one] at h
      omega
  have iter (i : ℕ) (hi : i ≤ L) : d i = 10^i * d 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [step (by omega : i < L), ih (by omega), pow_succ]; ring
  have dne : d 0 ≠ 0 := by
    intro hz
    have h : d 0 ≡ a [ZMOD q] := by simpa [d] using hr 0 (by omega)
    exact hne (Int.modEq_zero_iff_dvd.mp (hz ▸ h.symm))
  have b := dbd (i:=L) (le_refl _)
  rw [iter L (le_refl _)] at b
  have po : 0 ≤ (10:ℤ)^L := by positivity
  rcases lt_or_gt_of_ne dne with neg | pos
  · have h := mul_le_mul_of_nonneg_left (show d 0 ≤ -1 by omega) po
    rw [mul_neg_one] at h
    omega
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ d 0 by omega) po
    rw [mul_one] at h
    omega

/-- A finite block of paired decimal positions. The right-hand exponent decreases
along the block, exactly as it does in an odd-length palindrome. -/
def mirror (start top i : ℕ) : ℤ := 10^(start+i) + 10^(top-i)

theorem mirror_step (start top i : ℕ) (h : i < top) :
    10 * mirror start top (i+1) - mirror start top i = 99*10^(start+i) := by
  unfold mirror
  rw [show start+(i+1)=start+i+1 by omega, pow_succ,
    show top-i=top-(i+1)+1 by omega, pow_succ]
  ring

theorem mirror_escape (q a : ℤ) (start top L : ℕ) (r : ℕ → ℤ) (hq : 0 < q)
    (hlen : q ≤ 10^L) (ht : L < top) (hne : ¬ q ∣ 99*a*10^start)
    (hr : ∀ i ≤ L+1, r i ≡ a*mirror start top i [ZMOD q]) :
    ∃ i ≤ L+1, q ≤ 121 * r i ∨ q ≤ -(121 * r i) := by
  apply block_escape q (99*a*10^start) L r hq hlen hne
  intro i hi
  have H := ((hr (i+1) (by omega)).mul_left 10).sub (hr i (by omega))
  convert H using 1
  have h := mirror_step start top i (by omega)
  rw [pow_add] at h
  linear_combination -a*h

/-- Denominators dividing 99 are allowed for odd decimal lengths. Every paired
coefficient is invertible modulo q: `50 * 10^j` is a concrete inverse. -/
theorem exceptional_unit (q : ℤ) (hq : q ∣ 99) (k j : ℕ) (hj : j ≤ k) :
    (50 * 10^j) * ((10:ℤ)^j + 10^(2*k-j)) ≡ 1 [ZMOD q] := by
  have h : (10:ℤ)^2 ≡ 1 [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    norm_num
    simpa using hq
  have hpow (i : ℕ) : (10:ℤ)^(2*i) ≡ 1 [ZMOD q] := by
    simpa [pow_mul] using h.pow i
  have fact : (50 * (10:ℤ)^j)*(10^j+10^(2*k-j)) =
      50*(10^(2*j)+10^(2*k)) := by
    rw [show 2*j=j+j by omega, show (10:ℤ)^(2*k) = 10^j*10^(2*k-j) by
      rw [← pow_add]; congr 1; omega, pow_add]
    ring
  rw [fact]
  exact (((hpow j).add (hpow k)).mul_left 50).trans (by convert h using 1; norm_num)

theorem exceptional_escape (q a r : ℤ) (hq : 0 < q) (hd : q ∣ 99) (ha : ¬ q ∣ a)
    (k j : ℕ) (hj : j ≤ k) (hr : r ≡ a*((10:ℤ)^j+10^(2*k-j)) [ZMOD q]) :
    q ≤ 121*r ∨ q ≤ -(121*r) := by
  have H := ((exceptional_unit q hd k j hj).mul_left a)
  have hn : r ≠ 0 := by
    intro zero
    apply ha
    apply Int.modEq_zero_iff_dvd.mp
    calc
      a ≡ a*((50*10^j) * (10^j+10^(2*k-j))) [ZMOD q] := by simpa using H.symm
      _ = (50*10^j) * (a*(10^j+10^(2*k-j))) := by ring
      _ ≡ (50*10^j)*r [ZMOD q] := hr.symm.mul_left _
      _ = 0 := by simp [zero]
  have bound : q ≤ 99 := Int.le_of_dvd (by decide) hd
  omega

end OMA.MirrorSieve
