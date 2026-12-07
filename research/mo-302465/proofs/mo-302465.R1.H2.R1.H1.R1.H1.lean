import OMAReductions.R_mo_302465_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Both parities in the nontriangular case of Z.-W. Sun, “Mixed sums of squares and
triangular numbers”, Acta Arith. 127 (2007), Theorem 1(ii). We construct an
integral quaternion neighbor that interchanges the two parities. The proof
of Legendre's three-square theorem is carried over from the merged project
proof of mo-302465.R1.H1 by @orangepillapp with its provenance below.
Credit: @KishanBagaria.
-/

-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre

/-- `k` is a sum of three natural squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k

/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → S3 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre

/-!
Integral quaternion descent for the nullspace of a three-square vector modulo
an odd prime. The four-square multiplier descent follows the classical proof
of Lagrange's theorem, as formalized in Mathlib.NumberTheory.SumFourSquares.
The additional congruences survive every right multiplication and division.
-/
namespace OMA.TernaryNeighbor

private structure Q (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

private theorem sameQ {R : Type} {x y : Q R} (a : x.a=y.a) (b : x.b=y.b)
    (c : x.c=y.c) (d : x.d=y.d) : x=y := by
  cases x; cases y; simp_all

private def N {R : Type} [CommRing R] (x : Q R) := x.a^2+x.b^2+x.c^2+x.d^2
private def M {R : Type} [CommRing R] (x y : Q R) : Q R :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d, x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c+x.c*y.a+x.d*y.b-x.b*y.d, x.a*y.d+x.d*y.a+x.b*y.c-x.c*y.b⟩
private def C {R : Type} [CommRing R] (x : Q R) : Q R := ⟨x.a,-x.b,-x.c,-x.d⟩
private def Z {R : Type} [CommRing R] : Q R := ⟨0,0,0,0⟩
private def S {R : Type} [CommRing R] (k : R) (x : Q R) : Q R := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
private def red (m : ℕ) (x : Q ℤ) : Q (ZMod m) := ⟨x.a,x.b,x.c,x.d⟩

private theorem mul_norm {R : Type} [CommRing R] (x y : Q R) : N (M x y) = N x * N y := by
  dsimp [M,N]; ring
private theorem conj_norm {R : Type} [CommRing R] (x : Q R) : N (C x) = N x := by dsimp [C,N]; ring
private theorem scale_norm {R : Type} [CommRing R] (k : R) (x : Q R) : N (S k x) = k^2 * N x := by dsimp [S,N]; ring
private theorem self_conj {R : Type} [CommRing R] (x : Q R) : M x (C x) = ⟨N x,0,0,0⟩ := by
  apply sameQ <;> dsimp [M,C,N] <;> ring
private theorem assocM {R : Type} [CommRing R] (x y z : Q R) : M x (M y z) = M (M x y) z := by
  apply sameQ <;> dsimp [M] <;> ring
private theorem zeroM {R : Type} [CommRing R] (x : Q R) : M Z x = Z := by simp [M,Z]
private theorem redM (m : ℕ) (x y : Q ℤ) : red m (M x y) = M (red m x) (red m y) := by
  simp [red,M]
private theorem redC (m : ℕ) (x : Q ℤ) : red m (C x) = C (red m x) := by simp [red,C]
private theorem redS (m : ℕ) (k : ℤ) (x : Q ℤ) : red m (S k x) = S (k : ZMod m) (red m x) := by simp [red,S]
private theorem redN (m : ℕ) (x : Q ℤ) : N (red m x) = (N x : ℤ) := by simp [red,N]
private theorem red_zero (m : ℕ) (x : Q ℤ) :
    red m x = Z ↔ (m:ℤ)∣x.a ∧ (m:ℤ)∣x.b ∧ (m:ℤ)∣x.c ∧ (m:ℤ)∣x.d := by
  simp [red,Z,Q.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd]
private theorem divisible (m : ℕ) (x : Q ℤ) (h : red m x = Z) : ∃ y, x = S (m:ℤ) y := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := (red_zero m x).mp h
  exact ⟨⟨a,b,c,d⟩, sameQ ha hb hc hd⟩

private theorem nonnegN (x : Q ℤ) : 0 ≤ N x := by dsimp [N]; positivity
private theorem norm_eq_zero (x : Q ℤ) (h : N x = 0) : x = Z := by
  obtain ⟨a,b,c,d⟩:=x
  dsimp [N] at h
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  simp only [Z,Q.mk.injEq]
  exact ⟨sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega),
    sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega)⟩

private def K (p : ℕ) (w q : Q ℤ) : Prop := red p (M w q) = Z
private theorem product_strip {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : (m : ZMod p) ≠ 0)
    (w q f u : Q ℤ) (hq : K p w q) (hu : M q f = S (m:ℤ) u) : K p w u := by
  change red p (M w q) = Z at hq
  have h : red p (M w (M q f)) = Z := by rw [assocM,redM,hq,zeroM]
  have hs : M w (S (m:ℤ) u) = S (m:ℤ) (M w u) := by
    apply sameQ <;> dsimp [M,S] <;> ring
  rw [hu,hs,redS,Int.cast_natCast] at h
  change red p (M w u) = Z
  generalize red p (M w u) = y at h ⊢
  cases y
  simpa [S,Z,Q.mk.injEq,hm] using h


private def balanced (m : ℕ) [NeZero m] (x : Q ℤ) : Q ℤ :=
  ⟨(x.a : ZMod m).valMinAbs, (x.b : ZMod m).valMinAbs,
   (x.c : ZMod m).valMinAbs, (x.d : ZMod m).valMinAbs⟩
private theorem red_balanced (m : ℕ) [NeZero m] (x : Q ℤ) :
    red m (balanced m x) = red m x := by simp [balanced,red]
private theorem small_balanced (m : ℕ) [NeZero m] (odd : ¬2∣m) (x : Q ℤ) :
    N (balanced m x) < (m:ℤ)^2 := by
  have hsq (a : ℤ) : 4*(a:ZMod m).valMinAbs^2 < (m:ℤ)^2 := by
    have bound := (mul_le_mul' (le_refl 2) (a:ZMod m).natAbs_valMinAbs_le).trans_lt
      (Nat.mul_div_lt_iff_not_dvd.2 odd)
    have ab : 2*|(a:ZMod m).valMinAbs| < (m:ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast bound
    have sq := mul_self_lt_mul_self (show (0:ℤ)≤2*|(a:ZMod m).valMinAbs| by positivity) ab
    nlinarith only [sq,sq_abs (a:ZMod m).valMinAbs]
  dsimp [N,balanced]
  linarith only [hsq x.a,hsq x.b,hsq x.c,hsq x.d]

private def two_unit (i : Fin 3) : Q ℤ :=
  if i=0 then ⟨1,1,0,0⟩ else if i=1 then ⟨1,0,1,0⟩ else ⟨1,0,0,1⟩
private theorem norm_two (i : Fin 3) : N (two_unit i) = 2 := by
  unfold two_unit; split <;> (first | split <;> decide | decide)
private theorem parity_table :
    ∀ a b c d : ZMod 2, N ⟨a,b,c,d⟩ = 0 →
    ∃ i : Fin 3, M ⟨a,b,c,d⟩ (red 2 (two_unit i)) = Z := by decide +kernel

private theorem small_factor {p m : ℕ} (hp : p.Prime) (hm : 0<m) (hmp : m<p) (h1 : m ≠ 1)
    (q : Q ℤ) (hq : N q = (p:ℤ)*m) (odd : ¬2∣m) :
    ∃ (r : ℕ) (f : Q ℤ), 0 < r ∧ r < m ∧ N f = (m:ℤ)*r ∧ red m (M q (C f)) = Z := by
  let : NeZero m := ⟨hm.ne'⟩
  let f := balanced m q
  have hf : red m f = red m q := red_balanced _ _
  have hmod : ((N f : ℤ) : ZMod m) = 0 := by
    rw [← redN,hf,redN,hq]
    simp
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hmod
  have hnn := nonnegN f
  have mp : (0:ℤ)<m := by exact_mod_cast hm
  have hnz : z ≠ 0 := by
    rintro rfl
    have hf0 := norm_eq_zero f (by simpa using hz)
    have hq0 : red m q = Z := by rw [← hf,hf0]; simp [red,Z]
    obtain ⟨u,hu⟩ := divisible _ _ hq0
    have hn : (p:ℤ)*m = (m:ℤ)^2*N u := by rw [← hq, hu,scale_norm]
    have hd : (m:ℤ) ∣ (p:ℤ) := ⟨N u, mul_left_cancel₀ mp.ne' (by linear_combination hn)⟩
    have hd' : m ∣ p := by exact_mod_cast hd
    exact (hp.eq_one_or_self_of_dvd _ hd').elim h1 hmp.ne
  have hzpos : 0 < z := by by_contra! hn; nlinarith only [mul_neg_of_pos_of_neg mp (show z<0 by omega),hz,hnn]
  have hsmall := small_balanced m odd q
  change N f < _ at hsmall
  have hzlt : z < (m:ℤ) := by by_contra! hn; nlinarith only [mul_le_mul_of_nonneg_left hn mp.le,hz,hsmall]
  refine ⟨z.toNat,f,by omega,by omega,by simpa [Int.toNat_of_nonneg hzpos.le] using hz,?_⟩
  rw [redM,redC, hf, self_conj,redN,hq]
  simp [Z]


private theorem descend (p : ℕ) (hp : p.Prime) (ho : 2<p) (w : Q ℤ) (m : ℕ)
    (hm : 0<m) (hmp : m<p) (q : Q ℤ) (ker : K p w q) (norm : N q = (p:ℤ)*m) :
    ∃ e : Q ℤ, K p w e ∧ N e = p := by
  let : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases one : m=1
    · exact ⟨q,ker,by simpa [one] using norm⟩
    have mp : (0:ℤ)<m := by exact_mod_cast hm
    by_cases ev : 2∣m
    · have zn : N (red 2 q)=0 := by rw [redN,norm]; simp [(ZMod.natCast_eq_zero_iff m 2).mpr ev]
      obtain ⟨a,b,c,d⟩ := q
      obtain ⟨i,hi⟩ := parity_table _ _ _ _ zn
      have hdiv : red 2 (M ⟨a,b,c,d⟩ (two_unit i)) = Z := by rw [redM]; exact hi
      obtain ⟨u,hu⟩ := divisible _ _ hdiv
      have ku := product_strip (p:=p) 2 (fun he => (not_le_of_gt ho) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp he)))
        w _ _ u ker hu
      have normu := congrArg N hu
      rw [mul_norm,norm_two,scale_norm,norm] at normu
      have eq : (m:ℤ)=2*(↑(m/2):ℤ) := by exact_mod_cast (show m=2*(m/2) by omega)
      apply ih (m/2) (by omega) (by omega) (by omega) u ku
      push_cast at normu
      rw [eq] at normu
      linarith
    · obtain ⟨r,f,rp,rm,nf,div⟩ := small_factor hp hm hmp one q norm ev
      obtain ⟨u,hu⟩ := divisible _ _ div
      have ku := product_strip (p:=p) m (fun he => (not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).mp he))) w q (C f) u ker hu
      apply ih r rm rp (rm.trans hmp) u ku
      have normu := congrArg N hu
      rw [mul_norm,conj_norm,scale_norm,norm,nf] at normu
      apply mul_left_cancel₀ (pow_ne_zero 2 mp.ne')
      linear_combination -normu


private theorem singular_lift (p : ℕ) (hp : p.Prime) (ho : 2<p) (w : Q ℤ)
    (hn : (p:ℤ)∣N w) (prim : red p w ≠ Z) :
    ∃ e : Q ℤ, K p w e ∧ N e = p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let q := balanced p (C w)
  have eqred : red p q = red p (C w) := red_balanced _ _
  have wn : ((N w :ℤ) : ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hn
  have modn : ((N q :ℤ) : ZMod p)=0 := by rw [← redN,eqred,redN,conj_norm,wn]
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp modn
  have nn := nonnegN q
  have nz : N q ≠ 0 := by
    intro h0
    have cw : C (red p w)=Z := by rw [←redC,←eqred,norm_eq_zero q h0]; simp [red,Z]
    apply prim
    generalize red p w = r at cw ⊢
    obtain ⟨u,a,b,c⟩ := r
    simpa [C,Z,Q.mk.injEq] using cw
  have ppos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have neven : ¬2∣p := fun ev => (hp.eq_one_or_self_of_dvd _ ev).elim (by decide) (by omega)
  have lt : N q < (p:ℤ)^2 := small_balanced p neven (C w)
  have vp : 0<v := by by_contra! h; have hh := mul_nonpos_of_nonneg_of_nonpos ppos.le h; omega
  have vl : v<(p:ℤ) := by by_contra! h; nlinarith only [mul_le_mul_of_nonneg_left h ppos.le,hv,lt]
  apply descend p hp ho w v.toNat (by omega) (by omega) q _ (by simpa [Int.toNat_of_nonneg vp.le] using hv)
  change red p (M w q) = Z
  rw [redM,eqred,←redM,self_conj]
  simp [red,Z,wn]

theorem integral_neighbor (p : ℕ) (hp : p.Prime) (ho : 2<p) (t x y z : ℤ)
    (hn : (p:ℤ)∣t^2+x^2+y^2+z^2) (prim : ¬(p:ℤ)∣t) :
    ∃ a b c d X Y Z : ℤ, a^2+b^2+c^2+d^2=(p:ℤ) ∧
      (p:ℤ)*X=(a^2+b^2-c^2-d^2)*x+2*(b*c+a*d)*y+2*(b*d-a*c)*z ∧
      (p:ℤ)*Y=2*(b*c-a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d+a*b)*z ∧
      (p:ℤ)*Z=2*(b*d+a*c)*x+2*(c*d-a*b)*y+(a^2-b^2-c^2+d^2)*z ∧
      X^2+Y^2+Z^2=x^2+y^2+z^2 := by
  let w : Q ℤ := ⟨t,x,y,z⟩
  obtain ⟨e,hq,he⟩ := singular_lift p hp ho w hn (fun h => prim ((red_zero ..).mp h).1)
  have eq : red p (M (C e) (M w e))=Z := by
    rw [redM]; change _ = Z at hq; rw [hq]; cases (red p (C e)); simp [M,Z]
  obtain ⟨j,hj⟩ := divisible p _ eq
  obtain ⟨a,b,c,d⟩ := e; obtain ⟨r,X,Y,Z⟩ := j
  simp only [Q.mk.injEq,S,C,M,w] at hj
  change a^2+b^2+c^2+d^2 = p at he
  have ea := hj.1
  have ex := hj.2.1
  have ey := hj.2.2.1
  have ez := hj.2.2.2
  refine ⟨a,b,c,d,X,Y,Z,he,?_,?_,?_,?_⟩
  · linear_combination -ex
  · linear_combination -ey
  · linear_combination -ez
  · have re : r=t := by
      apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)
      linear_combination -ea + t*he
    have norm := congrArg N (show M (C ⟨a,b,c,d⟩) (M w ⟨a,b,c,d⟩)=S (p:ℤ) ⟨r,X,Y,Z⟩ by
      simpa only [Q.mk.injEq,S,C,M,w] using hj)
    rw [mul_norm,mul_norm,conj_norm,scale_norm] at norm
    dsimp [N,w] at norm
    rw [he,re] at norm
    apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0))
    linear_combination -norm

end OMA.TernaryNeighbor

namespace OMA.TernaryNeighbor

private theorem table :
    ∀ a b c d : ZMod 4, a^2+b^2+c^2+d^2=3 →
    ∀ x y : ZMod 4, (x=1 ∨ x=3) → (y=0 ∨ y=2) →
    let X := (a^2+b^2-c^2-d^2)*x+2*(b*c+a*d)*y+2*(b*d-a*c)*y
    let Y := 2*(b*c-a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d+a*b)*y
    let Z := 2*(b*d+a*c)*x+2*(c*d-a*b)*y+(a^2-b^2-c^2+d^2)*y
    (X=1 ∨ X=3) ∧ Y=3*(2-y) ∧ Z=3*(2-y) := by
  decide +kernel

/-- One integral p-neighbor reverses the parity type of the two even coordinates. -/
theorem parity_switch (p : ℕ) (hp : p.Prime) (ho : 2<p) (pp : (p:ZMod 4)=3)
    (t x y z : ℤ) (hn : (p:ℤ)∣t^2+x^2+y^2+z^2) (prim : ¬(p:ℤ)∣t)
    (sx : (x:ZMod 4)=1 ∨ (x:ZMod 4)=3) (sy : (y:ZMod 4)=0 ∨ (y:ZMod 4)=2)
    (sz : (z:ZMod 4)=(y:ZMod 4)) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=x^2+y^2+z^2 ∧
      ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
      (Y:ZMod 4)=2-(y:ZMod 4) ∧ (Z:ZMod 4)=2-(y:ZMod 4) := by
  obtain ⟨a,b,c,d,X,Y,Z,norm,ex,ey,ez,eq⟩ := integral_neighbor p hp ho t x y z hn prim
  have H := congrArg (fun z : ℤ => (z:ZMod 4)) norm
  have E := congrArg (fun z : ℤ => (z:ZMod 4)) ex
  have F := congrArg (fun z : ℤ => (z:ZMod 4)) ey
  have G := congrArg (fun z : ℤ => (z:ZMod 4)) ez
  push_cast at H E F G
  rw [pp] at H E F G
  rw [sz] at E F G
  obtain ⟨xx,yy,zz⟩ := table a b c d H x y sx sy
  rw [← E] at xx; rw [← F] at yy; rw [← G] at zz
  have odd (v : ZMod 4) (h : 3*v=1 ∨ 3*v=3) : v=1 ∨ v=3 := by revert v; decide
  have cancel (v w : ZMod 4) (h : 3*v=3*w) : v=w := by revert v w; decide
  exact ⟨_,_,_,eq,odd _ xx,cancel _ _ yy,cancel _ _ zz⟩

end OMA.TernaryNeighbor

namespace OMA.TernaryNeighbor

private theorem jacobi_nat_congr {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym a m = jacobiSym b m := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

/-- A reduced class of primes three modulo four and quadratic nonresidues for m. -/
theorem nonresidue_class (m : ℕ) (hm : Squarefree m) (hm1 : m≠1) (h4 : m%4=1) :
    ∃ a : ℕ, a.Coprime (4*m) ∧ a%4=3 ∧ jacobiSym a m= -1 := by
  obtain ⟨r,hr,⟨j,eq⟩⟩ := Nat.exists_prime_and_dvd hm1
  have h0 : 0<m := by omega
  have j0 : j≠0 := by rintro rfl; simp_all
  have rj : r.Coprime j := Nat.coprime_of_squarefree_mul (eq ▸ hm)
  have ro : r≠2 := by rintro rfl; omega
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod r) (by simpa only [ZMod.ringChar_zmod_n] using ro)
  have zz : z ≠ 0 := by rintro rfl; exact hz ⟨0,by simp⟩
  obtain ⟨u,ur,uj⟩ := Nat.chineseRemainder rj z.val 1
  have ucr : u.Coprime r := by
    rw [Nat.Coprime,ur.gcd_eq]
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    exact zz (by rw [← ZMod.natCast_zmod_val z, (ZMod.natCast_eq_zero_iff _ _).mpr h])
  have ucj : u.Coprime j := by change u.gcd j=1; rw [uj.gcd_eq]; simp
  have um : u.Coprime m := eq ▸ Nat.coprime_mul_iff_right.mpr ⟨ucr,ucj⟩
  have jZ : jacobiSym u m = -1 := by
    rw [eq,jacobiSym.mul_right' _ hr.ne_zero j0,jacobi_nat_congr ur,jacobi_nat_congr uj]
    simp only [Nat.cast_one,jacobiSym.one_left,mul_one]
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa using hz
  have m4 : m.Coprime 4 := Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  obtain ⟨a,am,a4⟩ := Nat.chineseRemainder m4 u 3
  refine ⟨a,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,a4, (jacobi_nat_congr am).trans jZ⟩
  · change a.gcd 4=1; rw [a4.gcd_eq]; decide
  · change a.gcd m=1; rw [am.gcd_eq]; exact um

theorem auxiliary_of_AP
    (AP : ∀ (B : ℕ) {q a : ℕ}, q≠0 → a.Coprime q → ∃ p>B, p.Prime ∧ p≡a [MOD q])
    (N : ℕ) (hN : N%8=1) (ns : ¬IsSquare N) :
    ∃ (p : ℕ) (t : ℤ), p.Prime ∧ 2<p ∧ p%4=3 ∧
      (p:ℤ) ∣ t^2+N ∧ ¬(p:ℤ)∣t := by
  obtain ⟨m,s,hs,hm⟩ := Nat.sq_mul_squarefree N
  have m1 : m≠1 := by rintro rfl; apply ns; exact ⟨s,by simpa [pow_two] using hs.symm⟩
  have m4 : m%4=1 := by
    have n4 : N%4=1 := by omega
    rw [← hs,Nat.mul_mod,Nat.pow_mod s] at n4
    have hrs : s%4=0 ∨ s%4=1 ∨ s%4=2 ∨ s%4=3 := by omega
    rcases hrs with h|h|h|h <;> rw [h] at n4 <;> norm_num at n4 <;> omega
  obtain ⟨a,c,h4,J⟩ := nonresidue_class m hm m1 m4
  obtain ⟨p,hpN,hp,pa⟩ := AP N (Nat.mul_ne_zero (by decide) (by omega : m≠0)) c
  have p3 : p%4=3 := ((pa.of_dvd (dvd_mul_right 4 m)) : p≡a [MOD 4]).trans (show a≡3 [MOD 4] from h4)
  have Jpm : jacobiSym p m= -1 := (jacobi_nat_congr (pa.of_dvd (dvd_mul_left m 4))).trans J
  let : Fact p.Prime := ⟨hp⟩
  have Jneg : jacobiSym (-(m:ℤ)) p=1 := by
    rw [← neg_one_mul, jacobiSym.mul_left,jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₄_nat_three_mod_four p3,jacobiSym.quadratic_reciprocity_one_mod_four m4 (Nat.odd_iff.mpr (by omega)),Jpm]
    decide
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one Jneg
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective r
  have hroot : (p:ℤ) ∣ b^2+m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hr ⊢
    linear_combination -hr
  have e : ((s:ℤ)*b)^2+N = (s:ℤ)^2*(b^2+m) := by rw [← hs]; push_cast; ring
  have root : (p:ℤ)∣((s:ℤ)*b)^2+N := e ▸ dvd_mul_of_dvd_right hroot _
  refine ⟨p,(s:ℤ)*b,hp,by omega,p3,root,?_⟩
  intro bad
  have h := dvd_sub root (dvd_pow bad (by decide : 2≠0))
  have div : p ∣ N := by exact_mod_cast (show (p:ℤ) ∣ (N:ℤ) by simpa using h)
  exact hpN.not_ge (Nat.le_of_dvd (by omega) div)

end OMA.TernaryNeighbor

namespace OMA.TernaryNeighbor
theorem auxiliary (N : ℕ) (hN : N%8=1) (ns : ¬IsSquare N) :
    ∃ (p : ℕ) (t : ℤ), p.Prime ∧ 2<p ∧ p%4=3 ∧
      (p:ℤ) ∣ t^2+N ∧ ¬(p:ℤ)∣t :=
  auxiliary_of_AP Nat.forall_exists_prime_gt_and_modEq N hN ns
end OMA.TernaryNeighbor

namespace OMA.TernaryNeighbor

private def T (x y z : ℕ) : Prop := x%2=1 ∧ y%2=0 ∧ z%4=y%4
private instance (x y z : ℕ) : Decidable (T x y z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem T8 : ∀ x y z : Fin 8,
    ((x.val^2+y.val^2+z.val^2)%8=1) →
      T x y z ∨ T y x z ∨ T z y x := by decide +kernel

private theorem ordered (N : ℕ) (hN : N%8=1) (x y z : ℕ) (hn : x^2+y^2+z^2=N) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=N ∧
      ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
      ((Y:ZMod 4)=0 ∨ (Y:ZMod 4)=2) ∧ (Z:ZMod 4)=(Y:ZMod 4) := by
  have eq8 : ((x%8)^2+(y%8)^2+(z%8)^2)%8=1 := by
    rw [←hn] at hN; simpa [Nat.add_mod,Nat.pow_mod] using hN
  have cases := T8 ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩ ⟨z%8,Nat.mod_lt _ (by decide)⟩ eq8
  have produce (X Y Z : ℕ) (norm : X^2+Y^2+Z^2=N) (typ : T (X%8) (Y%8) (Z%8)) :
      ∃ X Y Z : ℤ, X^2+Y^2+Z^2=N ∧
        ((X:ZMod 4)=1 ∨ (X:ZMod 4)=3) ∧
        ((Y:ZMod 4)=0 ∨ (Y:ZMod 4)=2) ∧ (Z:ZMod 4)=(Y:ZMod 4) := by
    obtain ⟨tx,ty,tz⟩ := typ
    refine ⟨X,Y,Z,by exact_mod_cast norm,?_,?_,?_⟩ <;> push_cast
    · have h : X ≡ 1 [MOD 4] ∨ X ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      rcases h with h|h
      · left; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
      · right; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
    · have h : Y ≡ 0 [MOD 4] ∨ Y ≡ 2 [MOD 4] := by unfold Nat.ModEq; omega
      rcases h with h|h
      · left; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
      · right; exact (ZMod.natCast_eq_natCast_iff ..).mpr h
    · apply (ZMod.natCast_eq_natCast_iff ..).mpr
      unfold Nat.ModEq; omega
  rcases cases with H|H|H
  · exact produce _ _ _ hn H
  · exact produce _ _ _ (by linarith only [hn]) H
  · exact produce _ _ _ (by linarith only [hn]) H

private theorem triangular_output (k : ℕ) (e : Fin 2) (X Y Z : ℤ)
    (norm : X^2+Y^2+Z^2=(8*k+1:ℕ)) (xx : (X:ZMod 4)=1 ∨ (X:ZMod 4)=3)
    (yy : (Y:ZMod 4)=2*(e.val:ZMod 4)) (zz : (Z:ZMod 4)=(Y:ZMod 4)) :
    ∃ u v : ℤ, ∃ t : ℕ, 2*(k:ℤ)=2*u^2+2*v^2+(t:ℤ)*(t+1) ∧ (u+v)%2=(e.val:ℤ) := by
  have xodd : X%2=1 := by
    rcases xx with h|h
    · have h1 := (ZMod.intCast_eq_intCast_iff' X 1 4).mp h; omega
    · have h1 := (ZMod.intCast_eq_intCast_iff' X 3 4).mp h; omega
  have ye := (ZMod.intCast_eq_intCast_iff' Y (2*e.val) 4).mp (by push_cast; exact yy)
  have ze := (ZMod.intCast_eq_intCast_iff' Z Y 4).mp zz
  have er : (e.val:ℤ)<2 := by exact_mod_cast e.isLt
  have a : Y+Z=4*((Y+Z)/4) := by omega
  have b : Y-Z=4*((Y-Z)/4) := by omega
  let t:=X.natAbs/2
  have ea := Int.natAbs_eq X
  have xt : X=2*(t:ℤ)+1 ∨ X= -(2*(t:ℤ)+1) := by dsimp [t]; omega
  refine ⟨(Y+Z)/4,(Y-Z)/4,t,?_,by omega⟩
  push_cast at norm
  rcases xt with H|H <;> rw [H] at norm <;>
    nlinarith only [norm,congrArg (fun v : ℤ => v^2) a,congrArg (fun v : ℤ => v^2) b]

theorem both_parities
    (primes : ∀ N : ℕ, N%8=1 → ¬IsSquare N →
      ∃ (p : ℕ) (t : ℤ), p.Prime ∧ 2<p ∧ p%4=3 ∧ (p:ℤ)∣t^2+N ∧ ¬(p:ℤ)∣t)
    (legendre : ∀ N : ℕ, N%8=1 → ∃ x y z : ℕ, x^2+y^2+z^2=N) :
    ∀ k : ℕ, (¬∃ t : ℕ, 2*k=t*(t+1)) → ∀ e : Fin 2,
      ∃ u v : ℤ, ∃ t : ℕ, 2*(k:ℤ)=2*u^2+2*v^2+(t:ℤ)*(t+1) ∧ (u+v)%2=(e.val:ℤ) := by
  intro k ntri e
  let N:=8*k+1
  have mod8 : N%8=1 := by dsimp [N]; omega
  have ns : ¬IsSquare N := by
    rintro ⟨r,hr⟩
    have odd : r%2=1 := by
      have h : N%2=1 := by dsimp [N]; omega
      by_contra! ne
      rw [hr,Nat.mul_mod] at h
      rw [show r%2=0 by omega] at h; contradiction
    obtain ⟨t,ht⟩ : ∃ t, r=2*t+1 := ⟨r/2,by omega⟩
    apply ntri; refine ⟨t,?_⟩; dsimp [N] at hr; rw [ht] at hr; nlinarith only [hr]
  obtain ⟨p,t,hp,gt,p3,root,non⟩ := primes N mod8 ns
  obtain ⟨x,y,z,hn⟩ := legendre N mod8
  obtain ⟨X,Y,Z,E,xx,yy,zz⟩ := ordered N mod8 x y z hn
  have pp : (p:ZMod 4)=3 := (ZMod.natCast_eq_natCast_iff ..).mpr (show p≡3 [MOD 4] from p3)
  have D : (p:ℤ)∣t^2+X^2+Y^2+Z^2 := by rw [show t^2+X^2+Y^2+Z^2=t^2+(X^2+Y^2+Z^2) by ring,E]; exact root
  obtain ⟨U,V,W,G,uu,vv,ww⟩ := parity_switch p hp gt pp t X Y Z D non xx yy zz
  rw [E] at G
  by_cases h : (Y:ZMod 4)=2*(e.val:ZMod 4)
  · exact triangular_output k e X Y Z E xx h zz
  · apply triangular_output k e U V W G uu
    · rw [vv]; revert h; revert yy
      generalize (Y:ZMod 4)=y
      revert y e; decide
    · rw [ww,vv]

end OMA.TernaryNeighbor

theorem OMA.solution : OMA.R_mo_302465_R1_H2_R1_H1_R1.H1 := by
  apply OMA.TernaryNeighbor.both_parities OMA.TernaryNeighbor.auxiliary
  intro n hn
  apply OMAmo302465R1H1Legendre.legendre_three_squares n
  intro a b h
  cases a with
  | zero => simp at h; omega
  | succ a =>
    have hd : 4 ∣ 4^(a+1)*(8*b+7) :=
      dvd_mul_of_dvd_left (dvd_pow_self 4 (Nat.succ_ne_zero a)) _
    rw [←h] at hd
    omega
