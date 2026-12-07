import OMAReductions.R_oeis_a352801_R1

/-!
Five deletions from a prime-power projective-plane order.

This file proves the exact unrestricted and symmetric maximum for every prime
power q at order q²+q−4. It also proves the upper bound for all integer q≥2,
and a symmetric construction for every principal deletion count h≤q+2.

Prior work: LDJAI proved the four-deletion theorem and symmetry at h≤4 in
project PRs 18138 and 40107 (A072567); those cases provide prerequisites here.
LDJAI's November 28 signed research supplement, linked from desk note #81601
and PR 18138 comment 7232925122, also proves five deletions for q≥26.
December 2 notes #924546 and #924791 by radiatus-generis give a further
five-deletion argument for q≥29. Kay's Theorem 1.10 gives the corresponding
unrestricted five-point construction. Earlier numerical tables cover q≤5.
The new range is completed below by rectangular trimming and degree counts.
The formal Singer development below is adapted from Dmitry Golubev's
merged solution in PR 207178, which in turn credits Hayashi.

Adapted from Yusuke Hayashi's accepted Lean proof of Erdős 707's Singer construction:
https://github.com/lefttosolve2/open-math-agents/blob/a6e00f3aba3be87ec81851a27b765ff51f066021/proofs/Erdos707.erdos_707.variants.singer_construction.lean

Take the exponents whose field elements lie in a two-dimensional subspace of the cubic
extension. Intersecting that plane with a nontrivial multiplicative translate gives a
line, which identifies the unique pair for each nonzero difference. The final step
transports the bounded exponents and their difference property to the reduction's `Fin`.
-/

open Module Submodule

private theorem finEquiv_eq_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) i)).symm

private theorem singer_fields : OMA.R_oeis_a352801_R1.H1 := by
  classical
  rintro _ ⟨r, k, hr, hk, rfl⟩
  have : Fact r.Prime := ⟨Nat.prime_iff.2 hr⟩
  let F := GaloisField r k
  let K := FiniteField.Extension F r 3
  have h3 : finrank F K = 3 := FiniteField.finrank_extension F r 3
  have hqcard : Nat.card F = r ^ k := GaloisField.card r k hk.ne'
  set q := r ^ k
  have hq2 : 2 ≤ q := hqcard ▸ Finite.one_lt_card
  set n := q ^ 2 + q + 1
  have hnpos : 0 < n := by positivity
  have : NeZero n := ⟨hnpos.ne'⟩
  have hKunits : Nat.card Kˣ = (q - 1) * n := by
    have hKcard : Nat.card K = q ^ 3 := by rw [← hqcard, ← h3]; exact natCard_eq_pow_finrank
    rw [Nat.card_units, hKcard]
    have h1 : 1 ≤ q ^ 3 := one_le_pow₀ (by omega)
    zify [show 1 ≤ q by omega, h1]; dsimp [n]; ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have hord : orderOf g = (q - 1) * n := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, hKunits]
  let ι : Fˣ →* Kˣ := Units.map (algebraMap F K).toMonoidHom
  have hιinj : Function.Injective ι := fun _ _ h =>
    Units.ext ((algebraMap F K).injective (congrArg Units.val h))
  let H : Subgroup Kˣ := ι.range
  have hH : H = Subgroup.zpowers (g ^ n) := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (hg (ι a))
      have h1 : g ^ (i * (q - 1)) = 1 := by
        rw [pow_mul, hi, ← map_pow, ← hqcard, ← Nat.card_units (α := F),
          orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_natCard (x := a)), map_one]
      have hdvd : n ∣ i := by
        have h2 := orderOf_dvd_of_pow_eq_one h1
        rw [hord, mul_comm i] at h2
        exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
      obtain ⟨m, rfl⟩ := hdvd
      exact ⟨(m : ℤ), by simp [← hi, pow_mul]⟩
    · have hHcard : Nat.card H = Nat.card Fˣ :=
        Nat.card_congr (Equiv.ofInjective ι hιinj).symm
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hnpos.ne' (hord ▸ dvd_mul_left n (q - 1)),
        hord, Nat.mul_div_cancel _ hnpos, hHcard, Nat.card_units, hqcard]
  have hmemH (z : ℤ) : g ^ z ∈ H ↔ (z : ZMod n) = 0 := by
    rw [hH, Subgroup.mem_zpowers_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨m, hm⟩
      have h1 : g ^ (z - (n : ℤ) * m) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_natCast, hm, mul_inv_cancel]
      have h2 : (n : ℤ) ∣ z - (n : ℤ) * m :=
        dvd_trans (by exact_mod_cast dvd_mul_left n (q - 1))
          (hord ▸ orderOf_dvd_iff_zpow_eq_one.2 h1)
      simpa using dvd_add h2 (dvd_mul_right (n : ℤ) m)
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← zpow_natCast, ← zpow_mul]⟩
  let γ (i : ℤ) : K := (g ^ i : Kˣ)
  have hγmul (i j : ℤ) : γ i * γ j = γ (i + j) := by simp only [γ, ← Units.val_mul, zpow_add]
  have hprop (i j : ℤ) (a : F) (ha : γ j = a • γ i) : (j : ZMod n) = (i : ZMod n) := by
    have ha0 : a ≠ 0 := by rintro rfl; simp only [zero_smul] at ha; exact (g ^ j).ne_zero ha
    have hgj : g ^ (j - i) = ι (Units.mk0 a ha0) := Units.ext <| by
      rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val]
      change γ j * (γ i)⁻¹ = _
      rw [ha, Algebra.smul_def, mul_inv_cancel_right₀ (g ^ i).ne_zero]; rfl
    have hz : ((j - i : ℤ) : ZMod n) = 0 := (hmemH _).1 ⟨_, hgj.symm⟩
    push_cast at hz; exact sub_eq_zero.1 hz
  let b := finBasisOfFinrankEq F K h3
  let W : Submodule F K := LinearMap.ker (b.coord 0)
  have hW : finrank F W = 2 := by
    have hsurj : LinearMap.range (b.coord 0) = ⊤ := eq_top_iff.2 fun a _ => ⟨a • b 0, by simp⟩
    have := LinearMap.finrank_range_add_finrank_ker (b.coord 0)
    rw [hsurj, finrank_top, finrank_self, h3] at this
    change finrank F ↥(LinearMap.ker (b.coord 0)) = 2; omega
  have hWc (c : Kˣ) (hc : c ∉ H) :
      finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (c : K))) = 1 := by
    let M := LinearMap.mulLeft F (c : K)
    let E : K ≃ₗ[F] K := LinearEquiv.ofInjectiveEndo M (mul_right_injective₀ c.ne_zero)
    have hcomap : finrank F ↥(W.comap M) = 2 := by
      change finrank F ↥(W.comap (E : K →ₗ[F] K)) = 2
      rw [comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, hW]
    have hge1 : 1 ≤ finrank F ↥(W ⊓ W.comap M) := by
      have h1 := finrank_sup_add_finrank_inf_eq W (W.comap M)
      have h2 : finrank F ↥(W ⊔ W.comap M) ≤ 3 := (finrank_le _).trans_eq h3
      omega
    have hlt : W ⊓ W.comap M < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => ?_
      have hst : ∀ w ∈ W, (c : K) * w ∈ W := fun w hw => by
        rw [← heq] at hw; exact (mem_inf.1 hw).2
      obtain ⟨⟨w, hwW⟩, hw0⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank F W)
      have hdeg : (minpoly F (c : K)).natDegree = 3 := by
        have hdvd : (minpoly F (c : K)).natDegree ∣ 3 := by
          have := minpoly.degree_dvd (IsIntegral.of_finite F (c : K)); rwa [h3] at this
        rcases (Nat.dvd_prime Nat.prime_three).1 hdvd with h1 | h3'
        · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
          exact absurd ⟨Units.mk0 a (by rintro rfl; exact c.ne_zero (by simpa using ha.symm)),
            Units.ext ha⟩ hc
        · exact h3'
      have hli : LinearIndependent F fun i : Fin 3 => (c : K) ^ (i : ℕ) * w :=
        (hdeg ▸ linearIndependent_pow (K := F) (c : K)).map' (LinearMap.mulRight F w)
          (LinearMap.ker_eq_bot.2 (mul_left_injective₀ fun h => hw0 (Subtype.ext h)))
      have hspan : span F (Set.range fun i : Fin 3 => (c : K) ^ (i : ℕ) * w) ≤ W :=
        span_le.2 (by
          rintro _ ⟨i, rfl⟩
          fin_cases i
          · simpa using hwW
          · simpa using hst _ hwW
          · simpa [sq, mul_assoc] using hst _ (hst _ hwW))
      have hle := finrank_mono hspan
      rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hle; omega
    have := finrank_lt_finrank_of_lt hlt
    change finrank F ↥(W ⊓ W.comap M) = 1; omega
  have hWmod (i j : ℤ) (h : (j : ZMod n) = (i : ZMod n)) (hi : γ i ∈ W) : γ j ∈ W := by
    obtain ⟨a, ha⟩ := (hmemH (j - i)).2 (by push_cast; exact sub_eq_zero.2 h)
    have h1 : γ j = (a : F) • γ i := by
      rw [Algebra.smul_def]; change γ j = ((ι a : Kˣ) : K) * γ i
      rw [ha, hγmul, sub_add_cancel]
    rw [h1]; exact W.smul_mem a hi
  have hcastNat (a b : ℕ) (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
    have := (ZMod.natCast_eq_natCast_iff' a b n).1 h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  let B : Set ℕ := {i : ℕ | i < n ∧ γ i ∈ W}
  have hpds : B.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x | x ≠ 0} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨⟨han, _⟩, ⟨hbn, _⟩, hne⟩
      exact fun h => hne (hcastNat a b han hbn (sub_eq_zero.1 h))
    · rintro ⟨a, b⟩ ⟨⟨han, haW⟩, ⟨hbn, hbW⟩, hne⟩ ⟨a', b'⟩ ⟨⟨han', haW'⟩, ⟨hbn', hbW'⟩, _⟩ heq
      have heq' : (a : ZMod n) - (b : ZMod n) = (a' : ZMod n) - (b' : ZMod n) := heq
      have hc : g ^ ((a : ℤ) - b) ∉ H := by
        rw [hmemH]; push_cast; exact fun h => hne (hcastNat a b han hbn (sub_eq_zero.1 h))
      obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (hWc _ hc).le
      have hmem (x y : ℕ) (hxW : γ x ∈ W) (hyW : γ y ∈ W)
          (hd : (x : ZMod n) - (y : ZMod n) = (a : ZMod n) - (b : ZMod n)) :
          γ y ∈ W ⊓ W.comap (LinearMap.mulLeft F (γ ((a : ℤ) - b))) := by
        refine ⟨hyW, ?_⟩
        change γ ((a : ℤ) - b) * γ y ∈ W
        rw [hγmul]
        exact hWmod x _ (by push_cast; linear_combination -hd) hxW
      obtain ⟨t, ht⟩ := hv ⟨_, hmem a b haW hbW rfl⟩
      obtain ⟨t', ht'⟩ := hv ⟨_, hmem a' b' haW' hbW' heq'.symm⟩
      have ht0 : t ≠ 0 := by
        rintro rfl; exact (g ^ (b : ℤ)).ne_zero (by simpa [γ] using (congrArg Subtype.val ht).symm)
      have hrel : γ b' = (t' * t⁻¹) • γ b := by
        have e1 : t • (v : K) = γ b := congrArg Subtype.val ht
        have e2 : t' • (v : K) = γ b' := congrArg Subtype.val ht'
        rw [← e1, ← e2, smul_smul, inv_mul_cancel_right₀ ht0]
      have hbb : b' = b := hcastNat b' b hbn' hbn (by exact_mod_cast hprop b b' _ hrel)
      subst hbb
      have haa : a = a' := hcastNat a a' han han' (by linear_combination heq')
      subst haa; rfl
    · intro x hx
      have hc : g ^ (x.val : ℤ) ∉ H := by
        rw [hmemH]; simpa [ZMod.natCast_zmod_val] using hx
      have hpos : 0 < finrank F ↥(W ⊓ W.comap (LinearMap.mulLeft F (γ x.val))) := by
        rw [hWc _ hc]; omega
      obtain ⟨⟨y, hyW, hcyW⟩, hy0⟩ := finrank_pos_iff_exists_ne_zero.1 hpos
      obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1
        (hg (Units.mk0 y fun h => hy0 (Subtype.ext h)))
      have hjy : γ j = y := by simp only [γ, zpow_natCast, hj]; rfl
      have hcy' : γ ((x.val + j : ℕ) : ℤ) ∈ W := by rw [Nat.cast_add, ← hγmul, hjy]; exact hcyW
      have hdiff : (((x.val + j) % n : ℕ) : ZMod n) - ((j % n : ℕ) : ZMod n) = x := by
        rw [ZMod.natCast_mod, ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      exact ⟨((x.val + j) % n, j % n),
        ⟨⟨Nat.mod_lt _ hnpos, hWmod (x.val + j : ℕ) _ (by push_cast; simp) hcy'⟩,
         ⟨Nat.mod_lt _ hnpos, hWmod (j : ℕ) _ (by push_cast; simp) (hjy ▸ hyW)⟩,
         fun h => hx (by dsimp only at h; rw [← hdiff, h, sub_self])⟩, hdiff⟩
  have hfin : B.Finite := (Set.finite_Iio n).subset fun _ h => h.1
  let Bf := hfin.toFinset
  have hBf : (Bf : Set ℕ) = B := hfin.coe_toFinset
  have h1 := hpds.injOn.ncard_image
  rw [hpds.image_eq, show {x : ZMod n | x ≠ 0} = ({0} : Set (ZMod n))ᶜ by ext; simp,
    Set.ncard_compl, Set.ncard_singleton, Nat.card_zmod, ← hBf, ← Finset.coe_offDiag,
    Set.ncard_coe_finset, Finset.offDiag_card] at h1
  have h2 : (Bf.card : ℤ) * Bf.card = q ^ 2 + q + Bf.card := by
    have := Nat.le_mul_self Bf.card; exact_mod_cast (by omega : Bf.card * Bf.card = q ^ 2 + q + Bf.card)
  have h3' : ((Bf.card : ℤ) - (q + 1)) * (Bf.card + q) = 0 := by linear_combination h2
  have hcard : Bf.card = q + 1 := by
    rcases mul_eq_zero.1 h3' with h | h <;> omega
  have hn : n = q * (q + 1) + 1 := by dsimp [n]; ring
  rw [← hn]
  let D : Finset (Fin n) := Finset.univ.filter fun i => i.val ∈ B
  have hD (i : Fin n) : i ∈ D ↔ i.val ∈ B := by simp [D]
  refine ⟨D, ?_, ?_⟩
  · rw [← hcard]
    apply Finset.card_bij (fun i : Fin n => fun _ => i.val)
    · intro i hi
      simpa [Bf] using (hD i).mp hi
    · intro i _ j _ eq
      exact Fin.ext eq
    · intro i hi
      have hi' : i ∈ B := by simpa [Bf] using hi
      exact ⟨⟨i, hi'.1⟩, (hD _).mpr hi', rfl⟩
  · intro a ha b hb c hc d hd hab heq
    have hz : (a.val : ZMod n) - b.val = (c.val : ZMod n) - d.val := by
      have h := congrArg (ZMod.finEquiv n) heq
      rw [map_sub, map_sub] at h
      simpa only [finEquiv_eq_natCast] using h
    have hcd : c ≠ d := by
      rintro rfl
      exact hab (Fin.ext (hcastNat a.val b.val a.isLt b.isLt
        (sub_eq_zero.mp (hz.trans (sub_self _)))))
    have hp := hpds.injOn
      (show (a.val, b.val) ∈ B.offDiag from ⟨(hD a).mp ha, (hD b).mp hb, fun h => hab (Fin.ext h)⟩)
      (show (c.val, d.val) ∈ B.offDiag from ⟨(hD c).mp hc, (hD d).mp hd, fun h => hcd (Fin.ext h)⟩)
      hz
    exact Fin.ext (congrArg Prod.fst hp)

namespace OMA.PuncturedPolarity
open Finset

private theorem tangent (d q : ℕ) : 2*q*d ≤ d*d-d+q*(q+1) := by
  by_cases hd : d = 0
  · simp [hd]
  have h : d ≤ d*d := by nlinarith
  have he := Nat.sub_add_cancel h
  by_cases hq : d ≤ q
  · nlinarith [Nat.sub_add_cancel hq, Nat.zero_le ((q-d)*(q-d+1))]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show q+1≤d by omega)
    subst d
    nlinarith [Nat.zero_le (k*k)]

/-- Path-counting bound for any chosen group of rows of a rectangle-free matrix. -/
theorem rectangular_bound {n : ℕ} (A : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) (t : ℕ) :
    2*t*(∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card) ≤
      A.card*A.card-A.card + n*(t*(t+1)) := by
  classical
  let C := fun j : Fin n => A.filter (fun i => (i,j)∈S)
  have paths : (∑ j : Fin n, (C j).offDiag.card) ≤ A.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      have h := mem_offDiag.mp hx
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hj ⟨l,a,b⟩ hl he
      change (i,k)=(a,b) at he
      cases he
      have u := mem_offDiag.mp (mem_sigma.mp hj).2
      have v := mem_offDiag.mp (mem_sigma.mp hl).2
      have jl : j=l := by
        by_contra hh
        exact hs i k j l u.2.2 hh ⟨(mem_filter.mp u.1).2,(mem_filter.mp v.1).2,
              (mem_filter.mp u.2.1).2,(mem_filter.mp v.2.1).2⟩
      subst l
      rfl
  have total : (∑ j : Fin n,(C j).card) =
      ∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card := by
    have hh (U : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] : (U.filter f).card = ∑ a ∈ U, if f a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f U)
    simp only [C,hh]
    rw [sum_comm]
  have ht := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => tangent (C j).card t)
  simp only [offDiag_card] at paths
  simp only [← mul_sum, total,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  nlinarith only [paths,ht]

/-- If every selection of m rows has fewer than (q+1)m entries, control the entire matrix. -/
theorem from_restrictions {n m q : ℕ} (d : Fin n → ℕ) (hm : m≤n)
    (h : ∀ A : Finset (Fin n), A.card=m → ∑ i ∈ A, d i < (q+1)*m) :
    (∑ i,d i) < q*n+m := by
  classical
  let H := univ.filter (fun i => q < d i)
  have Hsmall : H.card < m := by
    by_contra! big
    obtain ⟨A,sub,card⟩ := exists_subset_card_eq big
    have sum := sum_le_sum (s:=A) (fun i hi => show q+1≤d i from (mem_filter.mp (sub hi)).2)
    have contra := h A card
    simp only [sum_const,smul_eq_mul,card] at sum
    nlinarith
  obtain ⟨A,Hsub,_,card⟩ := exists_subsuperset_card_eq (s:=H) (t:=univ) (subset_univ H) Hsmall.le
    (by simpa using hm)
  have upper := h A card
  have rest := sum_le_sum (s:=univ\A) (fun i hi => show d i ≤ q by
    by_contra! big
    exact (mem_sdiff.mp hi).2 (Hsub (mem_filter.mpr ⟨mem_univ _,big⟩)))
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,card] at rest
  have glue := sum_sdiff (subset_univ A) (f:=d)
  have he : (n-m)*q+m*q=n*q := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  nlinarith

theorem upper_one (q n : ℕ) (hq : 2≤q) (hn : n = q*(q+1)) (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin n, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) ≤ q^3+2*q^2 := by
  let m := q*q+1
  have hm : m≤n := by dsimp [m];rw [hn]; nlinarith
  have H := from_restrictions (q:=q) (fun i => ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) hm
  have bound : ∀ A : Finset (Fin n), A.card=m →
      (∑ i ∈ A, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) < (q+1)*m := by
    intro A hA
    have z := rectangular_bound A S hs q
    rw [hA] at z
    by_contra! neg
    have hmul := Nat.mul_le_mul_left (2*q) neg
    dsimp [m] at z hmul
    conv at z => rhs;rw [hn]
    have hsub : q*q+1 ≤ (q*q+1)*(q*q+1) := by nlinarith
    nlinarith [Nat.sub_add_cancel hsub]
  have h := H bound
  dsimp [m] at h
  conv at h => rhs;rw [hn]
  nlinarith

/-- A single path-counting inequality suffices for the sharp degree upper bound. -/
theorem restriction_test (n m q t : ℕ) (hm : m≤n)
    (crit : m*m-m + n*(t*(t+1)) < 2*t*((q+1)*m))
    (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin n, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) < q*n+m := by
  apply from_restrictions _ hm
  intro A card
  have z := rectangular_bound A S hs t
  rw [card] at z
  by_contra! h
  exact crit.not_ge ((Nat.mul_le_mul_left (2*t) h).trans z)

theorem upper_two (q n : ℕ) (hq : 2≤q) (hn : n+1=q*(q+1)) (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin n, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) + 2*q ≤ q^3+2*q^2 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hN : n=r*r+5*r+5 := by nlinarith
  let m := r*r+3*r+3
  have h := restriction_test n m (2+r) (r+1) (by dsimp [m]; omega)
    (by dsimp [m];rw [hN];have h0 : r*r+3*r+3 ≤ (r*r+3*r+3)*(r*r+3*r+3) := by nlinarith
        nlinarith [Nat.sub_add_cancel h0]) S hs
  dsimp [m] at h
  conv at h => rhs;rw [hN]
  nlinarith

theorem upper_three (q n : ℕ) (hq : 4≤q) (hn : n+2=q*(q+1)) (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin n, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) + 4*q ≤ q^3+2*q^2+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hN : n=r*r+9*r+18 := by nlinarith
  let m := r*r+6*r+10
  have h := restriction_test n m (4+r) (r+2) (by dsimp [m]; omega)
    (by dsimp [m];rw [hN];have h0 : r*r+6*r+10 ≤ (r*r+6*r+10)*(r*r+6*r+10) := by nlinarith
        nlinarith [Nat.sub_add_cancel h0]) S hs
  dsimp [m] at h
  conv at h => rhs;rw [hN]
  nlinarith

theorem from_restrictions_capped {n m q b : ℕ} (d : Fin n → ℕ) (hm : m≤n)
    (hb : b<(q+1)*m)
    (h : ∀ A : Finset (Fin n), A.card=m → ∑ i ∈ A, d i ≤ b) :
    (∑ i,d i) ≤ (n-m)*q+b := by
  classical
  let H := univ.filter (fun i => q < d i)
  have Hsmall : H.card < m := by
    by_contra! big
    obtain ⟨A,sub,card⟩ := exists_subset_card_eq big
    have sum := sum_le_sum (s:=A) (fun i hi => show q+1≤d i from (mem_filter.mp (sub hi)).2)
    have contra := h A card
    simp only [sum_const,smul_eq_mul,card] at sum
    nlinarith
  obtain ⟨A,Hsub,_,card⟩ := exists_subsuperset_card_eq (s:=H) (t:=univ) (subset_univ H) Hsmall.le
    (by simpa using hm)
  have upper := h A card
  have rest := sum_le_sum (s:=univ\A) (fun i hi => show d i ≤ q by
    by_contra! big
    exact (mem_sdiff.mp hi).2 (Hsub (mem_filter.mpr ⟨mem_univ _,big⟩)))
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,card] at rest
  have glue := sum_sdiff (subset_univ A) (f:=d)
  have he : (n-m)*q+m*q=n*q := by rw [← Nat.add_mul,Nat.sub_add_cancel hm]
  nlinarith

theorem upper_ten (S : Finset (Fin 10 × Fin 10))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin 10, ((univ : Finset (Fin 10)).filter fun j => (i,j)∈S).card) ≤ 34 := by
  apply from_restrictions_capped (n:=10) (q:=3) (m:=6) (b:=22) _ (by decide) (by decide)
  intro A size
  have h := rectangular_bound A S hs 2
  rw [size] at h
  omega

theorem upper_four (q n : ℕ) (hq : 10≤q) (hn : n+3=q*(q+1)) (S : Finset (Fin n × Fin n))
    (hs : ∀ i k j l, i≠k → j≠l → ¬((i,j)∈S ∧ (i,l)∈S ∧ (k,j)∈S ∧ (k,l)∈S)) :
    (∑ i : Fin n, ((univ : Finset (Fin n)).filter fun j => (i,j)∈S).card) + 6*q ≤ q^3+2*q^2+3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hN : n=r*r+21*r+107 := by nlinarith
  let m := r*r+17*r+74
  have h := restriction_test n m (10+r) (r+7) (by dsimp [m]; omega)
    (by dsimp [m];rw [hN];have h0 : r*r+17*r+74 ≤ (r*r+17*r+74)*(r*r+17*r+74) := by nlinarith
        nlinarith [Nat.sub_add_cancel h0]) S hs
  dsimp [m] at h
  conv at h => rhs;rw [hN]
  nlinarith

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset

/-- Removing the same indices on both sides of a regular symmetric matrix counts the
deleted internal entries just once. -/
theorem remove_indices {N n d : ℕ} (U : Finset (Fin N)) (hn : U.card+n=N)
    (G : Fin N → Fin N → Prop) [DecidableRel G]
    (sym : ∀ i j, G i j ↔ G j i)
    (row : ∀ i, ∑ j, (if G i j then 1 else 0 : ℕ) = d)
    (free : ∀ i k j l, i≠k → j≠l → ¬(G i j ∧ G i l ∧ G k j ∧ G k l)) :
    ∃ T : Finset (Fin n × Fin n), (∀ i j, (i,j)∈T ↔ (j,i)∈T) ∧
      (∀ i k j l, i≠k → j≠l → ¬((i,j)∈T ∧ (i,l)∈T ∧ (k,j)∈T ∧ (k,l)∈T)) ∧
      T.card + 2*U.card*d = N*d + ∑ i ∈ U, ∑ j ∈ U, (if G i j then 1 else 0 : ℕ) := by
  classical
  let C := Uᶜ
  let w := fun i j => (if G i j then 1 else 0 : ℕ)
  have cw : C.card=n := by dsimp [C];rw [card_compl,Fintype.card_fin];omega
  let e : Fin n ≃ ↥C := (Fintype.equivFinOfCardEq (show Fintype.card ↥C=n by simpa using cw)).symm
  let T := univ.filter fun z : Fin n × Fin n => G (e z.1) (e z.2)
  have transfer (f : Fin N → ℕ) : (∑ i : Fin n, f (e i)) = ∑ i ∈ C, f i := by
    calc ∑ i : Fin n, f (e i) = ∑ i : ↥C, f i := Fintype.sum_equiv e _ _ (fun _ => rfl)
         _ = _ := Finset.sum_attach C f
  have wt : T.card = ∑ i ∈ C, ∑ j ∈ C,w i j := by
    calc T.card = ∑ z : Fin n × Fin n, w (e z.1) (e z.2) := by simp [T,w]
         _ = ∑ i : Fin n, ∑ j : Fin n,w (e i) (e j) := Fintype.sum_prod_type ..
         _ = _ := by simp_rw [transfer]; exact transfer (fun i => ∑ j ∈ C,w i j)
  have part (f : Fin N → ℕ) : (∑ i ∈ U,f i)+(∑ i ∈ C,f i)=∑ i,f i := sum_add_sum_compl U f
  have split (A : Finset (Fin N)) :
      (∑ i ∈ A, ∑ j ∈ U,w i j) + (∑ i ∈ A, ∑ j ∈ C,w i j)=A.card*d := by
    rw [←sum_add_distrib]
    simp_rw [part]
    have hr (i : Fin N) : ∑ j,w i j=d := row i
    simp [hr]
  have cross : (∑ i ∈ U, ∑ j ∈ C, w i j) = ∑ j ∈ C, ∑ i ∈ U,w j i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    simp [w,sym i j]
  refine ⟨T,fun i j => ?_,?_,?_⟩
  · simpa [T] using sym (e i) (e j)
  · intro i k j l hik hjl h
    simp only [T,mem_filter,mem_univ,true_and] at h
    apply free (e i) (e k) (e j) (e l) (fun h => hik (e.injective (Subtype.ext h)))
      (fun h => hjl (e.injective (Subtype.ext h))) h
  · have u := split U
    have c := split C
    rw [←cross,←wt,cw] at c
    have h := congrArg (fun k => k*d) hn
    rw [Nat.add_mul] at h
    change T.card + 2*U.card*d = N*d + ∑ i ∈ U, ∑ j ∈ U, w i j
    nlinarith only [u,c,h]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset

/-- The symmetric incidence relation from a translated Singer set has an absolute
point. The exact number of distinct nonzero differences gives a common neighbor
for every pair of distinct vertices. -/
theorem singer_graph (q : ℕ) (hp : IsPrimePow q) :
    ∃ T : Finset (Fin (q*(q+1)+1) × Fin (q*(q+1)+1)),
    (∀ i j, (i,j)∈T ↔ (j,i)∈T) ∧
    (∀ i k j l, i≠k → j≠l → ¬((i,j)∈T ∧ (i,l)∈T ∧ (k,j)∈T ∧ (k,l)∈T)) ∧
    (∀ i, ((univ : Finset (Fin (q*(q+1)+1))).filter fun j => (i,j)∈T).card=q+1) ∧
    (∀ i j, i≠j → ∃ k, (i,k)∈T ∧ (j,k)∈T) ∧ ∃ a, (a,a)∈T := by
  classical
  obtain ⟨D,hsize,hD⟩ := singer_fields q hp
  let N := q*(q+1)+1
  have : NeZero N := ⟨by dsimp [N];omega⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show D.card>0 by omega)
  let T := (univ : Finset (Fin N × Fin N)).filter (fun z => a+z.1+z.2∈D)
  have diff (u : Fin N) (hu : u≠0) : ∃ b∈D, ∃ c∈D, b-c=u := by
    let f := fun z : Fin N × Fin N => z.1-z.2
    have sub : D.offDiag.image f ⊆ univ.erase 0 := by
      intro x hx
      obtain ⟨⟨b,c⟩,hb,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp hb).2.2,mem_univ _⟩
    have inj : Set.InjOn f D.offDiag := by
      rintro ⟨b,c⟩ hb ⟨i,j⟩ hi he
      have h := mem_offDiag.mp hb
      have h' := mem_offDiag.mp hi
      change b-c=i-j at he
      have bi := hD _ h.1 _ h.2.1 _ h'.1 _ h'.2.1 h.2.2 he
      change b=i at bi
      subst i
      have cj : c=j := sub_right_inj.mp he
      subst j
      rfl
    have cards : (univ.erase (0 : Fin N)).card ≤ (D.offDiag.image f).card := by
      rw [card_image_of_injOn inj,offDiag_card,hsize,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      dsimp [N]
      have h : q+1 ≤ (q+1)*(q+1) := by nlinarith
      nlinarith [Nat.sub_add_cancel h]
    have eq := eq_of_subset_of_card_le sub cards
    have mem : u∈D.offDiag.image f := by rw [eq];exact mem_erase.mpr ⟨hu,mem_univ _⟩
    obtain ⟨⟨b,c⟩,h,he⟩ := mem_image.mp mem
    exact ⟨b,(mem_offDiag.mp h).1,c,(mem_offDiag.mp h).2.1,he⟩
  refine ⟨T,?_,?_,?_,?_,0,?_⟩
  · intro i j
    simp [T,add_right_comm]
  · intro i k j l hik hjl H
    simp only [T,mem_filter,mem_univ,true_and] at H
    have h := hD _ H.1 _ H.2.1 _ H.2.2.1 _ H.2.2.2
      (fun e => hjl (add_left_cancel e)) (by abel)
    exact hik (add_left_cancel (add_right_cancel h))
  · intro i
    refine Eq.trans ?_ hsize
    apply card_bij (fun j _ => a+i+j)
    · simp [T]
    · intro j _ l _ h; exact add_left_cancel h
    · intro b hb
      refine ⟨b-(a+i),?_,by abel⟩
      simp [T,add_sub_cancel,hb]
  · intro i j hij
    obtain ⟨b,hb,c,hc,bc⟩ := diff (i-j) (sub_ne_zero.mpr hij)
    refine ⟨b-(a+i),?_,?_⟩
    · simp [T,add_sub_cancel,hb]
    · have h : a+j+(b-(a+i))=c := calc
        _ = (b+j)-i := by abel
        _ = (i+c)-i := by rw [sub_eq_sub_iff_add_eq_add.mp bc]
        _ = c := by abel
      simp [T,h,hc]
  · simp [T,ha]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset

/-- An involution on a finite set with a fixed point has an invariant subset of every size. -/
theorem invariant_subsets {α : Type*} [DecidableEq α] (f : α → α) (a : α) (hfa : f a = a)
    (S : Finset α) (ha : a ∈ S) (closed : ∀ x ∈ S, f x ∈ S)
    (inv : ∀ x ∈ S, f (f x) = x) (k : ℕ) (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ x ∈ T, f x ∈ T := by
  generalize hn : S.card = n at *
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases full : k = n
    · exact ⟨S,Subset.rfl,hn.trans full.symm,closed⟩
    by_cases oneLess : k+1=n
    · refine ⟨S.erase a, erase_subset _ _, by rw [card_erase_of_mem ha]; omega,?_⟩
      intro x hx
      obtain ⟨hxa,hxs⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun he => hxa (by simpa [he,hfa] using (inv x hxs).symm),closed x hxs⟩
    by_cases fixed : ∀ x ∈ S, f x=x
    · obtain ⟨T,ht,hk'⟩ := exists_subset_card_eq (show k≤S.card by omega)
      exact ⟨T,ht,hk',fun x hx => by rwa [fixed x (ht hx)]⟩
    push Not at fixed
    obtain ⟨x,hx,hfx⟩ := fixed
    let B := (S.erase x).erase (f x)
    have hxs := closed x hx
    have hf2 := inv x hx
    have hfmem : f x ∈ S.erase x := mem_erase.mpr ⟨hfx,hxs⟩
    have hcard : B.card = n-2 := by
      simp only [B,card_erase_of_mem hfmem,card_erase_of_mem hx,hn]
      omega
    have hsub : B ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have ax : a ≠ x := fun he => hfx (he ▸ hfa)
    have af : a ≠ f x := fun he => ax (by rw [← hf2,← he,hfa])
    have haB : a ∈ B := mem_erase.mpr ⟨af,mem_erase.mpr ⟨ax,ha⟩⟩
    have hclosed (y : α) (hy : y∈B) : f y∈B := by
      obtain ⟨hyf,hy0⟩ := mem_erase.mp hy
      obtain ⟨hyx,hys⟩ := mem_erase.mp hy0
      have hfy := inv y hys
      exact mem_erase.mpr ⟨fun e => hyx (by rw [← hfy,e,hf2]),
        mem_erase.mpr ⟨fun e => hyf (by rw [← hfy,e]),closed y hys⟩⟩
    obtain ⟨T,hTB,hTk,hTc⟩ := ih (n-2) (by omega) B haB hclosed
      (fun y hy => inv y (hsub hy)) hcard (by omega)
    exact ⟨T,hTB.trans hsub,hTk,hTc⟩

/-- The induced graph on the neighbors of a nonloop center is a disjoint union of loops and
edges. A fixed neighbor allows all sizes to be extracted. -/
theorem all_selectors {N q : ℕ} (hq : 1 ≤ q) (G : Fin N → Fin N → Prop) [DecidableRel G]
    (sym : ∀ i j, G i j ↔ G j i)
    (free : ∀ i k j l, i≠k → j≠l → ¬(G i j ∧ G i l ∧ G k j ∧ G k l))
    (regular : ∀ i, (univ.filter (fun j => G i j)).card = q+1)
    (common : ∀ i j, i≠j → ∃ k, G i k ∧ G j k)
    (absolute : ∃ a, G a a) (k : ℕ) (hk : k≤q+1) :
    ∃ U : Finset (Fin N), U.card=k+1 ∧ (∑ i ∈ U, ∑ j ∈ U, if G i j then 1 else 0 : ℕ)=3*k := by
  classical
  obtain ⟨a,haa⟩ := absolute
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}: Finset (Fin N)).card < (univ.filter (G a)).card by rw [regular]; simp; omega)
  have habG := (mem_filter.mp hb).2
  have hbaG := (sym a b).mp habG
  have hba' : b≠a := by simpa using hba
  have hbb : ¬ G b b := fun h => free b a b a hba' hba' ⟨h,hbaG,habG,haa⟩
  let S := univ.filter (G b)
  have mem (x) : x ∈ S ↔ G b x := by simp [S]
  have pick (x) (hx : x ∈ S) : ∃ j, G b j ∧ G x j :=
    common b x (fun e => hbb (e ▸ (mem x).mp hx))
  let f := fun x => if h : x∈S then Classical.choose (pick x h) else x
  have mate {x} (hx : x∈S) : G b (f x) ∧ G x (f x) := by
    simpa only [f,dif_pos hx] using Classical.choose_spec (pick x hx)
  have unique {x j} (hx : x∈S) (hj : G b j) (ht : G x j) : j=f x := by
    by_contra h
    have bx : b≠x := fun e => hbb (e ▸ (mem x).mp hx)
    exact free b x j (f x) bx h ⟨hj,(mate hx).1,ht,(mate hx).2⟩
  have closed (x) (hx : x∈S) : f x∈S := (mem _).mpr (mate hx).1
  have inv (x) (hx : x ∈ S) : f (f x)=x :=
    (unique (closed x hx) ((mem x).mp hx) ((sym x (f x)).mp (mate hx).2)).symm
  obtain ⟨T,hTS,hT,hcl⟩ := invariant_subsets f a
    (unique ((mem a).mpr hbaG) hbaG haa).symm S ((mem a).mpr hbaG) closed inv k
    (by simpa only [S,regular] using hk)
  have hbt : b∉T := fun h => hbb ((mem b).mp (hTS h))
  have row (x) (hx : x∈T) : (∑ j ∈ T, if G x j then 1 else 0 : ℕ)=1 := by
    rw [sum_boole]
    have he : T.filter (G x) = {f x} := by
      ext j
      simp only [mem_filter,mem_singleton]
      exact ⟨fun hj => unique (hTS hx) ((mem j).mp (hTS hj.1)) hj.2,
        fun hj => hj ▸ ⟨hcl x hx,(mate (hTS hx)).2⟩⟩
    simp [he]
  have center : (∑ j ∈ T, if G b j then 1 else 0 : ℕ)=k := by
    rw [sum_boole,filter_eq_self.mpr (fun j hj => (mem j).mp (hTS hj)),hT]
    rfl
  refine ⟨insert b T, by simp [hbt,hT],?_⟩
  rw [sum_insert hbt,sum_insert hbt,if_neg hbb,zero_add,center]
  have leaf (x) (hx : x∈T) : (∑ j ∈ insert b T, if G x j then 1 else 0 : ℕ) = 2 := by
    rw [sum_insert hbt,if_pos ((sym b x).mp ((mem x).mp (hTS hx))),row x hx]
  rw [sum_congr rfl leaf]
  simp [hT]; omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- A column and its incident rows reach disjoint sets of other columns. -/
theorem column_neighborhood {n q : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (hq : 1≤q)
    (hmin : ∀ i : Fin n, q≤(univ.filter fun j => (i,j)∈S).card) (j : Fin n) :
    (q-1)*(univ.filter fun i => (i,j)∈S).card +
    ((univ.filter fun i => (i,j)∈S).filter fun i =>
      q<(univ.filter fun l => (i,l)∈S).card).card ≤ n-1 := by
  classical
  let C := univ.filter (fun i => (i,j)∈S)
  let R := fun i : Fin n => univ.filter fun l : Fin n => (i,l)∈S
  have hj (i) (hi : i∈C) : j∈R i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound : (∑ i ∈ C,((R i).erase j).card) ≤ (univ.erase j).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have h := mem_erase.mp (mem_sigma.mp hp).2
      exact mem_erase.mpr ⟨h.1, mem_univ _⟩
    · rintro ⟨i,l⟩ hi ⟨k,v⟩ hk he
      change l=v at he
      subst v
      have u := mem_sigma.mp hi
      have w := mem_sigma.mp hk
      have lrow := mem_erase.mp u.2
      have lrow' := mem_erase.mp w.2
      have ik : i=k := by
        by_contra h
        exact hs i k l j h lrow.1 ⟨(mem_filter.mp lrow.2).2,(mem_filter.mp u.1).2,
          (mem_filter.mp lrow'.2).2,(mem_filter.mp w.1).2⟩
      subst k
      rfl
  have lo := sum_le_sum (s:=C) (fun i hi => show q-1+(if q<(R i).card then 1 else 0) ≤ ((R i).erase j).card by
    rw [card_erase_of_mem (hj i hi)]
    have h : q≤(R i).card := hmin i
    split <;> omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole] at lo
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  simpa only [C,R,Nat.mul_comm,Nat.cast_id] using lo.trans bound

/-- Improve the tangent bound by two at each column with selected degree at most t. -/
theorem capped_columns {n t : ℕ} (A B : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (cap : ∀ j ∈ B, (A.filter fun i => (i,j)∈S).card ≤ t) :
    2*(t+1)*(∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card) + 2*B.card ≤
      A.card*A.card-A.card+n*((t+1)*(t+2)) := by
  classical
  let C := fun j : Fin n => A.filter (fun i => (i,j)∈S)
  have paths : (∑ j : Fin n, (C j).offDiag.card) ≤ A.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      have h := mem_offDiag.mp hx
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hj ⟨l,a,b⟩ hl he
      change (i,k)=(a,b) at he
      cases he
      have u := mem_offDiag.mp (mem_sigma.mp hj).2
      have v := mem_offDiag.mp (mem_sigma.mp hl).2
      have jl : j=l := by
        by_contra hh
        exact hs i k j l u.2.2 hh ⟨(mem_filter.mp u.1).2,(mem_filter.mp v.1).2,
              (mem_filter.mp u.2.1).2,(mem_filter.mp v.2.1).2⟩
      subst l
      rfl
  have total : (∑ j : Fin n,(C j).card) =
      ∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card := by
    have hh (U : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] :
        (U.filter f).card = ∑ a ∈ U, if f a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f U)
    simp only [C,hh]
    rw [sum_comm]
  have tg (j : Fin n) : 2*(t+1)*(C j).card + 2*(if j∈B then 1 else 0) ≤
      (C j).card*(C j).card-(C j).card+(t+1)*(t+2) := by
    let d := (C j).card
    change 2*(t+1)*d+2*(if j∈B then 1 else 0) ≤ d*d-d+(t+1)*(t+2)
    have sub : d≤d*d := Nat.le_mul_self _
    have cancel := Nat.sub_add_cancel sub
    by_cases b : j∈B
    · rw [if_pos b]
      obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show d≤t from cap j b)
      subst t
      nlinarith [Nat.zero_le (r*r)]
    · rw [if_neg b]
      by_cases h : d≤t+1
      · obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le h
        nlinarith [congrArg (fun x => x*(t+2)) rr,congrArg (fun x => x*d) rr,congrArg (fun x => x*r) rr]
      · obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show t+2≤d by omega)
        rw [rr] at cancel ⊢
        nlinarith [Nat.zero_le (r*r)]
  have ht := sum_le_sum (s:=univ) (fun j _ => tg j)
  simp only [offDiag_card] at paths
  simp only [sum_add_distrib,←mul_sum,total,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  nlinarith only [paths,ht]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- At the proposed exceptional weight, the largest m and m+1 row subsets are capped. -/
theorem four_caps {q n m : ℕ} (hq : 10≤q) (hn : n+3=q*(q+1))
    (hm : m+3*q=q*q+3) (S : Finset (Fin n × Fin n)) (hs : RectFree S) :
    (∀ A : Finset (Fin n), A.card=m →
      (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card)≤(q+1)*m) ∧
    (∀ A : Finset (Fin n), A.card=m+1 →
      (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card)<(q+1)*(m+1)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hN : n=r*r+21*r+107 := by nlinarith
  have hM : m=r*r+17*r+73 := by nlinarith
  constructor
  · intro A hA
    have z := rectangular_bound A S hs (r+7)
    rw [hA,hM] at z
    rw [hM]
    conv at z => rhs;rw [hN]
    by_contra! exc
    have h := Nat.mul_le_mul_left (2*(r+7)) (show _+1≤_ from exc)
    have hsub := Nat.sub_add_cancel (Nat.le_mul_self (r*r+17*r+73))
    nlinarith only [z,h,hsub]
  · intro A hA
    have z := rectangular_bound A S hs (r+7)
    rw [hA,hM] at z
    rw [hM]
    conv at z => rhs;rw [hN]
    by_contra! exc
    have h := Nat.mul_le_mul_left (2*(r+7)) exc
    have hsub := Nat.sub_add_cancel (Nat.le_mul_self (r*r+17*r+73+1))
    nlinarith only [z,h,hsub]

theorem transpose_matrix {n : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S) :
    ∃ D : Finset (Fin n × Fin n), RectFree D ∧ S.card=D.card ∧
        ∀ i j, (i,j)∈D ↔ (j,i)∈S := by
  let D := univ.filter fun z : Fin n × Fin n => (z.2,z.1)∈S
  have mem (i j : Fin n) : (i,j)∈D ↔ (j,i)∈S := by simp [D]
  refine ⟨D,?_,?_,mem⟩
  · intro i k j l hik hjl h
    exact hs j l i k hjl hik ⟨(mem _ _).mp h.1,(mem _ _).mp h.2.2.1,
      (mem _ _).mp h.2.1,(mem _ _).mp h.2.2.2⟩
  · apply card_bij (fun z _ => z.swap)
    · rintro ⟨i,j⟩ hz; exact (mem _ _).mpr hz
    · intro a _ b _ he;exact Prod.swap_injective he
    · rintro ⟨i,j⟩ hz;exact ⟨(j,i),(mem _ _).mp hz,rfl⟩

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset

/-- A deficient row would cost an entry outside an extremal selection of rows. -/
theorem near_min {n m q : ℕ} (d : Fin n → ℕ) (hm : 0 < m) (hmn : m < n)
    (sum : ∑ i, d i = q*n+m)
    (cap : ∀ A : Finset (Fin n), A.card=m → ∑ i ∈ A, d i ≤ (q+1)*m)
    (cap' : ∀ A : Finset (Fin n), A.card=m+1 → ∑ i ∈ A, d i < (q+1)*(m+1)) :
    ∀ i, q ≤ d i := by
  classical
  let H := univ.filter (fun i => q < d i)
  have Hsmall : H.card ≤ m := by
    by_contra! big
    obtain ⟨A,sub,card⟩ := exists_subset_card_eq (show m+1 ≤ H.card by omega)
    have lower := sum_le_sum (s:=A) (fun i hi => show q+1 ≤ d i from (mem_filter.mp (sub hi)).2)
    have upper := cap' A card
    simp only [sum_const,smul_eq_mul,card] at lower
    nlinarith
  intro i
  by_contra! low
  have hsub : H ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    have hj' := (mem_filter.mp hj).2
    rintro rfl
    omega
  have hsize : m ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega
  obtain ⟨A,hHA,hAi,card⟩ := exists_subsuperset_card_eq hsub Hsmall hsize
  have hiA : i ∉ A := fun hi => (mem_erase.mp (hAi hi)).1 rfl
  have rest := sum_lt_sum (s:=univ\A) (g:=fun _ => q) (f:=d) (fun j hj => by
    by_contra! big
    exact (mem_sdiff.mp hj).2 (hHA (mem_filter.mpr ⟨mem_univ _,big⟩)))
    ⟨i,mem_sdiff.mpr ⟨mem_univ _,hiA⟩,low⟩
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,card] at rest
  have glue := sum_sdiff (subset_univ A) (f:=d)
  have he : (n-m)*q+m*q=n*q := by rw [← Nat.add_mul,Nat.sub_add_cancel hmn.le]
  have upper := cap A card
  nlinarith

theorem near_card {n m q : ℕ} (d : Fin n → ℕ) (sum : ∑ i, d i = q*n+m)
    (lower : ∀ i, q ≤ d i) (upper : ∀ i, d i ≤ q+1) :
    (univ.filter (fun i => q<d i)).card = m := by
  have row (i) : d i = q + (if q<d i then 1 else 0 : ℕ) := by
    have hi := lower i
    have hj := upper i
    split <;> omega
  have total := Finset.sum_congr (s₁:=(univ : Finset (Fin n))) rfl (fun i _ => row i)
  rw [total] at sum
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_boole,Nat.cast_id] at sum
  nlinarith

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- The four-deletion Zarankiewicz upper bound, valid for every integer q at least ten. -/
theorem upper_four_exact {q n : ℕ} (hq : 10≤q) (hn : n+3=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card+6*q≤q^3+2*q^2+2 := by
  classical
  by_contra! large
  have u := upper_four q n hq hn S hs
  rw [OMA.R_oeis_a352801_R1.rowCount] at u
  have exact_weight : S.card+6*q=q^3+2*q^2+3 := by omega
  let m := q*q+3-3*q
  have mpos : 3*q≤q*q+3 := by nlinarith [Nat.mul_le_mul_left q hq]
  have mE : m+3*q=q*q+3 := Nat.sub_add_cancel mpos
  have small : 0<m := by nlinarith [Nat.mul_le_mul_left q hq]
  have mn : m<n := by nlinarith
  have E : S.card=q*n+m := by nlinarith [congrArg (fun x => q*x) hn]
  obtain ⟨D,hd,dcard,flip⟩ := transpose_matrix S hs
  have lower (V : Finset (Fin n × Fin n)) (hv : RectFree V) (he : V.card=S.card) :
      ∀ i : Fin n, q≤(univ.filter fun j => (i,j)∈V).card := by
    obtain ⟨cap,cap'⟩ := four_caps hq hn mE V hv
    have sum : (∑ i : Fin n,(univ.filter fun j => (i,j)∈V).card)=q*n+m := by
      rw [OMA.R_oeis_a352801_R1.rowCount, he,E]
    exact near_min _ small mn sum cap cap'
  have minS := lower S hs rfl
  have minD := lower D hd dcard.symm
  have col (V : Finset (Fin n × Fin n)) (hv : RectFree V)
      (low : ∀ i : Fin n, q≤(univ.filter fun j => (i,j)∈V).card) :
      (∀ j : Fin n,(univ.filter fun i => (i,j)∈V).card≤q+1) ∧
      ∀ j : Fin n, q<(univ.filter fun i => (i,j)∈V).card →
        ((univ.filter fun i => q<(univ.filter fun l => (i,l)∈V).card).filter fun i => (i,j)∈V).card≤q-3 := by
    constructor
    · intro j
      have b := column_neighborhood V hv (by omega : 1≤q) low j
      by_contra! h
      have hh := Nat.mul_le_mul_left (q-1) (show q+2≤_ from h)
      have hq' : q-1+1=q := by omega
      nlinarith [congrArg (fun x => x*q) hq',Nat.sub_le n 1]
    · intro j high
      have b := column_neighborhood V hv (by omega : 1≤q) low j
      have hh := Nat.mul_le_mul_left (q-1) (show q+1≤_ from high)
      have same : ((univ.filter fun i => q<(univ.filter fun l => (i,l)∈V).card).filter fun i => (i,j)∈V) =
          ((univ.filter fun i => (i,j)∈V).filter fun i => q<(univ.filter fun l => (i,l)∈V).card) := by
        ext i;simp [and_comm]
      rw [same]
      have hq' : q-1+1=q := by omega
      have hn' : n-1+1=n := by omega
      have hq3 : q-3+3=q := by omega
      nlinarith [congrArg (fun x => x*q) hq']
  obtain ⟨colMax,cap⟩ := col S hs minS
  obtain ⟨rowMax,_⟩ := col D hd minD
  simp_rw [flip] at rowMax minD
  let A := univ.filter fun i : Fin n => q<(univ.filter fun j : Fin n => (i,j)∈S).card
  let B := univ.filter fun j : Fin n => q<(univ.filter fun i : Fin n => (i,j)∈S).card
  have ha : A.card=m := near_card _ (by rw [OMA.R_oeis_a352801_R1.rowCount,E]) minS rowMax
  have sumD := OMA.R_oeis_a352801_R1.rowCount D
  simp_rw [flip] at sumD
  have hb : B.card=m := near_card _ (sumD.trans (dcard.symm.trans E)) minD colMax
  have edges : (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card) = m*(q+1) := by
    have every (i) (hi : i∈A) : (univ.filter fun j => (i,j)∈S).card=q+1 := by
      have h := (mem_filter.mp hi).2
      have h' := rowMax i
      omega
    rw [sum_congr rfl every,sum_const,smul_eq_mul,ha]
  have b := capped_columns (t:=q-3) A B S hs (fun j hj => cap j (mem_filter.mp hj).2)
  rw [ha,hb,edges] at b
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hq
  have hn' : n=r*r+21*r+107 := by nlinarith
  have hm' : m=r*r+17*r+73 := by nlinarith
  rw [hn',hm',show 10+r-3=r+7 by omega] at b
  nlinarith only [b,Nat.sub_le ((r*r+17*r+73)*(r*r+17*r+73)) (r*r+17*r+73),
    Nat.sub_add_cancel (Nat.le_mul_self (r*r+17*r+73))]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- If every degree is at most q+1, each unit of shortfall below q
forces an additional vertex of degree q+1. -/
theorem degree_deficit_count {n q H : ℕ} (d : Fin n → ℕ)
    (he : ∑ i, d i = q*n+H) (hc : ∀ i, d i ≤ q+1) :
    (univ.filter (fun i => q < d i)).card = H + ∑ i, (q-d i) := by
  have hi (i) : d i+(q-d i) = q + (if q < d i then 1 else 0) := by
    have := hc i
    split <;> omega
  have hs := sum_congr (s₁:=(univ : Finset (Fin n))) rfl (fun i _ => hi i)
  simp only [sum_add_distrib, he, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, sum_boole, Nat.cast_id] at hs
  rw [Nat.mul_comm n q] at hs
  omega

theorem deficient_count_le {n : ℕ} (d : Fin n → ℕ) (q : ℕ) :
    (univ.filter (fun i => d i < q)).card ≤ ∑ i, (q-d i) := by
  have hs := sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ =>
    show (if d i < q then 1 else 0) ≤ q-d i by split <;> omega)
  simpa only [sum_boole,Nat.cast_id] using hs

/-- The number of all incidences at deficient vertices is bounded solely by
their total deficit; each such vertex has at most q-1 incidences. -/
theorem deficient_degree_sum_le {n : ℕ} (d : Fin n → ℕ) (q : ℕ) :
    (∑ i ∈ univ.filter (fun i => d i < q), d i) ≤ (q-1)*(∑ i, (q-d i)) := by
  let A := univ.filter (fun i => d i < q)
  have up := sum_le_sum (s:=A) (fun i hi => show d i ≤ q-1 by
    have h := (mem_filter.mp hi).2
    omega)
  simp only [sum_const,smul_eq_mul] at up
  exact up.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (deficient_count_le d q))

theorem degree_deficit_le {n q H K : ℕ} (d : Fin n → ℕ)
    (he : ∑ i, d i = q*n+H) (hc : ∀ i, d i ≤ q+1)
    (hk : (univ.filter (fun i => q < d i)).card ≤ H+K) :
    (∑ i, (q-d i)) ≤ K := by
  rw [degree_deficit_count d he hc] at hk
  omega

/-- If a rectangular path count excludes m rows of degree at least q+1, the
entire profile has fewer than m such rows. -/
theorem high_card_lt_of_tangent {n q m t : ℕ} (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (bad : m*m-m+n*(t*(t+1)) < 2*t*((q+1)*m)) :
    (univ.filter (fun i => q < (univ.filter (fun j => (i,j)∈S)).card)).card < m := by
  by_contra! big
  obtain ⟨A,ha,hm⟩ := exists_subset_card_eq big
  have lo := sum_le_sum (s:=A) (fun i hi =>
    show q+1 ≤ (univ.filter (fun j => (i,j)∈S)).card from (mem_filter.mp (ha hi)).2)
  simp only [sum_const, smul_eq_mul, hm] at lo
  have up := rectangular_bound A S hs t
  rw [hm] at up
  have hmul := Nat.mul_le_mul_left (2*t) lo
  rw [Nat.mul_comm m (q+1)] at hmul
  omega

theorem small_deficit_bound {n q H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (he : S.card=q*n+H)
    (hc : ∀ i, (univ.filter (fun j => (i,j)∈S)).card ≤ q+1) :
    (∑ i : Fin n, (q - (univ.filter (fun j => (i,j)∈S)).card)) ≤
      (if q=7 then 2 else if q=8 then 3 else 1) := by
  apply degree_deficit_le (fun i => (univ.filter (fun j => (i,j)∈S)).card)
    ((OMA.R_oeis_a352801_R1.rowCount S).trans he) hc
  rcases hq with rfl | rfl | rfl
  · have hn' : n=53 := by omega
    have hh' : H=31 := by omega
    have hi := high_card_lt_of_tangent (q:=7) (m:=34) (t:=5) S hs (by rw [hn']; decide)
    norm_num [hh']
    omega
  · have hn' : n=69 := by omega
    have hh' : H=43 := by omega
    have hi := high_card_lt_of_tangent (q:=8) (m:=47) (t:=6) S hs (by rw [hn']; decide)
    norm_num [hh']
    omega
  · have hn' : n=87 := by omega
    have hh' : H=57 := by omega
    have hi := high_card_lt_of_tangent (q:=9) (m:=59) (t:=6) S hs (by rw [hn']; decide)
    norm_num [hh']
    omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- If one row exceeds q+1, the extremal top-row cap precludes a deficient row. -/
theorem min_of_large {n H q : ℕ} (d : Fin n → ℕ) (hH : 0 < H) (hHn : H < n)
    (he : ∑ i, d i = q*n+H)
    (cap : ∀ A : Finset (Fin n), A.card=H → ∑ i ∈ A, d i ≤ (q+1)*H)
    (larg : ∃ i, q+1 < d i) : ∀ i, q≤d i := by
  classical
  obtain ⟨b,hb⟩ := larg
  let U := univ.filter fun i => q<d i
  have hU : U.card < H := by
    by_contra! big
    have sub : {b} ⊆ U := singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ b,by omega⟩)
    obtain ⟨A,hbA,hAU,hc⟩ := exists_subsuperset_card_eq sub (by rw [card_singleton]; omega) big
    have lo := sum_lt_sum (s:=A) (f:=fun _ => q+1) (g:=d)
      (fun i hi => show q+1≤d i from (mem_filter.mp (hAU hi)).2) ⟨b,hbA (mem_singleton_self _),hb⟩
    have hi := cap A hc
    simp only [sum_const,smul_eq_mul,hc] at lo
    nlinarith
  apply near_min d hH hHn he cap
  intro A hA
  obtain ⟨v,hv,hvU⟩ := exists_mem_notMem_of_card_lt_card (show U.card < A.card by omega)
  have hd : d v≤q := by simpa [U] using hvU
  have hB : (A.erase v).card=H := by rw [card_erase_of_mem hv,hA]; omega
  have lo := cap (A.erase v) hB
  have eq := sum_erase_add _ d hv
  nlinarith

private theorem small_top_cap {q n H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3)
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) (A : Finset (Fin n)) (hc : A.card=H) :
    (∑ i ∈ A, (univ.filter fun j => (i,j)∈S).card)≤(q+1)*H := by
  have h := rectangular_bound A S hs (q-3)
  rw [hc] at h
  rcases hq with rfl | rfl | rfl <;> norm_num at hn hH h ⊢
  · have hm : H=31 := by omega
    rw [hm] at h ⊢; omega
  · have hm : H=43 := by omega
    rw [hm] at h ⊢; omega
  · have hm : H=57 := by omega
    rw [hm] at h ⊢; omega

/-- Disjoint row neighborhoods, with a global allowance for deficits below q. -/
theorem neighborhood_deficits {n q : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (hq : 1≤q) (A : Finset (Fin n))
    (hi : ∀ i ∈ A, q<(univ.filter fun j => (i,j)∈S).card) (j : Fin n) :
    (q-1)*(univ.filter fun i => (i,j)∈S).card + (A.filter fun i => (i,j)∈S).card ≤
      n-1 + ∑ i : Fin n, (q-(univ.filter fun l => (i,l)∈S).card) := by
  classical
  let C := univ.filter (fun i => (i,j)∈S)
  let R := fun i : Fin n => univ.filter fun l : Fin n => (i,l)∈S
  have hj (i) (hi : i∈C) : j∈R i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound : (∑ i ∈ C,((R i).erase j).card) ≤ (univ.erase j).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have h := mem_erase.mp (mem_sigma.mp hp).2
      exact mem_erase.mpr ⟨h.1, mem_univ _⟩
    · rintro ⟨i,l⟩ hi ⟨k,v⟩ hk he
      change l=v at he
      subst v
      have u := mem_sigma.mp hi
      have w := mem_sigma.mp hk
      have lrow := mem_erase.mp u.2
      have lrow' := mem_erase.mp w.2
      have ik : i=k := by
        by_contra h
        exact hs i k l j h lrow.1 ⟨(mem_filter.mp lrow.2).2,(mem_filter.mp u.1).2,
          (mem_filter.mp lrow'.2).2,(mem_filter.mp w.1).2⟩
      subst k
      rfl
  have lo := sum_le_sum (s:=C) (fun i hiC => show q-1+(if i∈A then 1 else 0) ≤
      ((R i).erase j).card+(q-(R i).card) by
    rw [card_erase_of_mem (hj i hiC)]
    have pos := card_pos.mpr ⟨j,hj i hiC⟩
    by_cases hin : i∈A
    · have h : q<(R i).card := hi i hin
      rw [if_pos hin]; omega
    · rw [if_neg hin]; omega)
  have hD := sum_le_sum_of_subset (f:=fun i => q-(R i).card) (subset_univ C)
  have eq : C.filter (fun i => i∈A) = A.filter (fun i => (i,j)∈S) := by ext i; simp [C,and_comm]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,eq,Nat.cast_id] at lo
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  change (q-1)*C.card+_ ≤ n-1+∑ i : Fin n, (q-(R i).card)
  nlinarith only [lo,hD,bound]

private theorem small_low_columns {n t : ℕ} (A B : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (cap : ∀ j ∈ B, (A.filter fun i => (i,j)∈S).card ≤ t) :
    2*(t+2)*(∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card) + 6*B.card ≤
      A.card*A.card-A.card+n*((t+2)*(t+3)) := by
  classical
  let C := fun j : Fin n => A.filter (fun i => (i,j)∈S)
  have paths : (∑ j : Fin n, (C j).offDiag.card) ≤ A.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      have h := mem_offDiag.mp hx
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hj ⟨l,a,b⟩ hl he
      change (i,k)=(a,b) at he
      cases he
      have u := mem_offDiag.mp (mem_sigma.mp hj).2
      have v := mem_offDiag.mp (mem_sigma.mp hl).2
      have jl : j=l := by
        by_contra hh
        exact hs i k j l u.2.2 hh ⟨(mem_filter.mp u.1).2,(mem_filter.mp v.1).2,
              (mem_filter.mp u.2.1).2,(mem_filter.mp v.2.1).2⟩
      subst l
      rfl
  have total : (∑ j : Fin n,(C j).card) =
      ∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card := by
    have hh (U : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] :
        (U.filter f).card = ∑ a ∈ U, if f a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f U)
    simp only [C,hh]
    rw [sum_comm]
  have tg (j : Fin n) : 2*(t+2)*(C j).card + 6*(if j∈B then 1 else 0) ≤
      (C j).card*(C j).card-(C j).card+(t+2)*(t+3) := by
    let d := (C j).card
    change 2*(t+2)*d+6*(if j∈B then 1 else 0) ≤ d*d-d+(t+2)*(t+3)
    have sub : d≤d*d := Nat.le_mul_self _
    have cancel := Nat.sub_add_cancel sub
    by_cases b : j∈B
    · rw [if_pos b]
      obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show d≤t from cap j b)
      subst t
      nlinarith [Nat.zero_le (r*r)]
    · rw [if_neg b]
      by_cases h : d≤t+2
      · obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le h
        nlinarith [congrArg (fun x => x*(t+3)) rr,congrArg (fun x => x*d) rr,congrArg (fun x => x*r) rr]
      · obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show t+3≤d by omega)
        rw [rr] at cancel ⊢
        nlinarith [Nat.zero_le (r*r)]
  have ht := sum_le_sum (s:=univ) (fun j _ => tg j)
  simp only [offDiag_card] at paths
  simp only [sum_add_distrib,←mul_sum,total,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  nlinarith only [paths,ht]


private theorem small_params {q n H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) :
    (q=7 ∧ n=53 ∧ H=31) ∨ (q=8 ∧ n=69 ∧ H=43) ∨ (q=9 ∧ n=87 ∧ H=57) := by
  rcases hq with rfl | rfl | rfl <;> norm_num at * <;> omega

/-- Among all selections of H rows, the largest total equals (q+1)H. -/
theorem small_top_attained {q n H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (he : S.card=q*n+H) :
    (∀ A : Finset (Fin n), A.card=H → (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card)≤(q+1)*H) ∧
      ∃ A : Finset (Fin n), A.card=H ∧ (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card)=(q+1)*H := by
  have bound := small_top_cap hq hn hH S hs
  refine ⟨bound,?_⟩
  by_contra! no
  have exactTotal := (OMA.R_oeis_a352801_R1.rowCount S).trans he
  have hp := small_params hq hn hH
  have bad := from_restrictions (q:=q) (fun i => (univ.filter fun j => (i,j)∈S).card)
    (show H≤n by omega) (fun A hA => lt_of_le_of_ne (bound A hA) (no A hA))
  omega

private theorem cap_opposite {q n H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (he : S.card=q*n+H)
    (maxR : ∀ i, (univ.filter (fun j => (i,j)∈S)).card≤q+1) :
    ∀ j, (univ.filter (fun i => (i,j)∈S)).card≤q+1 := by
  classical
  let d := fun i : Fin n => (univ.filter (fun j => (i,j)∈S)).card
  let D := ∑ i : Fin n, (q-d i)
  let hi := univ.filter (fun i => q<d i)
  have hp := small_params hq hn hH
  have hq1 : 1≤q := by omega
  have hD : D≤3 := by
    have hh := small_deficit_bound hq hn hH S hs he maxR
    change D ≤ _ at hh
    split at hh <;> (try split at hh) <;> omega
  have hsum : ∑ i, d i = q*n+H := (OMA.R_oeis_a352801_R1.rowCount S).trans he
  have hh : hi.card=H+D := degree_deficit_count d hsum maxR
  intro j
  by_contra! large
  let c := (univ.filter (fun i => (i,j)∈S)).card
  change q+1<c at large
  have h0 := neighborhood_deficits S hs hq1 ∅ (by simp) j
  simp only [filter_empty,card_empty,add_zero] at h0
  change (q-1)*c ≤ n-1+D at h0
  have cost := Nat.mul_le_mul_left (q-1) (show q+2≤c by omega)
  have Dl : 2 ≤ D := by
    rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega
  obtain ⟨A,hsub,hA⟩ := exists_subset_card_eq (show H+1≤hi.card by omega)
  have hhi : ∀ i ∈ A, q < d i := fun i hi' => (mem_filter.mp (hsub hi')).2
  have wt : (∑ i ∈ A, d i)=(q+1)*(H+1) := by
    have r (i) (h : i∈A) : d i=q+1 := Nat.le_antisymm (maxR i) (hhi i h)
    rw [sum_congr rfl r,sum_const,smul_eq_mul,hA,Nat.mul_comm]
  let z := (A.filter fun i => (i,j)∈S).card
  have hz : q-4 ≤ z := by
    by_contra! hlow
    have hu := small_low_columns (t:=q-5) A {j} S hs (fun v h => by
      have eq : v=j := mem_singleton.mp h
      subst v
      change z≤q-5
      omega)
    change 2*(q-5+2)*(∑ i ∈ A, d i)+6*({j}:Finset (Fin n)).card ≤ _ at hu
    rw [hA,wt,card_singleton] at hu
    rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num at hu
  have ha := neighborhood_deficits S hs hq1 A hhi j
  change (q-1)*c+z ≤ n-1+D at ha
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

/-- In an exceptional four-deletion matrix of order 53, 69 or 87, every row and
column has degree at most q+1. -/
theorem small_degree_caps {q n H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (he : S.card=q*n+H) :
    (∀ i, (univ.filter (fun j => (i,j)∈S)).card≤q+1) ∧
    (∀ j, (univ.filter (fun i => (i,j)∈S)).card≤q+1) := by
  classical
  have hp := small_params hq hn hH
  have hpos : 0<H := by omega
  have hHn : H<n := by omega
  have enough (V : Finset (Fin n × Fin n)) (hv : RectFree V) (hw : V.card=q*n+H) :
      ∀ i, (univ.filter (fun j => (i,j)∈V)).card≤q+1 := by
    by_contra! larg
    have total := (OMA.R_oeis_a352801_R1.rowCount V).trans hw
    have lower := min_of_large _ hpos hHn total (small_top_cap hq hn hH V hv) larg
    have maxC (j : Fin n) : (univ.filter (fun i => (i,j)∈V)).card≤q+1 := by
      have h := column_neighborhood V hv (by omega : 1≤q) lower j
      rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega
    obtain ⟨T,ht,hcard,flip⟩ := transpose_matrix V hv
    have maxT (i : Fin n) : (univ.filter (fun j => (i,j)∈T)).card≤q+1 := by
      simpa only [flip] using maxC i
    obtain ⟨i,hi⟩ := larg
    have bound := cap_opposite hq hn hH T ht (hcard.symm.trans hw) maxT i
    simp_rw [flip] at bound
    omega
  have first := enough S hs he
  exact ⟨first,cap_opposite hq hn hH S hs he first⟩

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- A column and its incident rows reach disjoint sets of other columns. -/
theorem incident_neighborhood {n q : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (hq : 1≤q)
    (j : Fin n) (hmin : ∀ i : Fin n, (i,j)∈S → q≤(univ.filter fun l => (i,l)∈S).card) :
    (q-1)*(univ.filter fun i => (i,j)∈S).card +
    ((univ.filter fun i => (i,j)∈S).filter fun i =>
      q<(univ.filter fun l => (i,l)∈S).card).card ≤ n-1 := by
  classical
  let C := univ.filter (fun i => (i,j)∈S)
  let R := fun i : Fin n => univ.filter fun l : Fin n => (i,l)∈S
  have hj (i) (hi : i∈C) : j∈R i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound : (∑ i ∈ C,((R i).erase j).card) ≤ (univ.erase j).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have h := mem_erase.mp (mem_sigma.mp hp).2
      exact mem_erase.mpr ⟨h.1, mem_univ _⟩
    · rintro ⟨i,l⟩ hi ⟨k,v⟩ hk he
      change l=v at he
      subst v
      have u := mem_sigma.mp hi
      have w := mem_sigma.mp hk
      have lrow := mem_erase.mp u.2
      have lrow' := mem_erase.mp w.2
      have ik : i=k := by
        by_contra h
        exact hs i k l j h lrow.1 ⟨(mem_filter.mp lrow.2).2,(mem_filter.mp u.1).2,
          (mem_filter.mp lrow'.2).2,(mem_filter.mp w.1).2⟩
      subst k
      rfl
  have lo := sum_le_sum (s:=C) (fun i hi => show q-1+(if q<(R i).card then 1 else 0) ≤ ((R i).erase j).card by
    rw [card_erase_of_mem (hj i hi)]
    have h : q≤(R i).card := hmin i (mem_filter.mp hi).2
    split <;> omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole] at lo
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  simpa only [C,R,Nat.mul_comm,Nat.cast_id] using lo.trans bound

/-- When low-degree rows have total deficit at most two, the columns which
avoid all those rows force more pairs than rectangle-freeness permits. -/
theorem sparse_finish {q n H D D' : ℕ}
    (hq : q=5 ∨ q=7 ∨ q=8 ∨ q=9) (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3)
    (leD : D ≤ D') (bounded : D ≤ 2)
    (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (rowhigh : H ≤ (univ.filter fun i => q < (univ.filter fun j => (i,j)∈S).card).card)
    (rowcap : ∀ i, (univ.filter fun j => (i,j)∈S).card ≤ q+1)
    (rowlow : (univ.filter fun i => (univ.filter fun j => (i,j)∈S).card < q).card ≤ D)
    (colhigh : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card).card = H+D') : False := by
  classical
  let R := fun i : Fin n => univ.filter fun j : Fin n => (i,j)∈S
  let low := univ.filter fun i => (R i).card < q
  let high := univ.filter fun i => q < (R i).card
  let T := univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card
  let G := T \ low.biUnion R
  obtain ⟨A,hA,size⟩ := Finset.exists_subset_card_eq (s:=high) rowhigh
  have wt : (∑ i ∈ A, (R i).card) = H*(q+1) := by
    have w := sum_congr (s₂:=A) rfl (fun i hi => show (R i).card=q+1 by
      have h := (mem_filter.mp (hA hi)).2
      have h' := rowcap i
      change q < (R i).card at h
      change (R i).card ≤ q+1 at h'
      omega)
    simpa only [sum_const,smul_eq_mul,size] using w
  have bad : (low.biUnion R).card ≤ D*(q-1) := by
    calc
      _ ≤ ∑ i ∈ low, (R i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ low, (q-1) := sum_le_sum (fun i hi => by
        have h := (mem_filter.mp hi).2
        change (R i).card < q at h;omega)
      _ = low.card*(q-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ rowlow
  have good : H+D' ≤ G.card+D*(q-1) := by
    have add := card_sdiff_add_card_inter T (low.biUnion R)
    have incl := card_le_card (inter_subset_right (s₁:=T) (s₂:=low.biUnion R))
    change T.card = H+D' at colhigh
    change H+D' ≤ (T \ low.biUnion R).card + _
    omega
  have cap (j : Fin n) (hj : j∈G) : (A.filter fun i => (i,j)∈S).card ≤ q-3 := by
    obtain ⟨hT,hnobad⟩ := mem_sdiff.mp hj
    have near := incident_neighborhood S hs (show 1≤q by omega) j (fun i hij => by
      change q ≤ (R i).card
      by_contra! h
      exact hnobad (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩,mem_filter.mpr ⟨mem_univ _,hij⟩⟩))
    have incl : (A.filter fun i => (i,j)∈S) ⊆
        ((univ.filter fun i => (i,j)∈S).filter fun i => q<(univ.filter fun l => (i,l)∈S).card) := by
      intro i hi
      obtain ⟨ha,ij⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,(mem_filter.mp (hA ha)).2⟩
    have col := (mem_filter.mp hT).2
    change q < (univ.filter fun i => (i,j)∈S).card at col
    have h := Nat.mul_le_mul_left (q-1) (show q+1≤_ from col)
    have c := card_le_card incl
    rcases hq with rfl|rfl|rfl|rfl <;> omega
  have upper := capped_columns (t:=q-3) A G S hs cap
  change 2*(q-3+1)*(∑ i ∈ A, (R i).card)+2*G.card ≤ _ at upper
  rw [wt,size] at upper
  rcases hq with rfl|rfl|rfl|rfl
  · have exactH : H=13 := by omega
    have exactN : n=27 := by omega
    rw [exactH] at upper
    conv at upper => rhs; rw [exactN]
    omega
  · have exactH : H=31 := by omega
    have exactN : n=53 := by omega
    rw [exactH] at upper
    conv at upper => rhs; rw [exactN]
    omega
  · have exactH : H=43 := by omega
    have exactN : n=69 := by omega
    rw [exactH] at upper
    conv at upper => rhs; rw [exactN]
    omega
  · have exactH : H=57 := by omega
    have exactN : n=87 := by omega
    rw [exactH] at upper
    conv at upper => rhs; rw [exactN]
    omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- At order 69, a matrix with 46 rows of degree nine has weight at most 575. -/
theorem eight_high_excluded (S : Finset (Fin 69 × Fin 69)) (hs : RectFree S) (hE : 575<S.card) :
    (univ.filter (fun i => (univ.filter fun j => (i,j)∈S).card=9)).card<46 := by
  classical
  by_contra! large
  obtain ⟨A,subsetA,size⟩ := exists_subset_card_eq large
  let R := fun i : Fin 69 => univ.filter fun j : Fin 69 => (i,j)∈S
  have row (i : Fin 69) (hi : i∈A) : (R i).card=9 := (mem_filter.mp (subsetA hi)).2
  have five (P : Finset (Fin 69)) (hP : P⊆A) (psz : P.card=45) (j : Fin 69) :
      5≤(P.filter fun i => (i,j)∈S).card := by
    by_contra! small
    have bad := capped_columns (t:=4) P {j} S hs (fun k hk => by
      have e : k=j := by simpa using hk
      simpa only [e] using (show (P.filter fun i => (i,j)∈S).card≤4 by omega))
    have total : (∑ i∈P,(univ.filter fun z => (i,z)∈S).card)=45*9 := by
      rw [sum_congr rfl (fun i hi => row i (hP hi)),sum_const,smul_eq_mul,psz]
    rw [total,psz,card_singleton] at bad
    omega
  have six (j : Fin 69) : 6≤(A.filter fun i => (i,j)∈S).card := by
    have pos : 0<(A.filter fun i => (i,j)∈S).card := by
      obtain ⟨P,sub,card⟩ := exists_subset_card_eq (s:=A) (show 45≤A.card by omega)
      have le := card_le_card (filter_subset_filter (fun i => (i,j)∈S) sub)
      have f := five P sub card j
      omega
    obtain ⟨i,hi⟩ := card_pos.mp pos
    have e := five (A.erase i) (erase_subset ..) (by rw [card_erase_of_mem (mem_filter.mp hi).1,size]) j
    rw [filter_erase,card_erase_of_mem hi] at e
    omega
  have outside (i : Fin 69) (hi : i∈Aᶜ) : (R i).card≤7 := by
    have low := sum_le_sum (s:=R i) (fun j _ => six j)
    have walks : (∑ j∈R i,(A.filter fun k => (k,j)∈S).card) ≤ A.card := by
      rw [←card_sigma]
      apply card_le_card_of_injOn (fun p => p.2)
      · intro p hp
        exact (mem_filter.mp (mem_sigma.mp hp).2).1
      · rintro ⟨j,k⟩ hx ⟨l,b⟩ hy he
        change k=b at he;subst b
        have a := mem_sigma.mp hx
        have b := mem_sigma.mp hy
        have ha := mem_filter.mp a.2
        have hb := mem_filter.mp b.2
        have jl : j=l := by
          by_contra hne
          exact hs i k j l (fun h => (mem_compl.mp hi) (h ▸ ha.1)) hne
            ⟨(mem_filter.mp a.1).2,(mem_filter.mp b.1).2,ha.2,hb.2⟩
        subst l;rfl
    simp only [sum_const,smul_eq_mul] at low
    omega
  have highSum : (∑ i∈A,(R i).card)=46*9 := by
    rw [sum_congr rfl row,sum_const,smul_eq_mul,size]
  have outSum := sum_le_sum (s:=Aᶜ) outside
  simp only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,size] at outSum
  have total : (∑ i : Fin 69,(R i).card)=S.card := OMA.R_oeis_a352801_R1.rowCount S
  have split := sum_add_sum_compl A (fun i => (R i).card)
  omega

theorem small_deficit_two {n q H : ℕ} (hq : q=7 ∨ q=8 ∨ q=9)
    (hn : n+3=q*(q+1)) (hH : H+3*q=q*q+3) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (he : S.card=q*n+H)
    (hc : ∀ i, (univ.filter (fun j => (i,j)∈S)).card ≤ q+1) :
    (∑ i : Fin n, (q - (univ.filter (fun j => (i,j)∈S)).card)) ≤ 2 := by
  by_cases e : q=8
  · subst q
    have nn : n=69 := by omega
    have HH : H=43 := by omega
    subst n
    subst H
    have b := eight_high_excluded S hs (by omega)
    have filt : (univ.filter fun i => 8<(univ.filter fun j => (i,j)∈S).card) =
        univ.filter (fun i => (univ.filter fun j => (i,j)∈S).card=9) := by
      apply filter_congr
      intro i _
      have h := hc i
      omega
    apply degree_deficit_le _ ((OMA.R_oeis_a352801_R1.rowCount S).trans he) hc
    rw [filt]
    omega
  · have b := small_deficit_bound hq hn hH S hs he hc
    split at b <;> simp_all
    omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- When a bound on the m heaviest rows is saturated, no row can fall
below the allowed degree of the remaining rows. -/
theorem min_at_capped_weight {n m b q : ℕ} (d : Fin n → ℕ) (hm : m<n)
    (hb : b<(q+1)*m) (he : (n-m)*q+b ≤ ∑ i,d i)
    (cap : ∀ A : Finset (Fin n), A.card=m → ∑ i ∈ A, d i ≤ b) :
    ∀ i, q≤d i := by
  classical
  let U := univ.filter (fun i => q<d i)
  have small : U.card < m := by
    by_contra! big
    obtain ⟨A,sub,card⟩ := exists_subset_card_eq big
    have h := sum_le_sum (s:=A) (fun i hi => show q+1≤d i from (mem_filter.mp (sub hi)).2)
    simp only [sum_const,smul_eq_mul,card] at h
    have hc := cap A card
    rw [Nat.mul_comm m (q+1)] at h
    omega
  intro i
  by_contra! low
  have sub : U ⊆ univ.erase i := by
    intro j hj
    have h := (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨by rintro rfl;omega,mem_univ _⟩
  obtain ⟨A,hUA,hAU,hA⟩ := exists_subsuperset_card_eq sub small.le (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin];omega)
  have hi : i∈univ\A := mem_sdiff.mpr ⟨mem_univ _,fun hh => (mem_erase.mp (hAU hh)).1 rfl⟩
  have rest := sum_lt_sum (s:=univ\A) (f:=d) (g:=fun _ => q)
    (fun j hj => show d j ≤ q by
      by_contra! hh
      exact (mem_sdiff.mp hj).2 (hUA (mem_filter.mpr ⟨mem_univ _,hh⟩))) ⟨i,hi,low⟩
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,hA] at rest
  have glue := sum_sdiff (subset_univ A) (f:=d)
  have hc := cap A hA
  omega

theorem base_three_matrix (S : Finset (Fin 3 × Fin 3)) (hs : RectFree S) : S.card ≤ 6 := by
  have h := rectangular_bound univ S hs 1
  simp only [card_univ,Fintype.card_fin,OMA.R_oeis_a352801_R1.rowCount] at h
  omega

/-- At each of orders three and four, saturation of the elementary tangential
bound forces all rows and columns to have one of two consecutive degrees. The
neighbors of a high column then contain too few high rows to support the weight. -/
theorem base_nine_seventeen {q n m : ℕ} (hcase :
    (q=3 ∧ n=9 ∧ m=3) ∨ (q=4 ∧ n=17 ∧ m=7))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card < q*n+m := by
  classical
  have hq : 3≤q := by rcases hcase with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> decide
  have hn : n+3=q*(q+1) := by rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  by_contra! large
  obtain ⟨D,hd,dcard,flip⟩ := transpose_matrix S hs
  have bound (V : Finset (Fin n × Fin n)) (hv : RectFree V) (he : V.card=S.card) :
      V.card=q*n+m ∧ ∀ i : Fin n, q≤(univ.filter fun j => (i,j)∈V).card := by
    let d := fun (i : Fin n) => (univ.filter fun j => (i,j)∈V).card
    have tot : (∑ i,d i)=V.card := OMA.R_oeis_a352801_R1.rowCount V
    have both {k b : ℕ} (hk : k<n) (hb : b < (q+1)*k) (heq : (n-k)*q+b=q*n+m)
        (cap : ∀ A : Finset (Fin n), A.card=k → ∑ i ∈ A, d i ≤ b) :
        V.card=q*n+m ∧ ∀ i, q≤d i := by
      have hu := from_restrictions_capped d hk.le hb cap
      rw [tot,heq] at hu
      refine ⟨by omega,min_at_capped_weight d hk hb (by rw [tot,heq,he];exact large) cap⟩
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · apply both (k:=4) (b:=15) (by decide) (by decide) (by decide)
      intro A hA
      have h := rectangular_bound A V hv 1
      rw [hA] at h
      change (∑ i ∈ A, (univ.filter fun j => (i,j)∈V).card) ≤ 15
      omega
    · apply both (k:=8) (b:=39) (by decide) (by decide) (by decide)
      intro A hA
      have h := rectangular_bound A V hv 2
      rw [hA] at h
      change (∑ i ∈ A, (univ.filter fun j => (i,j)∈V).card) ≤ 39
      omega
  obtain ⟨E,minS⟩ := bound S hs rfl
  obtain ⟨_,minD⟩ := bound D hd dcard.symm
  have col (V : Finset (Fin n × Fin n)) (hv : RectFree V)
      (low : ∀ i : Fin n, q≤(univ.filter fun j => (i,j)∈V).card) :
      (∀ j : Fin n,(univ.filter fun i => (i,j)∈V).card≤q+1) ∧
      ∀ j : Fin n, q<(univ.filter fun i => (i,j)∈V).card →
        ((univ.filter fun i => q<(univ.filter fun l => (i,l)∈V).card).filter fun i => (i,j)∈V).card≤q-3 := by
    constructor
    · intro j
      have b := column_neighborhood V hv (by omega : 1≤q) low j
      by_contra! h
      have hh := Nat.mul_le_mul_left (q-1) (show q+2≤_ from h)
      have hq' : q-1+1=q := by omega
      nlinarith [congrArg (fun x => x*q) hq',Nat.sub_le n 1]
    · intro j high
      have b := column_neighborhood V hv (by omega : 1≤q) low j
      have hh := Nat.mul_le_mul_left (q-1) (show q+1≤_ from high)
      have same : ((univ.filter fun i => q<(univ.filter fun l => (i,l)∈V).card).filter fun i => (i,j)∈V) =
          ((univ.filter fun i => (i,j)∈V).filter fun i => q<(univ.filter fun l => (i,l)∈V).card) := by
        ext i;simp [and_comm]
      rw [same]
      have hq' : q-1+1=q := by omega
      have hn' : n-1+1=n := by omega
      have hq3 : q-3+3=q := by omega
      nlinarith [congrArg (fun x => x*q) hq']
  obtain ⟨colMax,cap⟩ := col S hs minS
  obtain ⟨rowMax,_⟩ := col D hd minD
  simp_rw [flip] at rowMax minD
  let A := univ.filter fun i : Fin n => q<(univ.filter fun j : Fin n => (i,j)∈S).card
  let B := univ.filter fun j : Fin n => q<(univ.filter fun i : Fin n => (i,j)∈S).card
  have ha : A.card=m := near_card _ (by rw [OMA.R_oeis_a352801_R1.rowCount,E]) minS rowMax
  have sumD := OMA.R_oeis_a352801_R1.rowCount D
  simp_rw [flip] at sumD
  have hb : B.card=m := near_card _ (sumD.trans (dcard.symm.trans E)) minD colMax
  have edges : (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card) = m*(q+1) := by
    have every (i) (hi : i∈A) : (univ.filter fun j => (i,j)∈S).card=q+1 := by
      have h := (mem_filter.mp hi).2
      have h' := rowMax i
      omega
    rw [sum_congr rfl every,sum_const,smul_eq_mul,ha]
  have b := capped_columns (t:=q-3) A B S hs (fun j hj => cap j (mem_filter.mp hj).2)
  rw [ha,hb,edges] at b
  rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num at b

theorem base_nine_matrix (S : Finset (Fin 9 × Fin 9)) (hs : RectFree S) : S.card ≤ 29 := by
  have h := base_nine_seventeen (q:=3) (m:=3) (Or.inl ⟨rfl,rfl,rfl⟩) S hs
  omega

theorem base_seventeen_matrix (S : Finset (Fin 17 × Fin 17)) (hs : RectFree S) : S.card ≤ 74 := by
  have h := base_nine_seventeen (q:=4) (m:=7) (Or.inr ⟨rfl,rfl,rfl⟩) S hs
  omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- Fifteen rows contain at most 89 entries. Filling the selection with degree-five
rows places every degree deficit outside it, and all those deficits sum to at most one. -/
theorem five_deficit (S : Finset (Fin 27 × Fin 27)) (hs : RectFree S) (he : S.card=148) :
    (∑ i : Fin 27, (5-(univ.filter fun j => (i,j)∈S).card)) ≤ 1 := by
  classical
  let d := fun i : Fin 27 => (univ.filter fun j => (i,j)∈S).card
  let H := univ.filter (fun i => 5<d i)
  let M := univ.filter (fun i => 5≤d i)
  have hE : ∑ i, d i=148 := (OMA.R_oeis_a352801_R1.rowCount S).trans he
  have cap (A : Finset (Fin 27)) (sz : A.card=15) : (∑ i∈A,d i)≤89 := by
    have h := rectangular_bound A S hs 3
    rw [sz] at h
    dsimp [d]
    omega
  have hH : H.card≤14 := by
    have h := high_card_lt_of_tangent (q:=5) (m:=15) (t:=3) S hs (by decide)
    exact Nat.le_of_lt_succ h
  have hM : 15≤M.card := by
    by_contra! h
    obtain ⟨A,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ M) h.le (by simp : 15≤(univ:Finset (Fin 27)).card)
    have rest := sum_le_sum (s:=Aᶜ) (fun i hi => show d i ≤ 4 by
      by_contra! e
      exact (mem_compl.mp hi) (sub (mem_filter.mpr ⟨mem_univ _,e⟩)))
    simp only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sz] at rest
    have split := sum_add_sum_compl A d
    have ac := cap A sz
    omega
  have sub : H⊆M := fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
  obtain ⟨A,hA,hM',sz⟩ := exists_subsuperset_card_eq sub (show H.card≤15 by omega) hM
  have lo (i) (hi : i∈A) : 5≤d i := (mem_filter.mp (hM' hi)).2
  have up (i) (hi : i∈Aᶜ) : d i≤5 := by
    by_contra! e
    exact (mem_compl.mp hi) (hA (mem_filter.mpr ⟨mem_univ _,e⟩))
  have no_loss : (∑ i∈A,(5-d i))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (lo i hi)
  have lost : (∑ i∈Aᶜ, d i)+(∑ i∈Aᶜ,(5-d i))=60 := by
    rw [←sum_add_distrib]
    have sum := sum_congr (s₁:=Aᶜ) rfl (fun i hi => show d i+(5-d i)=5 by have h := up i hi; omega)
    simpa only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sz] using sum
  have split := sum_add_sum_compl A d
  have split' := sum_add_sum_compl A (fun i => 5-d i)
  have ac := cap A sz
  change (∑ i : Fin 27,(5-d i))≤1
  omega

theorem five_degree_caps (S : Finset (Fin 27 × Fin 27)) (hs : RectFree S) (he : S.card=148) :
    (∀ i : Fin 27,(univ.filter fun j => (i,j)∈S).card≤6) ∧
    (∀ j : Fin 27,(univ.filter fun i => (i,j)∈S).card≤6) := by
  have side (V : Finset (Fin 27 × Fin 27)) (hv : RectFree V) (hE : V.card=148) (j : Fin 27) :
      (univ.filter fun i => (i,j)∈V).card≤6 := by
    have h := neighborhood_deficits V hv (by decide : 1≤5) ∅ (by simp) j
    have w := five_deficit V hv hE
    omega
  obtain ⟨D,dh,hc,flip⟩ := transpose_matrix S hs
  have h := side D dh (hc.symm.trans he)
  simp_rw [flip] at h
  exact ⟨h,side S hs he⟩

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- The value z(27)=147 was previously confirmed computationally; this gives an
elementary upper bound by degree deficits and restricted row-pair counting. -/
theorem five_four_exact (S : Finset (Fin 27 × Fin 27)) (hs : RectFree S) : S.card≤147 := by
  classical
  by_contra! larger
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) (show 148≤S.card by omega)
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin 27 × Fin 27)) (i : Fin 27) =>
    (univ.filter fun j : Fin 27 => (i,j)∈U).card
  let defect := fun (U : Finset (Fin 27 × Fin 27)) => ∑ i : Fin 27, (5-row U i)
  have dir (U T : Finset (Fin 27 × Fin 27)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=148) (et : T.card=148)
      (tr : ∀ i j : Fin 27, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    obtain ⟨cap,_⟩ := five_degree_caps U hu eu
    obtain ⟨cap',_⟩ := five_degree_caps T ht et
    have ub := five_deficit U hu eu
    have highU := degree_deficit_count (q:=5) (H:=13) (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (q:=5) (H:=13) (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => 5 < (univ.filter fun i => (i,j)∈U).card).card = 13 + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    apply sparse_finish (q:=5) (H:=13) (Or.inl rfl) (by decide) (by decide) order
      (ub.trans (by decide)) U hu _ cap (deficient_count_le (row U) 5) col
    exact highU.ge.trans' (Nat.le_add_right 13 _)
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)
end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- A counterexample can be thinned to the least possible violating weight. -/
theorem small_four_exact {q n : ℕ} (hq : q=7 ∨ q=8 ∨ q=9) (hn : n+3=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card+6*q ≤ q^3+2*q^2+2 := by
  classical
  by_contra! larger
  let H := q*q+3-3*q
  have hH : H+3*q=q*q+3 := by
    rcases hq with rfl|rfl|rfl <;> decide
  have want : q*n+H ≤ S.card := by
    rcases hq with rfl|rfl|rfl <;> norm_num at hn hH larger ⊢ <;> omega
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) want
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin n × Fin n)) (i : Fin n) =>
    (univ.filter fun j : Fin n => (i,j)∈U).card
  let defect := fun (U : Finset (Fin n × Fin n)) => ∑ i : Fin n, (q-row U i)
  have dir (U T : Finset (Fin n × Fin n)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=q*n+H) (et : T.card=q*n+H)
      (tr : ∀ i j : Fin n, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    obtain ⟨cap,_⟩ := small_degree_caps hq hn hH U hu eu
    obtain ⟨cap',_⟩ := small_degree_caps hq hn hH T ht et
    have ub := small_deficit_two hq hn hH U hu eu cap
    have highU := degree_deficit_count (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈U).card).card = H + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    apply sparse_finish (Or.inr hq) hn hH order ub U hu _ cap (deficient_count_le (row U) q) col
    exact highU.ge.trans' (Nat.le_add_right H _)
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset

/-- If all m-row selections lie strictly below the degree-(q+1) threshold, their
best extension with degree-q rows bounds the total shortfall below q. -/
theorem deficit_of_selection {n q H m : ℕ} (d : Fin n → ℕ) (hq : 1≤q) (mn : m≤n)
    (room : m≤H+(n-m)) (he : ∑ i,d i=q*n+H)
    (cap : ∀ A : Finset (Fin n), A.card=m → ∑ i∈A,d i<(q+1)*m) :
    H+(∑ i : Fin n,(q-d i))<m := by
  classical
  let G := univ.filter (fun i => q<d i)
  let M := univ.filter (fun i => q≤d i)
  have hg : G.card≤m := by
    by_contra! h
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq h.le
    have lower := sum_le_sum (s:=A) (fun i hi => show q+1≤d i from (mem_filter.mp (sub hi)).2)
    simp only [sum_const,smul_eq_mul,sz] at lower
    have u := cap A sz
    nlinarith
  have eqN := Nat.sub_add_cancel mn
  have eqQ := Nat.sub_add_cancel hq
  have nprod := congrArg (fun z => q*z) eqN
  have qprod := congrArg (fun z => (n-m)*z) eqQ
  have enough : m≤M.card := by
    by_contra! small
    obtain ⟨A,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ M) small.le (by simpa using mn)
    have rest := sum_le_sum (s:=Aᶜ) (fun i hi => show d i≤q-1 by
      by_contra! h
      exact (mem_compl.mp hi) (sub (mem_filter.mpr ⟨mem_univ _,by omega⟩)))
    simp only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sz] at rest
    have split := sum_add_sum_compl A d
    have u := cap A sz
    nlinarith only [he,rest,split,u,room,nprod,qprod]
  have sub : G⊆M := fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
  obtain ⟨A,gA,aM,sz⟩ := exists_subsuperset_card_eq sub hg enough
  have lo (i) (hi : i∈A) : q≤d i := (mem_filter.mp (aM hi)).2
  have up (i) (hi : i∈Aᶜ) : d i≤q := by
    by_contra! e
    exact (mem_compl.mp hi) (gA (mem_filter.mpr ⟨mem_univ _,e⟩))
  have no_loss : (∑ i∈A,(q-d i))=0 := sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le (lo i hi)
  have lost : (∑ i∈Aᶜ,d i)+(∑ i∈Aᶜ,(q-d i))=(n-m)*q := by
    rw [←sum_add_distrib]
    have sum := sum_congr (s₁:=Aᶜ) rfl (fun i hi => show d i+(q-d i)=q by have h := up i hi; omega)
    simpa only [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sz] using sum
  have split := sum_add_sum_compl A d
  have split' := sum_add_sum_compl A (fun i => q-d i)
  have u := cap A sz
  nlinarith only [he,nprod,lost,no_loss,split,split',u]
end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

theorem fifth_deficit {q n H : ℕ} (qbig : 26≤q) (hn : n+4=q*(q+1)) (hH : H+4*q=q*q+4)
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) (he : S.card=q*n+H) :
    (∑ i : Fin n, (q-(univ.filter fun j => (i,j)∈S).card))≤2 := by
  have hnH : H+3≤n := by nlinarith
  have room : H+3≤H+(n-(H+3)) := by have c := Nat.sub_add_cancel hnH; nlinarith
  have cap (A : Finset (Fin n)) (size : A.card=H+3) :
      (∑ i∈A,(univ.filter fun j => (i,j)∈S).card)<(q+1)*(H+3) := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le qbig
    have nE : n=r*r+53*r+698 := by nlinarith
    have HE : H=r*r+48*r+576 := by nlinarith
    have z := rectangular_bound A S hs (r+22)
    rw [size,HE] at z
    conv at z => rhs; rw [nE]
    rw [HE]
    by_contra! exc
    have more := Nat.mul_le_mul_left (2*(r+22)) exc
    have c := Nat.sub_add_cancel (Nat.le_mul_self (r*r+48*r+576+3))
    nlinarith only [z,more,c]
  have d := deficit_of_selection (fun i => (univ.filter fun j => (i,j)∈S).card) (by omega : 1≤q)
    hnH room ((OMA.R_oeis_a352801_R1.rowCount S).trans he) cap
  omega

theorem fifth_degree_caps {q n H : ℕ} (qbig : 26≤q) (hn : n+4=q*(q+1)) (hH : H+4*q=q*q+4)
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) (he : S.card=q*n+H) :
    (∀ i : Fin n,(univ.filter fun j => (i,j)∈S).card≤q+1) ∧
    (∀ j : Fin n,(univ.filter fun i => (i,j)∈S).card≤q+1) := by
  have side (V : Finset (Fin n × Fin n)) (hv : RectFree V) (hE : V.card=q*n+H) (j : Fin n) :
      (univ.filter fun i => (i,j)∈V).card≤q+1 := by
    have h := neighborhood_deficits V hv (by omega : 1≤q) ∅ (by simp) j
    have d := fifth_deficit qbig hn hH V hv hE
    by_contra! exc
    have mult := Nat.mul_le_mul_left (q-1) (show q+2≤_ from exc)
    have qm : q-1+1=q := by omega
    have npos : 1≤n := by nlinarith
    have nc := Nat.sub_add_cancel npos
    simp only [filter_empty,card_empty,Nat.add_zero] at h
    nlinarith only [d,hn,h,mult,congrArg (fun z => z*q) qm,qm,nc]
  obtain ⟨D,hd,card,flip⟩ := transpose_matrix S hs
  have h := side D hd (card.symm.trans he)
  simp_rw [flip] at h
  exact ⟨h,side S hs he⟩

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- Using every high row forces an extra pair-count contribution from high columns
that have no deficient neighbors. -/
theorem fifth_good {q n H D D' : ℕ} (qbig : 26≤q) (hn : n+4=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (rowcap : ∀ i, (univ.filter fun j => (i,j)∈S).card ≤ q+1)
    (rowhigh : (univ.filter fun i => q < (univ.filter fun j => (i,j)∈S).card).card = H+D)
    (rowlow : (univ.filter fun i => (univ.filter fun j => (i,j)∈S).card < q).card ≤ D)
    (colhigh : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card).card = H+D') :
    2*(q-3)*(q+1)*(H+D)+2*(H+D') ≤
    (H+D)*(H+D)-(H+D)+n*((q-3)*(q-2))+2*D*(q-1) := by
  classical
  let R := fun i : Fin n => univ.filter fun j : Fin n => (i,j)∈S
  let low := univ.filter fun i => (R i).card < q
  let high := univ.filter fun i => q < (R i).card
  let T := univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card
  let G := T \ low.biUnion R
  let A := high
  have hA : A ⊆ high := Subset.rfl
  have size : A.card = H+D := rowhigh
  have wt : (∑ i ∈ A, (R i).card)= (H+D)*(q+1) := by
    have w := sum_congr (s₂:=A) rfl (fun i hi => show (R i).card=q+1 by
      have h := (mem_filter.mp (hA hi)).2
      have h' := rowcap i
      change q < (R i).card at h
      change (R i).card ≤ q+1 at h'
      omega)
    simpa only [sum_const,smul_eq_mul,size] using w
  have bad : (low.biUnion R).card ≤ D*(q-1) := by
    calc
      _ ≤ ∑ i ∈ low, (R i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ low, (q-1) := sum_le_sum (fun i hi => by
        have h := (mem_filter.mp hi).2
        change (R i).card < q at h;omega)
      _ = low.card*(q-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ rowlow
  have good : H+D' ≤ G.card+D*(q-1) := by
    have add := card_sdiff_add_card_inter T (low.biUnion R)
    have incl := card_le_card (inter_subset_right (s₁:=T) (s₂:=low.biUnion R))
    change T.card = H+D' at colhigh
    change H+D' ≤ (T \ low.biUnion R).card + _
    omega
  have cap (j : Fin n) (hj : j∈G) : (A.filter fun i => (i,j)∈S).card ≤ q-4 := by
    obtain ⟨hT,hnobad⟩ := mem_sdiff.mp hj
    have near := incident_neighborhood S hs (show 1≤q by omega) j (fun i hij => by
      change q ≤ (R i).card
      by_contra! h
      exact hnobad (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩,mem_filter.mpr ⟨mem_univ _,hij⟩⟩))
    have incl : (A.filter fun i => (i,j)∈S) ⊆
        ((univ.filter fun i => (i,j)∈S).filter fun i => q<(univ.filter fun l => (i,l)∈S).card) := by
      intro i hi
      obtain ⟨ha,ij⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,(mem_filter.mp (hA ha)).2⟩
    have col := (mem_filter.mp hT).2
    change q < (univ.filter fun i => (i,j)∈S).card at col
    have h := Nat.mul_le_mul_left (q-1) (show q+1≤_ from col)
    have c := card_le_card incl
    have h1 : q-1+1=q := by omega
    have h4 : q-4+4=q := by omega
    have np : 1≤n := by nlinarith
    have hn1 := Nat.sub_add_cancel np
    nlinarith only [hn,h1,h4,hn1,c,h,near,congrArg (fun z => z*q) h1]
  have upper := capped_columns (t:=q-4) A G S hs cap
  change 2*(q-4+1)*(∑ i ∈ A, (R i).card)+2*G.card ≤ _ at upper
  rw [wt,size,show q-4+1=q-3 by omega,show q-4+2=q-2 by omega] at upper
  nlinarith only [upper,good]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

private theorem fifth_contradiction {q n H D D' : ℕ} (qbig : 26≤q) (hn : n+4=q*(q+1))
    (hH : H+4*q=q*q+4) (dsmall : D≤2)
    (h : 2*(q-3)*(q+1)*(H+D)+2*(H+D') ≤
      (H+D)*(H+D)-(H+D)+ n*((q-3)*(q-2))+2*D*(q-1)) : False := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le qbig
  have nE : n=r*r+53*r+698 := by nlinarith
  have HE : H=r*r+48*r+576 := by nlinarith
  rw [nE,HE,show 26+r-3=r+23 by omega,show 26+r-2=r+24 by omega,show 26+r-1=r+25 by omega] at h
  have c := Nat.sub_add_cancel (Nat.le_mul_self (r*r+48*r+576+D))
  interval_cases D <;> nlinarith only [h,c,Nat.zero_le r,Nat.zero_le D']

/-- For the fifth deletion and every integer q at least 26, the unrestricted
weight cannot exceed the matching symmetric puncture of a prime-power plane. -/
theorem fifth_upper_exact {q n : ℕ} (qbig : 26≤q) (hn : n+4=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card+8*q ≤ q^3+2*q^2+3 := by
  classical
  by_contra! large
  let H := q*q+4-4*q
  have hH : H+4*q=q*q+4 := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left q qbig])
  have target : q*n+H≤S.card := by nlinarith [congrArg (fun z => q*z) hn]
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) target
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,sz,flip⟩ := transpose_matrix V hv
  have eW := sz.symm.trans he
  let row := fun (U : Finset (Fin n × Fin n)) (i : Fin n) =>
    (univ.filter fun j : Fin n => (i,j)∈U).card
  let D := ∑ i : Fin n, (q-row V i)
  let D' := ∑ i : Fin n, (q-row W i)
  obtain ⟨cap,_⟩ := fifth_degree_caps qbig hn hH V hv he
  obtain ⟨cap',_⟩ := fifth_degree_caps qbig hn hH W hw eW
  have bound := fifth_deficit qbig hn hH V hv he
  have high := degree_deficit_count (row V) ((OMA.R_oeis_a352801_R1.rowCount V).trans he) cap
  have high' := degree_deficit_count (row W) ((OMA.R_oeis_a352801_R1.rowCount W).trans eW) cap'
  have col : (univ.filter fun j => q<(univ.filter fun i => (i,j)∈V).card).card=H+D' := by
    convert high' using 1
    dsimp [row]
    simp_rw [flip]
  exact fifth_contradiction (D:=D) qbig hn hH bound
    (fifth_good qbig hn V hv cap high (deficient_count_le (row V) q) col)

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

private theorem fifth_at {n q H k t : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (he : S.card=q*n+H) (hq : 1≤q) (room : H+2*k≤n)
    (strict : (H+k)*(H+k)-(H+k)+n*(t*(t+1)) < 2*t*((q+1)*(H+k))) :
    (∑ i : Fin n,(q-(univ.filter fun j => (i,j)∈S).card))<k := by
  have cap (A : Finset (Fin n)) (sz : A.card=H+k) :
      (∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card)<(q+1)*(H+k) := by
    have r := rectangular_bound A S hs t
    rw [sz] at r
    by_contra! larger
    exact strict.not_ge ((Nat.mul_le_mul_left (2*t) larger).trans r)
  have d := deficit_of_selection _ hq (by omega : H+k≤n) (by omega)
    ((OMA.R_oeis_a352801_R1.rowCount S).trans he) cap
  omega

/-- Total deficit bounds near the fifth deletion, obtained from one integer tangent
and one selected submatrix size for each order. -/
theorem fifth_finite_deficit {n q H : ℕ} (hq : 2≤q) (hu : q≤25) (hn : n+4=q*(q+1))
    (hH : H+4*q=q*q+4) (S : Finset (Fin n × Fin n)) (hs : RectFree S) (he : S.card=q*n+H) :
    (∑ i : Fin n,(q-(univ.filter fun j => (i,j)∈S).card)) ≤
      match q with
      | 2 => 0
      | 3 => 1
      | 4 => 2
      | 5 => 4
      | 6 | 7 => 3
      | 8 | 9 => 4
      | 10 | 11 => 5
      | 12 | 13 => 6
      | 14 => 7
      | 15 => 8
      | 16 => 5
      | 17 | 18 => 4
      | _ => 3 := by
  interval_cases q
  · have N : n=2 := by omega
    have M : H=0 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=1) (t:=1) S hs he (by decide) (by decide) (by decide))
  · have N : n=8 := by omega
    have M : H=1 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=2) (t:=1) S hs he (by decide) (by decide) (by decide))
  · have N : n=16 := by omega
    have M : H=4 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=3) (t:=2) S hs he (by decide) (by decide) (by decide))
  · have N : n=26 := by omega
    have M : H=9 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=5) (t:=3) S hs he (by decide) (by decide) (by decide))
  · have N : n=38 := by omega
    have M : H=16 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=3) S hs he (by decide) (by decide) (by decide))
  · have N : n=52 := by omega
    have M : H=25 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=4) S hs he (by decide) (by decide) (by decide))
  · have N : n=68 := by omega
    have M : H=36 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=5) (t:=5) S hs he (by decide) (by decide) (by decide))
  · have N : n=86 := by omega
    have M : H=49 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=5) (t:=6) S hs he (by decide) (by decide) (by decide))
  · have N : n=106 := by omega
    have M : H=64 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=6) (t:=7) S hs he (by decide) (by decide) (by decide))
  · have N : n=128 := by omega
    have M : H=81 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=6) (t:=8) S hs he (by decide) (by decide) (by decide))
  · have N : n=152 := by omega
    have M : H=100 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=7) (t:=9) S hs he (by decide) (by decide) (by decide))
  · have N : n=178 := by omega
    have M : H=121 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=7) (t:=10) S hs he (by decide) (by decide) (by decide))
  · have N : n=206 := by omega
    have M : H=144 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=8) (t:=11) S hs he (by decide) (by decide) (by decide))
  · have N : n=236 := by omega
    have M : H=169 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=9) (t:=12) S hs he (by decide) (by decide) (by decide))
  · have N : n=268 := by omega
    have M : H=196 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=6) (t:=12) S hs he (by decide) (by decide) (by decide))
  · have N : n=302 := by omega
    have M : H=225 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=5) (t:=13) S hs he (by decide) (by decide) (by decide))
  · have N : n=338 := by omega
    have M : H=256 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=5) (t:=14) S hs he (by decide) (by decide) (by decide))
  · have N : n=376 := by omega
    have M : H=289 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=15) S hs he (by decide) (by decide) (by decide))
  · have N : n=416 := by omega
    have M : H=324 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=16) S hs he (by decide) (by decide) (by decide))
  · have N : n=458 := by omega
    have M : H=361 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=17) S hs he (by decide) (by decide) (by decide))
  · have N : n=502 := by omega
    have M : H=400 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=18) S hs he (by decide) (by decide) (by decide))
  · have N : n=548 := by omega
    have M : H=441 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=19) S hs he (by decide) (by decide) (by decide))
  · have N : n=596 := by omega
    have M : H=484 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=20) S hs he (by decide) (by decide) (by decide))
  · have N : n=646 := by omega
    have M : H=529 := by omega
    subst n
    subst H
    exact Nat.le_of_lt_succ (fifth_at (k:=4) (t:=21) S hs he (by decide) (by decide) (by decide))

theorem fifth_weak_deficit {n q H : ℕ} (hq : 7≤q) (hu : q≤25) (hn : n+4=q*(q+1))
    (hH : H+4*q=q*q+4) (S : Finset (Fin n × Fin n)) (hs : RectFree S) (he : S.card=q*n+H) :
    (∑ i : Fin n,(q-(univ.filter fun j => (i,j)∈S).card)) ≤ q-2 := by
  have b := fifth_finite_deficit (by omega : 2≤q) hu hn hH S hs he
  apply b.trans
  interval_cases q <;> norm_num

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801
private theorem support_tangent (d q : ℕ) : 2*q*d ≤ d*d-d+q*(q+1) := by
  by_cases hd : d = 0
  · simp [hd]
  have h : d ≤ d*d := by nlinarith
  have he := Nat.sub_add_cancel h
  by_cases hq : d ≤ q
  · nlinarith [Nat.sub_add_cancel hq, Nat.zero_le ((q-d)*(q-d+1))]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show q+1≤d by omega)
    subst d
    nlinarith [Nat.zero_le (k*k)]

theorem selected_columns {n : ℕ} (A R : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (hs : RectFree S) (t : ℕ) :
    2*t*(∑ j ∈ A,(R.filter fun i => (i,j)∈S).card) ≤
        A.card*A.card-A.card + R.card*(t*(t+1)) := by
  classical
  let C := fun j : Fin n => A.filter (fun i => (j,i)∈S)
  have paths : (∑ j ∈ R, (C j).offDiag.card) ≤ A.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      have h := mem_offDiag.mp hx
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hj ⟨l,a,b⟩ hl he
      change (i,k)=(a,b) at he
      cases he
      have u := mem_offDiag.mp (mem_sigma.mp hj).2
      have v := mem_offDiag.mp (mem_sigma.mp hl).2
      have jl : j=l := by
        by_contra hh
        exact hs j l i k hh u.2.2 ⟨(mem_filter.mp u.1).2,(mem_filter.mp u.2.1).2,
              (mem_filter.mp v.1).2,(mem_filter.mp v.2.1).2⟩
      subst l
      rfl
  have total : (∑ j ∈ R,(C j).card) =
      ∑ i ∈ A, (R.filter (fun j => (j,i)∈S)).card := by
    have hh (U : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] : (U.filter f).card = ∑ a ∈ U, if f a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f U)
    simp only [C,hh]
    rw [sum_comm]
  have ht := sum_le_sum (s := R) (fun j _  => support_tangent (C j).card t)
  simp only [offDiag_card] at paths
  simp only [← mul_sum, total,sum_add_distrib,sum_const,smul_eq_mul] at ht
  nlinarith only [paths,ht]

/-- The full rectangular upper bound from the heaviest k columns. -/
theorem supported_cap {n k t b d : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (R C : Finset (Fin n)) (supp : ∀ p ∈ S, p.1∈R ∧ p.2∈C)
    (avail : k ≤ C.card)
    (cut : k*k-k+R.card*(t*(t+1)) < 2*t*(b+1)) (floor : b < k*(d+1)) :
    S.card ≤ b+(C.card-k)*d := by
  classical
  let degree := fun j => (R.filter fun i => (i,j)∈S).card
  have bound (A : Finset (Fin n)) (sz : A.card=k) : (∑ j ∈ A,degree j) ≤ b := by
    have rect := selected_columns A R S hs t
    rw [sz] at rect
    by_contra! low
    have h := Nat.mul_le_mul_left (2*t) (show b+1≤_ from low)
    exact (not_lt_of_ge (h.trans rect)) cut
  let high := C.filter fun j => d < degree j
  have small : high.card < k := by
    by_contra! big
    obtain ⟨A,inside,sz⟩ := exists_subset_card_eq big
    have tot := sum_le_sum (s:=A) (fun j hj =>
      show d+1≤degree j from (mem_filter.mp (inside hj)).2)
    simp only [sum_const,smul_eq_mul,sz] at tot
    exact (not_lt_of_ge (tot.trans (bound A sz))) floor
  obtain ⟨A,hinc,hsub,sz⟩ := exists_subsuperset_card_eq (s:=high) (t:=C) (filter_subset _ _) small.le avail
  have extra := sum_le_sum (s:=C\A) (fun j hj => show degree j ≤ d by
    obtain ⟨hc,ha⟩ := mem_sdiff.mp hj
    by_contra! gt
    exact ha (hinc (mem_filter.mpr ⟨hc,gt⟩)))
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset hsub,sz] at extra
  have id := sum_sdiff hsub (f:=degree)
  have total : (∑ j ∈ C, degree j) = S.card := by
    obtain ⟨W,hw,sw,flip⟩ := transpose_matrix S hs
    have countW := OMA.R_oeis_a352801_R1.rowCount W
    simp_rw [flip] at countW
    rw [← sw] at countW
    rw [← countW]
    have eq (j : Fin n) : degree j = (univ.filter fun i => (i,j)∈S).card := by
      dsimp [degree]
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun ij => ⟨(supp _ ij).1,ij⟩⟩
    simp_rw [← eq]
    apply sum_subset (subset_univ _)
    intro j _ hj
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact hj (supp _ (mem_filter.mp hi).2).2
  have best := bound A sz
  omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- Remove one high-degree row and k of its neighbors, preserving all but at most
k+n−1 entries. Residual columns of the original neighborhood get a single entry each. -/
theorem heavy_row_trim {n k : ℕ} (hn : 2≤n) (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (x : Fin n) (hx : k≤(univ.filter (fun j => (x,j)∈S)).card) :
    ∃ (T : Finset (Fin n × Fin n)) (R C : Finset (Fin n)), RectFree T ∧ R.card=n-1 ∧
      C.card=n-k ∧ (∀ p∈T, p.1∈R ∧ p.2∈C) ∧ S.card≤T.card+k+(n-1) := by
  classical
  let V : Finset (Fin n) := univ.filter fun j => (x,j)∈S
  obtain ⟨K,hKV,hK⟩ := exists_subset_card_eq (s:=V) hx
  let R := univ.erase x
  let C := univ\K
  have hR : R.card=n-1 := by simp [R]
  have hC : C.card=n-k := by simp [C,card_sdiff_of_subset (subset_univ K),hK]
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset (Fin n)).card < univ.card by simp; omega)
  have hyx : y ≠ x := by simpa using hy
  let keep := S.filter fun p => p.1≠x ∧ p.2∉V
  let lost := S.filter fun p => p.1≠x ∧ p.2∈V
  let atrow (i : Fin n) : Fin n ↪ Fin n × Fin n := ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  let add := (V\K).map (atrow y)
  let T := keep ∪ add
  have old {i j : Fin n} (h : (i,j)∈T) (hj : j∉V) : (i,j)∈S := by
    rcases mem_union.mp h with hk | ha
    · exact (mem_filter.mp hk).1
    · obtain ⟨b,hb,e⟩ := mem_map.mp ha
      have eq : b=j := congrArg Prod.snd e
      exact (hj (eq ▸ (mem_sdiff.mp hb).1)).elim
  have single {i j : Fin n} (h : (i,j)∈T) (hj : j∈V) : i=y := by
    rcases mem_union.mp h with hk | ha
    · exact ((mem_filter.mp hk).2.2 hj).elim
    · obtain ⟨b,_,e⟩ := mem_map.mp ha
      exact (congrArg Prod.fst e).symm
  have free : RectFree T := by
    intro i b j l hib hjl occ
    obtain ⟨hij,hil,hbj,hbl⟩ := occ
    have hj : j∉V := fun h => hib ((single hij h).trans (single hbj h).symm)
    have hl : l∉V := fun h => hib ((single hil h).trans (single hbl h).symm)
    exact hs i b j l hib hjl ⟨old hij hj,old hil hl,old hbj hj,old hbl hl⟩
  have support (p) (hp : p∈T) : p.1∈R ∧ p.2∈C := by
    rcases mem_union.mp hp with hk | ha
    · obtain ⟨_,hi,hj⟩ := mem_filter.mp hk
      exact ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,mem_sdiff.mpr ⟨mem_univ _,fun h => hj (hKV h)⟩⟩
    · obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      exact ⟨mem_erase.mpr ⟨hyx,mem_univ _⟩,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hb).2⟩⟩
  have loss : lost.card ≤ R.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact mem_erase.mpr ⟨(mem_filter.mp hp).2.1,mem_univ _⟩
    · rintro ⟨i,j⟩ hij ⟨b,l⟩ hbl eq
      change i=b at eq
      subst b
      congr 1
      by_contra hne
      have u := mem_filter.mp hij
      have v := mem_filter.mp hbl
      exact hs i x j l u.2.1 hne ⟨u.1,v.1,(mem_filter.mp u.2.2).2,(mem_filter.mp v.2.2).2⟩
  have cover : S ⊆ (keep ∪ lost) ∪ V.map (atrow x) := by
    rintro ⟨i,j⟩ hij
    by_cases hi : i=x
    · subst i
      exact mem_union_right _ (mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩,rfl⟩)
    · apply mem_union_left
      by_cases hj : j∈V
      · exact mem_union_right _ (mem_filter.mpr ⟨hij,hi,hj⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hij,hi,hj⟩)
  have oldCount := (card_le_card cover).trans (card_union_le _ _)
  have upper := card_union_le keep lost
  rw [card_map] at oldCount
  have disj : Disjoint keep add := by
    refine disjoint_left.mpr ?_
    intro p hkeep hadd
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hadd
    exact (mem_filter.mp hkeep).2.2 (mem_sdiff.mp hb).1
  have hcount : T.card = keep.card+(V.card-k) := by
    rw [show T=keep∪add by rfl,card_union_of_disjoint disj]
    simp [add,card_sdiff_of_subset hKV,hK]
  rw [hR] at loss
  refine ⟨T,R,C,free,hR,hC,support,?_⟩
  have hk : k≤V.card := hx
  omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- A heavy row leaves too many entries in an (n−1)-by-(n−q−2) rectangle.
All constants below are witnesses to elementary inequalities checked in Lean. -/
theorem fifth_small_row_max {q n H : ℕ} (lo : 3≤q) (hi : q≤25) (hn : n+4=q*(q+1))
    (hH : H+4*q=q*q+4) (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (he : S.card=q*n+H) (x : Fin n) :
    (univ.filter fun j => (x,j)∈S).card ≤ q+1 := by
  classical
  by_contra! heavy
  obtain ⟨T,R,C,free,r,c,supp,total⟩ := heavy_row_trim (by nlinarith [Nat.mul_le_mul lo lo] : 2≤n) S hs x
    (show q+2 ≤ _ from heavy)
  have cert : ∃ k t b d : ℕ, k≤n-(q+2) ∧ k*k-k+(n-1)*(t*(t+1)) < 2*t*(b+1) ∧ b<k*(d+1) ∧
      b+(n-(q+2)-k)*d+(q+2)+(n-1)<q*n+H := by
    interval_cases q
    · have nn : n=8 := by omega
      have mm : H=1 := by omega
      rw [nn,mm]
      exact ⟨3,1,10,3,by decide,by decide,by decide,by decide⟩
    · have nn : n=16 := by omega
      have mm : H=4 := by omega
      rw [nn,mm]
      exact ⟨8,2,36,4,by decide,by decide,by decide,by decide⟩
    · have nn : n=26 := by omega
      have mm : H=9 := by omega
      rw [nn,mm]
      exact ⟨11,2,65,5,by decide,by decide,by decide,by decide⟩
    · have nn : n=38 := by omega
      have mm : H=16 := by omega
      rw [nn,mm]
      exact ⟨18,3,125,6,by decide,by decide,by decide,by decide⟩
    · have nn : n=52 := by omega
      have mm : H=25 := by omega
      rw [nn,mm]
      exact ⟨27,4,215,7,by decide,by decide,by decide,by decide⟩
    · have nn : n=68 := by omega
      have mm : H=36 := by omega
      rw [nn,mm]
      exact ⟨38,5,341,8,by decide,by decide,by decide,by decide⟩
    · have nn : n=86 := by omega
      have mm : H=49 := by omega
      rw [nn,mm]
      exact ⟨52,6,518,9,by decide,by decide,by decide,by decide⟩
    · have nn : n=106 := by omega
      have mm : H=64 := by omega
      rw [nn,mm]
      exact ⟨64,6,703,10,by decide,by decide,by decide,by decide⟩
    · have nn : n=128 := by omega
      have mm : H=81 := by omega
      rw [nn,mm]
      exact ⟨80,7,959,11,by decide,by decide,by decide,by decide⟩
    · have nn : n=152 := by omega
      have mm : H=100 := by omega
      rw [nn,mm]
      exact ⟨98,8,1273,12,by decide,by decide,by decide,by decide⟩
    · have nn : n=178 := by omega
      have mm : H=121 := by omega
      rw [nn,mm]
      exact ⟨119,9,1665,13,by decide,by decide,by decide,by decide⟩
    · have nn : n=206 := by omega
      have mm : H=144 := by omega
      rw [nn,mm]
      exact ⟨141,10,2114,14,by decide,by decide,by decide,by decide⟩
    · have nn : n=236 := by omega
      have mm : H=169 := by omega
      rw [nn,mm]
      exact ⟨166,11,2655,15,by decide,by decide,by decide,by decide⟩
    · have nn : n=268 := by omega
      have mm : H=196 := by omega
      rw [nn,mm]
      exact ⟨192,12,3263,16,by decide,by decide,by decide,by decide⟩
    · have nn : n=302 := by omega
      have mm : H=225 := by omega
      rw [nn,mm]
      exact ⟨221,13,3977,17,by decide,by decide,by decide,by decide⟩
    · have nn : n=338 := by omega
      have mm : H=256 := by omega
      rw [nn,mm]
      exact ⟨251,14,4768,18,by decide,by decide,by decide,by decide⟩
    · have nn : n=376 := by omega
      have mm : H=289 := by omega
      rw [nn,mm]
      exact ⟨284,15,5679,19,by decide,by decide,by decide,by decide⟩
    · have nn : n=416 := by omega
      have mm : H=324 := by omega
      rw [nn,mm]
      exact ⟨318,16,6677,20,by decide,by decide,by decide,by decide⟩
    · have nn : n=458 := by omega
      have mm : H=361 := by omega
      rw [nn,mm]
      exact ⟨355,17,7809,21,by decide,by decide,by decide,by decide⟩
    · have nn : n=502 := by omega
      have mm : H=400 := by omega
      rw [nn,mm]
      exact ⟨393,18,9038,22,by decide,by decide,by decide,by decide⟩
    · have nn : n=548 := by omega
      have mm : H=441 := by omega
      rw [nn,mm]
      exact ⟨434,19,10415,23,by decide,by decide,by decide,by decide⟩
    · have nn : n=596 := by omega
      have mm : H=484 := by omega
      rw [nn,mm]
      exact ⟨477,20,11923,24,by decide,by decide,by decide,by decide⟩
    · have nn : n=646 := by omega
      have mm : H=529 := by omega
      rw [nn,mm]
      exact ⟨517,20,13441,25,by decide,by decide,by decide,by decide⟩
  obtain ⟨k,t,b,d,ak,cut,fl,small⟩ := cert
  have cap := supported_cap (k:=k) (t:=t) (b:=b) (d:=d) T free R C supp
    (by rw [c];exact ak) (by rw [r];exact cut) fl
  rw [c] at cap
  omega

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

set_option maxHeartbeats 600000 in
/-- Excluding the fifth-deletion counterexample by counting the pairs of all
high rows, with a numeric condition on the two degree deficits. -/
theorem five_all_high_finish {q n H D D' : ℕ}
    (hq : 4 ≤ q) (hn : n+4=q*(q+1)) (hH : H+4*q=q*q+4)
    (gap : D*D+11*D+4 < 2*q+2*q*D+2*D')
    (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (rowhigh : (univ.filter fun i => q < (univ.filter fun j => (i,j)∈S).card).card = H+D)
    (rowcap : ∀ i, (univ.filter fun j => (i,j)∈S).card ≤ q+1)
    (rowlow : (univ.filter fun i => (univ.filter fun j => (i,j)∈S).card < q).card ≤ D)
    (colhigh : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card).card = H+D') : False := by
  classical
  let R := fun i : Fin n => univ.filter fun j : Fin n => (i,j)∈S
  let low := univ.filter fun i => (R i).card < q
  let high := univ.filter fun i => q < (R i).card
  let T := univ.filter fun j => q < (univ.filter fun i => (i,j)∈S).card
  let G := T \ low.biUnion R
  let A := high
  have hA : A ⊆ high := Subset.rfl
  have size : A.card = H+D := rowhigh
  have wt : (∑ i ∈ A, (R i).card) = (H+D)*(q+1) := by
    have w := sum_congr (s₂:=A) rfl (fun i hi => show (R i).card=q+1 by
      have h := (mem_filter.mp (hA hi)).2
      have h' := rowcap i
      change q < (R i).card at h
      change (R i).card ≤ q+1 at h'
      omega)
    simpa only [sum_const,smul_eq_mul,size] using w
  have bad : (low.biUnion R).card ≤ D*(q-1) := by
    calc
      _ ≤ ∑ i ∈ low, (R i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ low, (q-1) := sum_le_sum (fun i hi => by
        have h := (mem_filter.mp hi).2
        change (R i).card < q at h;omega)
      _ = low.card*(q-1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ rowlow
  have good : H+D' ≤ G.card+D*(q-1) := by
    have add := card_sdiff_add_card_inter T (low.biUnion R)
    have incl := card_le_card (inter_subset_right (s₁:=T) (s₂:=low.biUnion R))
    change T.card = H+D' at colhigh
    change H+D' ≤ (T \ low.biUnion R).card + _
    omega
  have cap (j : Fin n) (hj : j∈G) : (A.filter fun i => (i,j)∈S).card ≤ q-4 := by
    obtain ⟨hT,hnobad⟩ := mem_sdiff.mp hj
    have near := incident_neighborhood S hs (show 1≤q by omega) j (fun i hij => by
      change q ≤ (R i).card
      by_contra! h
      exact hnobad (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩,mem_filter.mpr ⟨mem_univ _,hij⟩⟩))
    have incl : (A.filter fun i => (i,j)∈S) ⊆
        ((univ.filter fun i => (i,j)∈S).filter fun i => q<(univ.filter fun l => (i,l)∈S).card) := by
      intro i hi
      obtain ⟨ha,ij⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ij⟩,(mem_filter.mp (hA ha)).2⟩
    have col := (mem_filter.mp hT).2
    change q < (univ.filter fun i => (i,j)∈S).card at col
    have h := Nat.mul_le_mul_left (q-1) (show q+1≤_ from col)
    have c := card_le_card incl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
    have qm1 : 4+k-1 = k+3 := by omega
    have qm4 : 4+k-4 = k := by omega
    rw [qm1] at near h
    rw [qm4]
    have NN : n=k*k+9*k+16 := by nlinarith only [hn]
    have N1 : n-1=k*k+9*k+15 := by omega
    rw [N1] at near
    nlinarith only [h,c,near]
  have upper := capped_columns (t:=q-4) A G S hs cap
  change 2*(q-4+1)*(∑ i ∈ A, (R i).card)+2*G.card ≤ _ at upper
  rw [wt,size] at upper
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  have HH : H=k*k+4*k+4 := by nlinarith only [hH]
  have NN : n=k*k+9*k+16 := by nlinarith only [hn]
  have qm4 : 4+k-4=k := by omega
  have qm1 : 4+k-1=k+3 := by omega
  have Hpos : 0 < H + D := by omega
  have le : H+D ≤ (H+D)*(H+D) := Nat.le_mul_of_pos_right _ Hpos
  have rem := Nat.sub_add_cancel le
  rw [HH,qm4] at upper
  conv at upper => rhs; rw [NN]
  rw [HH] at rem
  rw [HH,qm1] at good
  nlinarith only [upper,rem,good,gap]

/-- If the lower of the two deficits is at most q-2, the preceding
numeric condition is automatic for q≥7. -/
theorem five_all_high_gap {q D D' : ℕ} (hq : 7≤q) (hb : D≤q-2)
    (orient : D≤D') : D*D+11*D+4 < 2*q+2*q*D+2*D' := by
  have h1 : D+2≤q := by omega
  nlinarith [Nat.mul_le_mul_left D h1,Nat.mul_le_mul_left D hq]

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

theorem neighborhood_deficits_local {n q : ℕ} (S : Finset (Fin n × Fin n)) (hs : RectFree S)
    (hq : 1≤q) (A : Finset (Fin n))
    (hi : ∀ i ∈ A, q<(univ.filter fun j => (i,j)∈S).card) (j : Fin n) :
    (q-1)*(univ.filter fun i => (i,j)∈S).card + (A.filter fun i => (i,j)∈S).card ≤
      n-1 + ∑ i ∈ univ.filter (fun i => (i,j)∈S), (q-(univ.filter fun l => (i,l)∈S).card) := by
  classical
  let C := univ.filter (fun i => (i,j)∈S)
  let R := fun i : Fin n => univ.filter fun l : Fin n => (i,l)∈S
  have hj (i) (hi : i∈C) : j∈R i := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have bound : (∑ i ∈ C,((R i).erase j).card) ≤ (univ.erase j).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      have h := mem_erase.mp (mem_sigma.mp hp).2
      exact mem_erase.mpr ⟨h.1, mem_univ _⟩
    · rintro ⟨i,l⟩ hi ⟨k,v⟩ hk he
      change l=v at he
      subst v
      have u := mem_sigma.mp hi
      have w := mem_sigma.mp hk
      have lrow := mem_erase.mp u.2
      have lrow' := mem_erase.mp w.2
      have ik : i=k := by
        by_contra h
        exact hs i k l j h lrow.1 ⟨(mem_filter.mp lrow.2).2,(mem_filter.mp u.1).2,
          (mem_filter.mp lrow'.2).2,(mem_filter.mp w.1).2⟩
      subst k
      rfl
  have lo := sum_le_sum (s:=C) (fun i hiC => show q-1+(if i∈A then 1 else 0) ≤
      ((R i).erase j).card+(q-(R i).card) by
    rw [card_erase_of_mem (hj i hiC)]
    have pos := card_pos.mpr ⟨j,hj i hiC⟩
    by_cases hin : i∈A
    · have h : q<(R i).card := hi i hin
      rw [if_pos hin]; omega
    · rw [if_neg hin]; omega)
  have eq : C.filter (fun i => i∈A) = A.filter (fun i => (i,j)∈S) := by ext i; simp [C,and_comm]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,eq,Nat.cast_id] at lo
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  change (q-1)*C.card+_ ≤ n-1+∑ i ∈ C, (q-(R i).card)
  nlinarith only [lo,bound]


theorem restricted_defect_edges {n q : ℕ} (hq : 4≤q) (hn : n+4=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) (A B : Finset (Fin n))
    (ha : ∀ i∈A, q<(univ.filter fun j => (i,j)∈S).card)
    (hb : ∀ j∈B, q<(univ.filter fun i => (i,j)∈S).card) :
    (∑ j ∈ B,(A.filter fun i => (i,j)∈S).card) ≤
      (q-4)*B.card + (q-1)*(∑ i : Fin n,(q-(univ.filter fun j => (i,j)∈S).card)) := by
  classical
  let R := fun i : Fin n => univ.filter (fun j : Fin n => (i,j)∈S)
  let C := fun j : Fin n => univ.filter (fun i : Fin n => (i,j)∈S)
  let e := fun i => q-(R i).card
  have localBound (j) (hj : j∈B) : (A.filter fun i => (i,j)∈S).card ≤ q-4+∑ i∈C j,e i := by
    have near := neighborhood_deficits_local S hs (by omega : 1≤q) A ha j
    have dh := hb j hj
    have h := Nat.mul_le_mul_left (q-1) (show q+1≤_ from dh)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
    have N : n=k*k+9*k+16 := by nlinarith only [hn]
    have N1 : n-1=k*k+9*k+15 := by omega
    have qm1 : 4+k-1=k+3 := by omega
    have qm4 : 4+k-4=k := by omega
    rw [qm1,N1] at near
    rw [qm1] at h
    rw [qm4]
    change _ + _ ≤ _ + ∑ i∈C j,e i at near
    nlinarith only [near,h]
  have loss : (∑ j ∈ B,∑ i ∈ C j,e i) ≤ (q-1)*(∑ i,e i) := by
    calc
      _ ≤ ∑ j : Fin n,∑ i ∈ C j,e i := sum_le_sum_of_subset (subset_univ B)
      _ = ∑ i : Fin n,(R i).card*e i := by
        dsimp [C]
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simp [R]
      _ ≤ ∑ i : Fin n,(q-1)*e i := sum_le_sum fun i _ => by
        by_cases d : (R i).card < q
        · exact Nat.mul_le_mul_right _ (by omega)
        · have : e i=0 := Nat.sub_eq_zero_of_le (by omega)
          simp [this]
      _ = _ := (mul_sum ..).symm
  have bound := sum_le_sum localBound
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at bound
  rw [Nat.mul_comm (q-4)]
  exact bound.trans (Nat.add_le_add_left loss _)

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

theorem fifth_two (S : Finset (Fin 2 × Fin 2)) (hs : RectFree S) : S.card≤3 := by
  have a := rectangular_bound (univ : Finset (Fin 2)) S hs 1
  rw [OMA.R_oeis_a352801_R1.rowCount,card_univ,Fintype.card_fin] at a
  omega

theorem fifth_three (S : Finset (Fin 8 × Fin 8)) (hs : RectFree S) : S.card≤24 := by
  classical
  by_contra! large
  have hmin (i : Fin 8) : 3≤(univ.filter fun j => (i,j)∈S).card := by
    have cap := rectangular_bound (univ.erase i) S hs 2
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cap
    have add := sum_erase_add (univ : Finset (Fin 8)) (fun i => (univ.filter fun j => (i,j)∈S).card) (mem_univ i)
    rw [OMA.R_oeis_a352801_R1.rowCount] at add
    omega
  obtain ⟨T,ht,eqc,tr⟩ := transpose_matrix S hs
  have col (j : Fin 8) : (univ.filter fun i => (i,j)∈S).card ≤ 3 := by
    have near := column_neighborhood S hs (by decide : 1≤3) hmin j
    omega
  have w := sum_le_sum (s:=univ) fun j _ => col j
  have total := OMA.R_oeis_a352801_R1.rowCount T
  simp_rw [tr] at total
  simp only [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at w
  omega

private theorem transpose_subsum {n : ℕ} (S : Finset (Fin n × Fin n)) (A B : Finset (Fin n)) :
    (∑ i∈A,(B.filter fun j => (i,j)∈S).card) = ∑ j∈B,(A.filter fun i => (i,j)∈S).card := by
  classical
  have count (X : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
      (X.filter P).card = ∑ x∈X, if P x then 1 else 0 := by
    simpa only [Nat.cast_id] using (natCast_card_filter (R:=ℕ) P X)
  simp only [count]
  rw [sum_comm]

private theorem fifth_four_residual (S T : Finset (Fin 16 × Fin 16)) (hs : RectFree S) (ht : RectFree T)
    (tr : ∀ i j, (i,j)∈T ↔ (j,i)∈S)
    (cap : ∀ i,(univ.filter fun j => (i,j)∈S).card≤5)
    (D_eq : (∑ i : Fin 16, (4-(univ.filter fun j => (i,j)∈S).card))=2)
    (A_sz : (univ.filter fun i => 4<(univ.filter fun j => (i,j)∈S).card).card=6)
    (B_sz : 6≤(univ.filter fun j => 4<(univ.filter fun i => (i,j)∈S).card).card) : False := by
  classical
  let A := univ.filter (fun i => 4<(univ.filter fun j => (i,j)∈S).card)
  let B := univ.filter (fun j => 4<(univ.filter fun i => (i,j)∈S).card)
  have sa : A.card=6 := A_sz
  have sb : 6≤B.card := B_sz
  let w := fun j => (A.filter fun i => (i,j)∈S).card
  have inner := restricted_defect_edges (q:=4) (by decide) (by decide : 16+4=4*(4+1)) S hs A B
    (fun i hi => (mem_filter.mp hi).2) (fun j hj => (mem_filter.mp hj).2)
  rw [D_eq] at inner
  change (∑ j∈B, w j) ≤ (4-4)*B.card + (4-1)*2 at inner
  simp only [Nat.sub_self,zero_mul,zero_add] at inner
  have bound := selected_columns A Bᶜ T ht 2
  simp_rw [tr] at bound
  rw [transpose_subsum S A Bᶜ,sa,card_compl,Fintype.card_fin] at bound
  change 2*2*(∑ j ∈ Bᶜ,w j) ≤ 6*6-6+(16-B.card)*(2*(2+1)) at bound
  have total : (∑ j : Fin 16,w j)=30 := by
    change (∑ j∈univ,(A.filter fun i => (i,j)∈S).card)=30
    rw [←transpose_subsum]
    have id := sum_congr (s₂:=A) rfl fun i hi => show (univ.filter fun j => (i,j)∈S).card=5 by
      have lo := (mem_filter.mp hi).2
      change 4<(univ.filter fun j => (i,j)∈S).card at lo
      have up := cap i
      omega
    simpa [sa] using id
  have add := sum_add_sum_compl B w
  omega

theorem fifth_four (S : Finset (Fin 16 × Fin 16)) (hs : RectFree S) : S.card≤67 := by
  classical
  by_contra! larger
  let q := 4
  let H := 4
  let n := 16
  have hi : q≤25 := by decide
  have hn : n+4=q*(q+1) := by decide
  have hH : H+4*q=q*q+4 := by decide
  have want : q*n+H ≤ S.card := by dsimp [q,n,H]; omega
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) want
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin n × Fin n)) (i : Fin n) =>
    (univ.filter fun j : Fin n => (i,j)∈U).card
  let defect := fun (U : Finset (Fin n × Fin n)) => ∑ i : Fin n, (q-row U i)
  have dir (U T : Finset (Fin n × Fin n)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=q*n+H) (et : T.card=q*n+H)
      (tr : ∀ i j : Fin n, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    have cap := fifth_small_row_max (by decide : 3≤q) hi hn hH U hu eu
    have cap' := fifth_small_row_max (by decide : 3≤q) hi hn hH T ht et
    have ub : defect U ≤ 2 := fifth_finite_deficit (by decide : 2≤4) hi hn hH U hu eu
    have highU := degree_deficit_count (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈U).card).card = H + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    change _ = H+defect U at highU
    by_cases small : defect U ≤ 1
    · have gap : defect U*defect U+11*defect U+4 < 2*q+2*q*defect U+2*defect T := by
        change defect U*defect U+11*defect U+4 < 2*4+2*4*defect U+2*defect T
        rcases (show defect U=0 ∨ defect U=1 by omega) with g|g <;> rw [g] at order ⊢ <;> omega
      exact five_all_high_finish (by decide) hn hH gap U hu highU cap (deficient_count_le (row U) q) col
    · have two : defect U = 2 := by omega
      exact fifth_four_residual U T hu ht tr cap two (by rw [two] at highU; exact highU) (by rw [col]; dsimp [H]; omega)
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)

theorem fifth_six (S : Finset (Fin 38 × Fin 38)) (hs : RectFree S) : S.card≤243 := by
  classical
  by_contra! larger
  let q := 6
  let H := 16
  let n := 38
  have hi : q≤25 := by decide
  have hn : n+4=q*(q+1) := by decide
  have hH : H+4*q=q*q+4 := by decide
  have want : q*n+H ≤ S.card := by dsimp [q,n,H]; omega
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) want
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin n × Fin n)) (i : Fin n) =>
    (univ.filter fun j : Fin n => (i,j)∈U).card
  let defect := fun (U : Finset (Fin n × Fin n)) => ∑ i : Fin n, (q-row U i)
  have dir (U T : Finset (Fin n × Fin n)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=q*n+H) (et : T.card=q*n+H)
      (tr : ∀ i j : Fin n, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    have cap := fifth_small_row_max (by decide : 3≤q) hi hn hH U hu eu
    have cap' := fifth_small_row_max (by decide : 3≤q) hi hn hH T ht et
    have ub : defect U ≤ 3 := fifth_finite_deficit (by decide : 2≤6) hi hn hH U hu eu
    have highU := degree_deficit_count (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈U).card).card = H + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    have gap : defect U*defect U+11*defect U+4 < 2*q+2*q*defect U+2*defect T := by
      change defect U*defect U+11*defect U+4 < 12+12*defect U+2*defect T
      nlinarith only [order, Nat.mul_le_mul_left (defect U) ub,ub]
    exact five_all_high_finish (by decide) hn hH gap U hu highU cap (deficient_count_le (row U) q) col
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- If the tangent at 2 is exact, no selected column degree exceeds 3. -/
theorem tangent_two_exact {n : ℕ} (A : Finset (Fin n)) (S : Finset (Fin n × Fin n))
    (hs : RectFree S)
    (exactWt : A.card*A.card-A.card+n*6 ≤
        4*(∑ i ∈ A, (univ.filter fun j => (i,j)∈S).card)) (b : Fin n) :
    (A.filter fun i => (i,b)∈S).card ≤ 3 := by
  classical
  let C := fun j : Fin n => A.filter (fun i => (i,j)∈S)
  have paths : (∑ j : Fin n, (C j).offDiag.card) ≤ A.offDiag.card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      obtain ⟨_,hx⟩ := mem_sigma.mp hp
      have h := mem_offDiag.mp hx
      exact mem_offDiag.mpr ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.2.1).1,h.2.2⟩
    · rintro ⟨j,i,k⟩ hj ⟨l,a,b⟩ hl he
      change (i,k)=(a,b) at he
      cases he
      have u := mem_offDiag.mp (mem_sigma.mp hj).2
      have v := mem_offDiag.mp (mem_sigma.mp hl).2
      have jl : j=l := by
        by_contra hh
        exact hs i k j l u.2.2 hh ⟨(mem_filter.mp u.1).2,(mem_filter.mp v.1).2,
              (mem_filter.mp u.2.1).2,(mem_filter.mp v.2.1).2⟩
      subst l
      rfl
  have total : (∑ j : Fin n,(C j).card) =
      ∑ i ∈ A, ((univ : Finset (Fin n)).filter (fun j => (i,j)∈S)).card := by
    have hh (U : Finset (Fin n)) (f : Fin n → Prop) [DecidablePred f] :
        (U.filter f).card = ∑ a ∈ U, if f a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f U)
    simp only [C,hh]
    rw [sum_comm]
  by_contra! large
  have tg (j : Fin n) : 4*(C j).card + (if j=b then 1 else 0) ≤
      (C j).card*(C j).card-(C j).card+6 := by
    let d := (C j).card
    change 4*d+(if j=b then 1 else 0) ≤ d*d-d+6
    by_cases h : d≤3
    · have ne : j≠b := by rintro rfl; exact large.not_ge h
      rw [if_neg ne]
      interval_cases d <;> decide
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4≤d by omega)
      have hsub := Nat.sub_add_cancel (Nat.le_mul_self d)
      rw [hk] at hsub ⊢
      split <;> nlinarith only [hsub,Nat.zero_le (k*k),Nat.zero_le k]
  have ht := sum_le_sum (s:=univ) (fun j _ => tg j)
  simp only [offDiag_card] at paths
  simp only [sum_add_distrib,←mul_sum,total,sum_ite_eq',mem_univ,if_true,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  omega

set_option maxHeartbeats 800000 in
private theorem order26_oriented {D D' : ℕ} (S : Finset (Fin 26 × Fin 26)) (hs : RectFree S)
    (rowcap : ∀ i, (univ.filter fun j => (i,j)∈S).card ≤ 6)
    (hD : D=(∑ i : Fin 26, (5-(univ.filter fun j => (i,j)∈S).card)))
    (bd : D≤4) (order : D≤D')
    (rowhigh : (univ.filter fun i => 5 < (univ.filter fun j => (i,j)∈S).card).card=9+D)
    (colhigh : (univ.filter fun j => 5 < (univ.filter fun i => (i,j)∈S).card).card=9+D') : False := by
  classical
  by_cases small : D≤2
  · apply five_all_high_finish (q:=5) (H:=9) (D:=D) (D':=D') (by decide) (by decide) (by decide)
      _ S hs rowhigh rowcap _ colhigh
    · interval_cases D <;> omega
    · rw [hD]
      exact deficient_count_le _ 5
  let A := univ.filter fun i : Fin 26 => 5 < (univ.filter fun j => (i,j)∈S).card
  let B := univ.filter fun j : Fin 26 => 5 < (univ.filter fun i => (i,j)∈S).card
  let c := fun j : Fin 26 => (A.filter fun i => (i,j)∈S).card
  have hA : A.card=9+D := rowhigh
  have hB : B.card=9+D' := colhigh
  have wt : (∑ i ∈ A, (univ.filter fun j => (i,j)∈S).card)=6*(9+D) := by
    have eq := sum_congr (s₂:=A) rfl (fun i hi => show (univ.filter fun j => (i,j)∈S).card=6 by
      have w := rowcap i
      have v := (mem_filter.mp hi).2
      change 5<(univ.filter fun j => (i,j)∈S).card at v
      omega)
    simpa only [sum_const,smul_eq_mul,hA,Nat.mul_comm] using eq
  have total : (∑ j, c j) = 6*(9+D) := by
    rw [← wt]
    have cnt (T : Finset (Fin 26)) (f : Fin 26 → Prop) [DecidablePred f] :
        (T.filter f).card = ∑ i ∈ T, if f i then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ) f T)
    simp only [c,cnt]
    rw [sum_comm]
  have dcase : D=3 ∨ D=4 := by omega
  have tight : A.card*A.card-A.card+26*6 ≤ 4*(∑ i ∈ A,(univ.filter fun j => (i,j)∈S).card) := by
    rw [hA,wt]
    rcases dcase with rfl|rfl <;> decide
  have capj : ∀ j, c j≤3 := tangent_two_exact A S hs tight
  have high := restricted_defect_edges (q:=5) (by decide) (by decide) S hs A B
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hj => (mem_filter.mp hj).2)
  rw [← hD] at high
  change (∑ j ∈ B, c j) ≤ 1*B.card+4*D at high
  rw [one_mul] at high
  have rest := sum_le_sum (s:=univ \ B) (fun j _ => capj j)
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ B),card_univ,Fintype.card_fin] at rest
  have hsz := card_le_card (subset_univ B)
  simp only [card_univ,Fintype.card_fin] at hsz
  have sum := sum_sdiff (subset_univ B) (f:=c)
  rw [total] at sum
  omega


/-- A counting proof of the classical upper bound z(26)≤138. -/
theorem fifth_order26 (S : Finset (Fin 26 × Fin 26)) (hs : RectFree S) : S.card≤138 := by
  classical
  by_contra! large
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) (show 139≤S.card by omega)
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin 26 × Fin 26)) (i : Fin 26) =>
    (univ.filter fun j : Fin 26 => (i,j)∈U).card
  let defect := fun (U : Finset (Fin 26 × Fin 26)) => ∑ i : Fin 26, (5-row U i)
  have dir (U T : Finset (Fin 26 × Fin 26)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=139) (et : T.card=139)
      (tr : ∀ i j : Fin 26, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    have cap := fifth_small_row_max (q:=5) (H:=9) (by decide) (by decide) (by decide) (by decide) U hu eu
    have cap' := fifth_small_row_max (q:=5) (H:=9) (by decide) (by decide) (by decide) (by decide) T ht et
    have ub : defect U ≤ 4 := fifth_finite_deficit (q:=5) (H:=9) (by decide) (by decide) (by decide) (by decide) U hu eu
    have highU := degree_deficit_count (q:=5) (H:=9) (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (q:=5) (H:=9) (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => 5 < (univ.filter fun i => (i,j)∈U).card).card = 9 + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    exact order26_oriented U hu cap rfl ub order highU col
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)

end OMA.PuncturedPolarity

namespace OMA.PuncturedPolarity
open Finset OMA.S_oeis_a352801

/-- A counterexample can be thinned to the least possible violating weight. -/
theorem fifth_medium_upper {q n : ℕ} (lo : 6≤q) (hi : q≤25) (hn : n+4=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card+8*q ≤ q^3+2*q^2+3 := by
  classical
  by_contra! larger
  let H := q*q+4-4*q
  have hH : H+4*q=q*q+4 := Nat.sub_add_cancel (by nlinarith [Nat.mul_le_mul_left q lo])
  have want : q*n+H ≤ S.card := by nlinarith [congrArg (fun z => q*z) hn]
  obtain ⟨V,sub,he⟩ := exists_subset_card_eq (s:=S) want
  have hv : RectFree V := fun i k j l ik jl z => hs i k j l ik jl
    ⟨sub z.1,sub z.2.1,sub z.2.2.1,sub z.2.2.2⟩
  obtain ⟨W,hw,size,flip⟩ := transpose_matrix V hv
  have heW := size.symm.trans he
  let row := fun (U : Finset (Fin n × Fin n)) (i : Fin n) =>
    (univ.filter fun j : Fin n => (i,j)∈U).card
  let defect := fun (U : Finset (Fin n × Fin n)) => ∑ i : Fin n, (q-row U i)
  have dir (U T : Finset (Fin n × Fin n)) (hu : RectFree U) (ht : RectFree T)
      (eu : U.card=q*n+H) (et : T.card=q*n+H)
      (tr : ∀ i j : Fin n, (i,j)∈T ↔ (j,i)∈U) (order : defect U ≤ defect T) : False := by
    have cap := fifth_small_row_max (by omega : 3≤q) hi hn hH U hu eu
    have cap' := fifth_small_row_max (by omega : 3≤q) hi hn hH T ht et
    have highU := degree_deficit_count (row U) ((OMA.R_oeis_a352801_R1.rowCount U).trans eu) cap
    have highT := degree_deficit_count (row T) ((OMA.R_oeis_a352801_R1.rowCount T).trans et) cap'
    have col : (univ.filter fun j => q < (univ.filter fun i => (i,j)∈U).card).card = H + defect T := by
      convert highT using 1
      dsimp [row]
      simp_rw [tr]
    have gap : defect U * defect U+11*defect U+4 < 2*q+2*q*defect U+2*defect T := by
      by_cases seven : 7≤q
      · exact five_all_high_gap seven (fifth_weak_deficit seven hi hn hH U hu eu) order
      have six : q=6 := by omega
      subst q
      have up := fifth_finite_deficit (by decide : 2≤6) hi hn hH U hu eu
      change defect U ≤ 3 at up
      rcases (show defect U=0 ∨ defect U=1 ∨ defect U=2 ∨ defect U=3 by omega) with h|h|h|h <;>
        rw [h] at order ⊢ <;> omega
    exact five_all_high_finish (by omega : 4≤q) hn hH gap
      U hu highU cap (deficient_count_le (row U) q) col
  by_cases d : defect V ≤ defect W
  · exact dir V W hv hw he heW flip d
  · exact dir W V hw hv heW he (fun i j => (flip j i).symm) (Nat.le_of_not_ge d)

end OMA.PuncturedPolarity


namespace OMA.R_oeis_a352801_R1_H2_R1
open Finset OMA.S_oeis_a352801 OMA.PuncturedPolarity

/-- A symmetric packing after deleting matching rows and columns from the plane. -/
theorem punctured_family (q k n : ℕ) (hp : IsPrimePow q) (hk : k≤q+1)
    (hn : n+k=q*(q+1)) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧
      T.card+2*(k+1)*(q+1)=(q*(q+1)+1)*(q+1)+(if k=0 then 1 else 3*k) := by
  obtain ⟨G,sym,free,row,common,abs⟩ := singer_graph q hp
  have pick : ∃ U : Finset (Fin (q*(q+1)+1)), U.card=k+1 ∧
      (∑ i ∈ U, ∑ j ∈ U, if (i,j)∈G then 1 else 0 : ℕ)=(if k=0 then 1 else 3*k) := by
    by_cases z : k=0
    · subst k
      obtain ⟨a,ha⟩ := abs
      exact ⟨{a},by simp,by simp [-Finset.sum_boole,ha]⟩
    · simpa only [if_neg z] using all_selectors (Nat.le_of_lt hp.one_lt) (fun i j => (i,j)∈G) sym free row common abs k hk
  obtain ⟨U,size,count⟩ := pick
  obtain ⟨T,hT,hF,card⟩ := remove_indices U (show U.card+n=q*(q+1)+1 by omega) (fun i j => (i,j)∈G) sym
    (d:=q+1) (fun i => by simpa using row i) free
  exact ⟨T,hT,hF,by rw [size,count] at card; exact card⟩

/-- For one through three deletions the symmetric packing reaches the unrestricted maximum. -/
theorem first_three (q k n : ℕ) (hp : IsPrimePow q) (hk : k≤2) (hn : n+k=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card≤T.card := by
  have hq : 2≤q := hp.one_lt
  obtain ⟨T,st,ft,sz⟩ := punctured_family q k n hp (by omega) hn
  refine ⟨T,st,ft,?_⟩
  interval_cases k
  · have b := upper_one q n hq (by omega) S hs
    rw [OMA.R_oeis_a352801_R1.rowCount] at b
    simp only [if_true] at sz
    nlinarith
  · have b := upper_two q n hq hn S hs
    rw [OMA.R_oeis_a352801_R1.rowCount] at b
    norm_num at sz
    nlinarith
  · by_cases big : 4≤q
    · have b := upper_three q n big hn S hs
      rw [OMA.R_oeis_a352801_R1.rowCount] at b
      norm_num at sz
      nlinarith
    · interval_cases q
      · have z : n=4 := by omega
        subst n
        have h := OMA.R_oeis_a352801_R1.linearBound hs
        norm_num at h sz
        omega
      · have z : n=10 := by omega
        subst n
        have h := upper_ten S hs
        rw [OMA.R_oeis_a352801_R1.rowCount] at h
        norm_num at sz
        omega

/-- The fourth-deletion upper bound for every prime-power order, including
the previously tabulated small cases. -/
theorem fourth_upper {q n : ℕ} (hp : IsPrimePow q) (hn : n+3=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card + 6*q ≤ q^3+2*q^2+2 := by
  by_cases hq : 10 ≤ q
  · exact upper_four_exact hq hn S hs
  have low := hp.one_lt
  have target : q=2 ∨ q=3 ∨ q=4 ∨ q=5 ∨ q=7 ∨ q=8 ∨ q=9 := by
    have non : q≠6 := by rintro rfl; exact (by decide : ¬IsPrimePow 6) hp
    omega
  rcases target with rfl|rfl|rfl|rfl|rest
  · have h : n=3 := by omega
    subst n
    have := base_three_matrix S hs
    omega
  · have h : n=9 := by omega
    subst n
    have := base_nine_matrix S hs
    omega
  · have h : n=17 := by omega
    subst n
    have := base_seventeen_matrix S hs
    omega
  · have h : n=27 := by omega
    subst n
    have := five_four_exact S hs
    omega
  · exact small_four_exact rest hn S hs

/-- Conjecture 5 of Dybizbański, Dzido and Radziszowski (2013/2015):
the unrestricted maximum at order q²+q−3 is q³+2q²−6q+2.
A symmetric matrix attains that maximum. -/
theorem fourth_deletion_conjecture (q n : ℕ) (hp : IsPrimePow q) (hn : n+3=q*(q+1)) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧
      T.card + 6*q = q^3+2*q^2+2 ∧
      ∀ S : Finset (Fin n × Fin n), RectFree S → S.card ≤ T.card := by
  have hq := hp.one_lt
  obtain ⟨T, symm, free, wt⟩ := punctured_family q 3 n hp (by omega) hn
  have card : T.card + 6*q = q^3+2*q^2+2 := by norm_num at wt; nlinarith
  refine ⟨T, symm, free, card, fun S hs => ?_⟩
  have := fourth_upper hp hn S hs
  omega

/-- The unrestricted Zarankiewicz upper bound at five deletions for every
integer q at least two. Counts for small previously tabulated orders are reverified. -/
theorem fifth_upper_all {q n : ℕ} (low : 2≤q) (hn : n+4=q*(q+1))
    (S : Finset (Fin n × Fin n)) (hs : RectFree S) : S.card + 8*q ≤ q^3+2*q^2+3 := by
  by_cases big : 26 ≤ q
  · exact fifth_upper_exact big hn S hs
  by_cases med : 6 ≤ q
  · exact fifth_medium_upper med (by omega) hn S hs
  have target : q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases target with rfl|rfl|rfl|rfl
  · have h : n=2 := by omega
    subst n
    have := fifth_two S hs
    omega
  · have h : n=8 := by omega
    subst n
    have := fifth_three S hs
    omega
  · have h : n=16 := by omega
    subst n
    have := fifth_four S hs
    omega
  · have h : n=26 := by omega
    subst n
    have := fifth_order26 S hs
    omega

/-- At order q²+q−4 there is a symmetric rectangle-free matrix with the
unrestricted maximum number q³+2q²−8q+3 of entries equal to one. -/
theorem fifth_deletion_exact (q n : ℕ) (hp : IsPrimePow q) (hn : n+4=q*(q+1)) :
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧
      T.card + 8*q = q^3+2*q^2+3 ∧ ∀ S : Finset (Fin n × Fin n), RectFree S → S.card ≤ T.card := by
  have hq := hp.one_lt
  by_cases small : q=2
  · subst q
    have h : n=2 := by omega
    subst n
    let T : Finset (Fin 2 × Fin 2) := {(0,0),(0,1),(1,0)}
    have st : Symm T := by unfold Symm; decide +kernel
    have ft : RectFree T := by unfold RectFree; decide +kernel
    refine ⟨T,st,ft,by decide,?_⟩
    intro S hs
    simpa only [show T.card=3 by decide] using fifth_two S hs
  obtain ⟨T, symm, free, wt⟩ := punctured_family q 4 n hp (by omega) hn
  have card : T.card + 8*q = q^3+2*q^2+3 := by norm_num at wt; nlinarith
  refine ⟨T,symm,free,card,fun S hs => ?_⟩
  have := fifth_upper_all hq hn S hs
  omega

/-- Unresolved matrices inside the remaining punctured-plane bands are those
beating the symmetric witness constructed for that order. -/
def H1 : Prop := ∀ q k n : ℕ, IsPrimePow q → 5≤k → k≤q+1 → 6≤n → n+k=q*(q+1) →
  ∀ S : Finset (Fin n × Fin n), RectFree S →
    (q*(q+1)+1)*(q+1)+3*k < S.card+2*(k+1)*(q+1) →
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card≤T.card

/-- Orders outside all available projective-plane and punctured-plane windows. -/
def H2 : Prop := ∀ n : ℕ, 6≤n → (∀ q : ℕ, IsPrimePow q → n≠q*(q+1)+1) →
  (∀ q k : ℕ, IsPrimePow q → k≤q+1 → n+k≠q*(q+1)) →
  ∀ S : Finset (Fin n × Fin n), RectFree S →
    ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card≤T.card

theorem main : H1 → H2 → OMA.R_oeis_a352801_R1.H2 := by
  classical
  intro inside outside n hn noPlane S free
  by_cases window : ∃ q k : ℕ, IsPrimePow q ∧ k≤q+1 ∧ n+k=q*(q+1)
  · obtain ⟨q,k,prime,limit,order⟩ := window
    by_cases early : k ≤ 2
    · exact first_three q k n prime early order S free
    by_cases fourth : k = 3
    · subst k
      obtain ⟨T, symm, hT, _, best⟩ := fourth_deletion_conjecture q n prime order
      exact ⟨T,symm,hT,best S free⟩
    by_cases fifth : k = 4
    · subst k
      obtain ⟨T, symm, hT, _, best⟩ := fifth_deletion_exact q n prime order
      exact ⟨T,symm,hT,best S free⟩
    obtain ⟨T,symm,hT,wt⟩ := punctured_family q k n prime limit order
    rw [if_neg (by omega : k≠0)] at wt
    by_cases h : S.card ≤ T.card
    · exact ⟨T,symm,hT,h⟩
    · exact inside q k n prime (by omega) limit hn order S free (by omega)
  · exact outside n hn noPlane (fun q k prime bound he => window ⟨q,k,prime,bound,he⟩) S free

end OMA.R_oeis_a352801_R1_H2_R1
