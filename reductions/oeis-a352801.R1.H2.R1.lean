import OMAReductions.R_oeis_a352801_R1

/-!
Punctured prime-power orders in OEIS A352801.

The unrestricted extremal values at defects 1, 2, 3 are Theorems 2–4 of
Dybizbański, Dzido and Radziszowski, arXiv:1303.5475. Theorem 1.10 in
Andrew Kay's Efficient algorithms for the Zarankiewicz problem gives the
general unrestricted deletion principle. Here matching row/column deletions
in a polarity matrix preserve symmetry. A restricted row-pair count gives
the required upper bounds, including a one-entry interval at defect four
for q at least ten.

The Singer construction below is the upstream proof of oeis-a352801.R1.H1
by Dmitry Golubev, PR 207178.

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

/-- Four deletions: only packings above the symmetric construction still need a witness.
For q at least ten only the single specified count can survive. -/
def H1 : Prop := ∀ q n : ℕ, IsPrimePow q → 6≤n → n+3=q*(q+1) →
  ∀ S : Finset (Fin n × Fin n), RectFree S → q^3+2*q^2+2 < S.card+6*q →
  (10≤q → S.card+6*q=q^3+2*q^2+3) →
  ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card≤T.card

/-- Other orders: only packings which improve on every applicable punctured plane remain. -/
def H2 : Prop := ∀ n : ℕ, 6≤n → (∀ q : ℕ, IsPrimePow q → n≠q*(q+1)+1) →
  (∀ q k : ℕ, IsPrimePow q → k≤3 → n+k≠q*(q+1)) →
  ∀ S : Finset (Fin n × Fin n), RectFree S →
  (∀ q k : ℕ, IsPrimePow q → 4≤k → k≤q+1 → n+k=q*(q+1) →
    (q*(q+1)+1)*(q+1)+3*k < S.card+2*(k+1)*(q+1)) →
  ∃ T : Finset (Fin n × Fin n), Symm T ∧ RectFree T ∧ S.card≤T.card

theorem main : H1 → H2 → OMA.R_oeis_a352801_R1.H2 := by
  classical
  intro four other n hn notPlane S hs
  by_cases close : ∃ q k : ℕ, IsPrimePow q ∧ k≤3 ∧ n+k=q*(q+1)
  · obtain ⟨q,k,hp,hk,eq⟩ := close
    by_cases small : k≤2
    · exact first_three q k n hp small eq S hs
    have three : k=3 := by omega
    subst k
    have hq : 2≤q := hp.one_lt
    obtain ⟨T,st,ft,sz⟩ := punctured_family q 3 n hp (by omega) eq
    by_cases dominates : S.card≤T.card
    · exact ⟨T,st,ft,dominates⟩
    have above : q^3+2*q^2+2 < S.card+6*q := by norm_num at sz; nlinarith
    apply four q n hp hn eq S hs above
    intro ten
    have h := upper_four q n ten eq S hs
    rw [OMA.R_oeis_a352801_R1.rowCount] at h
    omega
  · by_cases witness : ∃ q k : ℕ, IsPrimePow q ∧ 4≤k ∧ k≤q+1 ∧ n+k=q*(q+1) ∧
        S.card+2*(k+1)*(q+1) ≤ (q*(q+1)+1)*(q+1)+3*k
    · obtain ⟨q,k,hp,low,up,eq,bound⟩ := witness
      obtain ⟨T,st,ft,sz⟩ := punctured_family q k n hp up eq
      rw [if_neg (by omega : k≠0)] at sz
      exact ⟨T,st,ft,by omega⟩
    · apply other n hn notPlane (fun q k hp hk eq => close ⟨q,k,hp,hk,eq⟩) S hs
      intro q k hp low up eq
      exact Nat.lt_of_not_ge (fun h => witness ⟨q,k,hp,low,up,eq,h⟩)
end OMA.R_oeis_a352801_R1_H2_R1
