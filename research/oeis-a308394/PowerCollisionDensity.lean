import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.PowerCollisions
open Finset

/-- The pair `(a,b)` is ordered with the larger base first, and its
    corresponding exponents `(x,y)` are indexed in increasing order. -/
def bases (X : ℕ) (e : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((range (X+1)) ×ˢ (range (X+1))).filter (fun z => 2 ≤ z.2 ∧ z.2 < z.1 ∧
    z.1^e.1 + z.2 = z.2^e.2 + z.1)

def exponents (K : ℕ) : Finset (ℕ × ℕ) :=
  ((range (K+1)) ×ˢ (range (K+1))).filter (fun e => 2 ≤ e.1 ∧ e.1 < e.2)

/-- Every quadruple with exponents at most `K` is counted with multiplicity. -/
def collisions (X K : ℕ) : ℕ := ∑ e ∈ exponents K, (bases X e).card

private lemma mem_exponents {K : ℕ} {e : ℕ × ℕ} :
    e ∈ exponents K ↔ 2 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ K := by
  simp [exponents]; omega

/-- Aggregate fixed-degree finite bounds and the uniform affine curve estimate
    without paying any height-dependent factor for fixed small degrees. -/
theorem collision_count_bound (X K D : ℕ) (hX : 1 ≤ X) (hD : 0 < D)
    (small : ℕ × ℕ → ℕ) (c : ℝ) (hc : 0 ≤ c)
    (finite : ∀ e ∈ exponents K, e.2 < D → (bases X e).card ≤ small e)
    (curve : ∀ e ∈ exponents K, D ≤ e.2 → ((bases X e).card : ℝ) ≤
      c * (e.2 : ℝ)^3 * (X : ℝ)^(1/(e.2 : ℝ)) * (Real.log X + e.2)) :
    (collisions X K : ℝ) ≤ (∑ e ∈ exponents D, (small e : ℝ)) +
      ((K : ℝ)+1)^2 * (c * (K : ℝ)^3 * (X : ℝ)^(1/(D : ℝ)) * (Real.log X + K)) := by
  classical
  let U : ℝ := c * (K : ℝ)^3 * (X : ℝ)^(1/(D : ℝ)) * (Real.log X + K)
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hl : 0 ≤ Real.log X := Real.log_nonneg hx
  have hu : 0 ≤ U := by dsimp [U]; positivity
  let S := (exponents K).filter (fun e => e.2 < D)
  let T := (exponents K).filter (fun e => ¬e.2 < D)
  have part : (collisions X K : ℝ) = (∑ e ∈ S, ((bases X e).card : ℝ)) +
      ∑ e ∈ T, ((bases X e).card : ℝ) := by
    simp only [collisions, Nat.cast_sum]
    exact (Finset.sum_filter_add_sum_filter_not ..).symm
  have hS : S ⊆ exponents D := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    have := mem_exponents.mp he
    apply mem_exponents.mpr
    omega
  have hT : T ⊆ ((range (K+1)) ×ˢ (range (K+1))) := by
    intro e he
    exact (mem_filter.mp (mem_filter.mp he).1).1
  have cardT : (T.card : ℝ) ≤ ((K : ℝ)+1)^2 := by
    have h := Finset.card_le_card hT
    simpa [card_product, pow_two] using (show (T.card : ℝ) ≤ (((range (K+1)) ×ˢ (range (K+1))).card : ℝ) by exact_mod_cast h)
  have smallSum : (∑ e ∈ S, ((bases X e).card : ℝ)) ≤ ∑ e ∈ exponents D, (small e : ℝ) := by
    calc
      _ ≤ ∑ e ∈ S, (small e : ℝ) := by
        apply sum_le_sum
        intro e he
        exact_mod_cast finite e (mem_filter.mp he).1 (mem_filter.mp he).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.cast_nonneg _)
  have largeSum : (∑ e ∈ T, ((bases X e).card : ℝ)) ≤ ((K : ℝ)+1)^2 * U := by
    calc
      _ ≤ ∑ _e ∈ T, U := by
        apply sum_le_sum
        intro e he
        obtain ⟨he,hd⟩ := mem_filter.mp he
        have low : D ≤ e.2 := by omega
        have hi := (mem_exponents.mp he).2.2
        have hi' : (e.2 : ℝ) ≤ K := by exact_mod_cast hi
        have ep : (1:ℝ)/(e.2:ℝ) ≤ 1/(D:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hD) (by exact_mod_cast low)
        have pow_le := Real.rpow_le_rpow_of_exponent_le hx ep
        apply (curve e he low).trans
        dsimp [U]
        gcongr
      _ = T.card * U := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cardT hu
  rw [part]
  exact add_le_add smallSum largeSum

end OMA.PowerCollisions

namespace OMA.PowerCollisions
open Finset

/-- Remove arbitrary exponent cutoffs above a proved height-dependent bound. -/
theorem collisions_le_truncation (X J K : ℕ)
    (cap : ∀ e : ℕ × ℕ, 2 ≤ e.1 → e.1 < e.2 → (bases X e).Nonempty → e.2 ≤ K) :
    collisions X J ≤ collisions X K := by
  have memE {k : ℕ} {e : ℕ × ℕ} : e ∈ exponents k ↔ 2 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ k := by
    simp [exponents]; omega
  unfold collisions
  by_cases h : J ≤ K
  · apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      obtain ⟨he,hlt,hle⟩ := memE.mp he
      exact memE.mpr ⟨he,hlt,hle.trans h⟩
    · simp
  · apply Eq.ge
    apply sum_subset
    · intro e he
      obtain ⟨ha,hb,hc⟩ := memE.mp he
      exact memE.mpr ⟨ha,hb,by omega⟩
    · intro e he hn
      obtain ⟨ha,hb,hc⟩ := memE.mp he
      by_contra! nonempty
      have low := cap e ha hb (card_pos.mp (by omega))
      exact hn (memE.mpr ⟨ha,hb,low⟩)

/-- The three named assumptions correspond respectively to a uniform
    logarithmic exponent cutoff, fixed-exponent finiteness, and the
    coefficient-independent degree-uniform bound for integral curves. -/
theorem collision_growth_of_curve_estimates (K : ℕ → ℕ) (L c : ℝ) (hc : 0 ≤ c)
    (hL : 0 ≤ L) (cap : ∀ X ≥ 3, ∀ e : ℕ × ℕ, 2 ≤ e.1 → e.1 < e.2 →
        (bases X e).Nonempty → e.2 ≤ K X)
    (log_cap : ∀ X ≥ 3, (K X : ℝ)+1 ≤ L * Real.log X)
    (fixed : ℕ × ℕ → ℕ)
    (finite : ∀ (X : ℕ) (e : ℕ × ℕ), 2 ≤ e.1 → e.1 < e.2 → (bases X e).card ≤ fixed e)
    (curve : ∀ X ≥ 3, ∀ e ∈ exponents (K X), ((bases X e).card : ℝ) ≤
      c * (e.2 : ℝ)^3 * (X : ℝ)^(1/(e.2 : ℝ)) * (Real.log X + e.2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X ≥ 3, ∀ J : ℕ, (collisions X J : ℝ) ≤ C * (X : ℝ)^ε := by
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
  let D := d + 1
  have hD : 0 < D := Nat.succ_pos d
  have hd' : (1:ℝ)/(D:ℝ) ≤ ε/2 := by simpa [D] using hd.le
  let M : ℝ := ∑ e ∈ exponents D, (fixed e : ℝ)
  let B : ℝ := c*L^5*(1+L)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let δ := ε/12
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨M+B*(1/δ)^6, ?_⟩
  intro X hX J
  have hx : 1 ≤ X := by omega
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hxpos : (0:ℝ) < X := by linarith
  have hl : 0 ≤ Real.log X := Real.log_nonneg hx'
  have ht : (collisions X J : ℝ) ≤ collisions X (K X) := by exact_mod_cast collisions_le_truncation X J (K X) (cap X hX)
  have hb := collision_count_bound X (K X) D hx hD fixed c hc (fun e he _ => by
    obtain ⟨_,h₀,h₁⟩ := mem_filter.mp he
    exact finite X e h₀ h₁) (fun e he _ => curve X hX e he)
  have hk := log_cap X hX
  have hk' : (K X : ℝ) ≤ L*Real.log X := by linarith
  have hpow : (X : ℝ)^(1/(D:ℝ)) ≤ (X:ℝ)^(ε/2) := Real.rpow_le_rpow_of_exponent_le hx' hd'
  have hone : (1:ℝ) ≤ (X:ℝ)^ε := Real.one_le_rpow hx' hε.le
  have hlog := Real.log_le_rpow_div hxpos.le hδ
  have ha : ((K X : ℝ)+1)^2 * (c*(K X : ℝ)^3*(X : ℝ)^(1/(D : ℝ))*(Real.log X+K X)) ≤
      B * (Real.log X)^6 * (X : ℝ)^(ε/2) := by
    calc
      _ ≤ (L*Real.log X)^2 * (c*(L*Real.log X)^3*(X : ℝ)^(ε/2)*(Real.log X+L*Real.log X)) := by gcongr
      _ = _ := by dsimp [B]; ring
  have absorb : (Real.log X)^6 * (X : ℝ)^(ε/2) ≤ (1/δ)^6*(X:ℝ)^ε := by
    calc
      _ ≤ (((X : ℝ)^δ)/δ)^6 * (X : ℝ)^(ε/2) := by gcongr
      _ = (1/δ)^6 * (((X : ℝ)^δ)^6 * (X : ℝ)^(ε/2)) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hxpos.le, ← Real.rpow_add hxpos]
        congr 2
        dsimp [δ]
        ring
  calc
    (collisions X J : ℝ) ≤ _ := ht.trans hb
    _ ≤ M+B*(Real.log X)^6*(X:ℝ)^(ε/2) := add_le_add (le_refl _) ha
    _ ≤ M*(X:ℝ)^ε+B*((1/δ)^6*(X:ℝ)^ε) := by
      rw [mul_assoc B]
      gcongr
      exact le_mul_of_one_le_right hM hone
    _ = _ := by ring

end OMA.PowerCollisions

namespace OMA.PowerCollisions

/-- An explicit way to absorb the normalized logarithm appearing in Lemma 3.4
    of Bugeaud--Luca. -/
theorem bounded_log_feedback {T A C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C)
    (h : T ≤ A+C*Real.log (max 3 (2*T))) : T ≤ 2*A+2+8*C^2 := by
  have positive : 0 ≤ max 3 (2*T) := by positivity
  have hlog := Real.log_le_rpow_div positive (show (0:ℝ)<1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at hlog
  have hs := Real.sq_sqrt positive
  have hm : max 3 (2*T) ≤ 3+2*T := max_le (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_left hlog hc
  nlinarith [sq_nonneg (Real.sqrt (max 3 (2*T))/2 - 2*C)]

/-- The real logarithms of the integer bases are `la, lb`.  The possible
    replacement of `b=2` by height three is accounted for by `lbH`.
    The sixth argument is the strict power ordering in logarithmic form.
    The final argument is the result of applying the two-log estimate to
    `b^y/a^x - 1` and bounding its absolute value by `a^(1-x)`. -/
theorem normalized_exponents {x y la lb lbH C L₀ R : ℝ} (hla : 0 < la)
    (hlb : 0 < lb) (hH : lb ≤ lbH) (hc : 0 ≤ C) (hx : 0 ≤ x)
    (hpow : y*lb ≤ x*la) (hfloor : 1/lb ≤ L₀) (hratio : lbH/lb ≤ R)
    (matveev : (x-1)*la ≤ C*la*lbH *
      Real.log (max 3 (x/lbH + y/la))) :
    x ≤ (2*L₀+2+8*(C*R)^2)*lb ∧ y ≤ (2*L₀+2+8*(C*R)^2)*la := by
  let T := x/lb
  have ht : 0 ≤ T := div_nonneg hx hlb.le
  have hHpos := hlb.trans_le hH
  have hr : 0 ≤ R := (div_nonneg hHpos.le hlb.le).trans hratio
  have h1 : y/la ≤ T := (div_le_div_iff₀ hla hlb).mpr hpow
  have h2 : x/lbH ≤ T := div_le_div_of_nonneg_left hx hlb hH
  have hmax : max (3:ℝ) (x/lbH+y/la) ≤ max 3 (2*T) := by
    apply max_le_max_left
    linarith
  have hlog := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) (le_max_left _ _)) hmax
  have logpos : 0 ≤ Real.log (max 3 (2*T)) := Real.log_nonneg (le_trans (by norm_num : (1:ℝ)≤3) (le_max_left _ _))
  have reduced : x-1 ≤ C*lbH*Real.log (max 3 (2*T)) := by
    apply (le_of_mul_le_mul_right (a:=la) (by
      calc
        (x-1)*la ≤ C*la*lbH*Real.log (max 3 (x/lbH+y/la)) := matveev
        _ ≤ C*la*lbH*Real.log (max 3 (2*T)) := by gcongr
        _ = _ := by ring) hla)
  have tbound : T ≤ L₀+C*R*Real.log (max 3 (2*T)) := by
    have hred := div_le_div_of_nonneg_right reduced hlb.le
    have hratio' : C*(lbH/lb)*Real.log (max 3 (2*T)) ≤ C*R*Real.log (max 3 (2*T)) := by gcongr
    dsimp [T] at *
    rw [sub_div] at hred
    have hrw : (C*lbH*Real.log (max 3 (2*(x/lb))))/lb = C*(lbH/lb)*Real.log (max 3 (2*(x/lb))) := by ring
    rw [hrw] at hred
    linarith
  have bound := bounded_log_feedback ht (mul_nonneg hc hr) tbound
  exact ⟨(div_le_iff₀ hlb).mp bound, (div_le_iff₀ hla).mp (h1.trans bound)⟩

end OMA.PowerCollisions

namespace OMA.PowerCollisions

/-- Specialization of the real two-log estimate to an actual power collision,
    including allowance for the logarithmic height of base 2. -/
theorem exponents_of_linear_forms {a b x y : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (collision : a^x + b = b^y + a) (C : ℝ) (hc : 0 ≤ C)
    (linear_forms : -(C*Real.log a*Real.log (max 3 (b:ℝ)) *
        Real.log (max 3 ((x:ℝ)/Real.log (max 3 (b:ℝ))+(y:ℝ)/Real.log a))) ≤
        Real.log |(b:ℝ)^y/(a:ℝ)^x-1|) :
    let L := 2/Real.log 2+2+8*(C*(Real.log 3/Real.log 2))^2
    (x:ℝ) ≤ L*Real.log b ∧ (y:ℝ) ≤ L*Real.log a := by
  have hab : (b:ℝ) < a := by exact_mod_cast hba
  have hbt : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hapos : (0:ℝ) < a := by linarith
  have hbpos : (0:ℝ) < b := by linarith
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have logb := Real.log_le_log (by norm_num : (0:ℝ)<2) hbt
  have lba := Real.log_le_log hbpos hab.le
  have lbo : 0 < Real.log b := log2.trans_le logb
  have lao : 0 < Real.log a := lbo.trans_le lba
  have c : (a:ℝ)^x+(b:ℝ)=(b:ℝ)^y+(a:ℝ) := by exact_mod_cast collision
  have ppos : (0:ℝ) < (a:ℝ)^x := pow_pos hapos _
  have haX : (b:ℝ)^y < (a:ℝ)^x := by linarith
  have horder := Real.log_le_log (pow_pos hbpos y) haX.le
  rw [Real.log_pow, Real.log_pow] at horder
  have hdiff : |(b:ℝ)^y/(a:ℝ)^x-1|=((a:ℝ)-b)/(a:ℝ)^x := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one ppos).mpr haX.le))]
    field_simp
    linarith
  have hleft := linear_forms
  rw [hdiff, Real.log_div (by linarith : (a:ℝ)-b≠0) ppos.ne', Real.log_pow] at hleft
  have hdlog := Real.log_le_log (sub_pos.mpr hab) (show (a:ℝ)-b ≤ a by linarith)
  have hmax := Real.log_le_log hbpos (le_max_right (3:ℝ) b)
  have hr : Real.log (max 3 (b:ℝ))/Real.log b ≤ Real.log 3/Real.log 2 := by
    rcases le_total (3:ℝ) b with h|h
    · rw [max_eq_right h, div_self lbo.ne']
      exact (one_le_div log2).mpr (Real.log_le_log (by norm_num) (by norm_num))
    · rw [max_eq_left h]
      exact div_le_div_of_nonneg_left log3.le log2 logb
  have bound := normalized_exponents lao lbo hmax hc (Nat.cast_nonneg x) horder
      (one_div_le_one_div_of_le log2 logb) hr (by linarith)
  simpa [div_eq_mul_inv, mul_assoc] using bound

end OMA.PowerCollisions

namespace OMA.PowerCollisions
open Finset

/-- For positive collisions, the larger base necessarily has the smaller
    exponent. Thus `exponents` includes every possible order. -/
theorem ordered_exponents {a b x y : ℕ} (hba : b<a) (hb : 2≤b) (hx : 2≤x)
    (hit : a^x+b=b^y+a) : x<y := by
  by_contra! h
  have hpy := Nat.pow_le_pow_right (by omega : 0<b) h
  have hxy : a^x+b ≤ b^x+a := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hx
  have hj' : x=(j+1)+1 := by omega
  rw [hj', pow_succ, pow_succ] at hxy
  have hcomp : b^(j+1)≤a^(j+1) := Nat.pow_le_pow_left hba.le _
  have ha : a≤a^(j+1) := by simpa using Nat.pow_le_pow_right (by omega : 0<a) (show 1≤j+1 by omega)
  have m := Nat.mul_le_mul_right b hcomp
  have Z : (a:ℤ)^ (j+1)*a + b ≤ (b:ℤ)^(j+1)*b+a := by exact_mod_cast hxy
  have Zm : (b:ℤ)^(j+1)*b ≤ (a:ℤ)^(j+1)*b := by exact_mod_cast m
  have Zha : (a:ℤ) ≤ (a:ℤ)^(j+1) := by exact_mod_cast ha
  have Zab : (b:ℤ)<a := by exact_mod_cast hba
  have Zb : (2:ℤ)≤b := by exact_mod_cast hb
  nlinarith [mul_pos (sub_pos.mpr Zab) (show 0<(a:ℤ)^(j+1)-1 by linarith)]

/-- The subpolynomial count follows from the rational linear-form inequality
    of Bugeaud--Luca, fixed-exponent finiteness of Mignotte--Pethő, and the
    affine curve estimate of Castryck--Cluckers--Dittmann--Nguyen. The deep
    results are explicit hypotheses in this formal companion. -/
theorem collision_growth_of_published_inputs (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (linear_forms : ∀ (a b x y : ℕ), 2 ≤ b → b < a → 2 ≤ x → x < y → a^x+b=b^y+a →
      -(C*Real.log a*Real.log (max 3 (b:ℝ)) *
        Real.log (max 3 ((x:ℝ)/Real.log (max 3 (b:ℝ))+(y:ℝ)/Real.log a))) ≤
        Real.log |(b:ℝ)^y/(a:ℝ)^x-1|)
    (finite : ∀ e : ℕ × ℕ, ∃ M : ℕ, ∀ X, 2 ≤ e.1 → e.1 < e.2 → (bases X e).card ≤ M)
    (curve : ∀ X ≥ 3, ∀ e : ℕ × ℕ, 2 ≤ e.1 → e.1 < e.2 → ((bases X e).card : ℝ) ≤
      c*(e.2:ℝ)^3*(X:ℝ)^(1/(e.2:ℝ))*(Real.log X+e.2)) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (X : ℕ), 3 ≤ X → ∀ J : ℕ, (collisions X J : ℝ) ≤ A*(X:ℝ)^ε := by
  classical
  choose M hM using finite
  let A : ℝ := 2/Real.log 2+2+8*(C*(Real.log 3/Real.log 2))^2
  let K (X : ℕ) := ⌊A*Real.log X⌋₊
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply collision_growth_of_curve_estimates K (A+1/Real.log 2) c hc (by positivity) _ _ M _ _ ε hε
  · intro X _ e h₁ h₂ hne
    obtain ⟨⟨a,b⟩,hm⟩ := hne
    obtain ⟨hp,hb,hab,he⟩ := mem_filter.mp hm
    have hax : a ≤ X := by have := mem_range.mp (mem_product.mp hp).1; omega
    have hh := exponents_of_linear_forms hb hab he C hC (linear_forms a b e.1 e.2 hb hab h₁ h₂ he)
    apply Nat.le_floor
    exact hh.2.trans (mul_le_mul_of_nonneg_left (Real.log_le_log
      (by exact_mod_cast (by omega : 0<a)) (by exact_mod_cast hax)) hA)
  · intro X hX
    have hlg : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ X by omega))
    have hx : 0 ≤ Real.log X := log2.le.trans hlg
    have hfl : (K X : ℝ) ≤ A*Real.log X := Nat.floor_le (mul_nonneg hA hx)
    have h1 : 1 ≤ (1/Real.log 2)*Real.log X := by
      rw [one_div, ← div_eq_inv_mul]
      exact (one_le_div log2).mpr hlg
    nlinarith
  · intro X e he hlt
    exact hM e X he hlt
  · intro X hX e he
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp he
    exact curve X hX e h₁ h₂

end OMA.PowerCollisions

namespace OMA.PowerCollisions
open Finset

/-- Count distinct larger prime partners for coupled predecessor equations
    whose smaller-base predecessor exponents are bounded by K. -/
theorem prime_partner_bound {p K : ℕ} (hp : 1 < p) (T : Finset ℕ)
    (data : ∀ q ∈ T, q.Prime ∧ p < q ∧
      ∃ r h : ℕ, 0 < r ∧ r ≤ K ∧ p^r = q*h+1) :
    T.card ≤ ∑ j ∈ range K, (j+1) := by
  let f (j : ℕ) := p^(j+1)-1
  have fpos (j : ℕ) : 0 < f j := by
    have hh : p ≤ p^(j+1) := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ j+1 by omega)
    dsimp [f]
    omega
  have hd : (∏ q ∈ T, q) ∣ (∏ j ∈ range K, f j) := by
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (data q hq).1.prime
    · intro q hq
      obtain ⟨r,h,hr,hK,he⟩ := (data q hq).2.2
      have hdiv : q ∣ f (r-1) := by
        refine ⟨h, ?_⟩
        dsimp [f]
        rw [show r-1+1=r by omega, he]
        omega
      exact hdiv.trans (Finset.dvd_prod_of_mem f (Finset.mem_range.mpr (by omega)))
  have hlow : p^T.card ≤ ∏ q ∈ T, q := by
    simpa using (Finset.prod_le_prod' (s := T) (f := fun _ => p) (g := fun q => q)
      (fun q hq => (data q hq).2.1.le))
  have heq (k : ℕ) : (∏ j ∈ range k, p^(j+1)) = p^(∑ j ∈ range k, (j+1)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ, sum_range_succ, ih, ← pow_add]
  have hhigh : (∏ j ∈ range K, f j) ≤ p^(∑ j ∈ range K, (j+1)) := by
    rw [← heq]
    exact Finset.prod_le_prod' (fun j _ => Nat.sub_le _ _)
  exact (Nat.pow_le_pow_iff_right hp).mp (hlow.trans ((Nat.le_of_dvd (Finset.prod_pos (fun j _ => fpos j)) hd).trans hhigh))

end OMA.PowerCollisions
