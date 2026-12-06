import OMAReductions.R_oeis_a132794_R1

/-!
For an odd prime p, write p-1 = 2^b u with u odd. The test below depends
only on p. It can exclude every positive exponent of 2 at once, including
p = 7057 where u = 441 is a square. The residual argument of the totient
is (2^a-1)(p+2), so its totient is divisible by the totient of p+2.
-/
namespace OMA.R_oeis_a132794_R1_H2_R2

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

private lemma sig_mul {x y : ℕ} (hc : x.Coprime y) :
    sig (x*y) = sig x * sig y := by
  simp only [sig_eq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc

private lemma sig_prime {p : ℕ} (hp : p.Prime) : sig p = p+1 := by
  rw [sig_eq, ← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

private lemma residual {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    sig (2^a*p) - 2^a*p - 1 = (2^a-1)*(p+2) := by
  rw [sig_mul ((Nat.coprime_two_left.mpr ho).pow_left a), sig_prime hp]
  have hs := sig2 a
  rw [pow_succ] at hs
  have hx : 1 ≤ (2:ℕ)^a := Nat.one_le_two_pow
  have hsval : sig (2^a) = 2*2^a-1 := by omega
  have he : sig (2^a)*(p+1) = 2^a*p+1+(2^a-1)*(p+2) := by
    rw [hsval]
    have hx2 : 1 ≤ 2*(2:ℕ)^a := by omega
    zify [hx,hx2]
    ring
  omega

theorem prime_obstruction {a b p u d c : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : Odd u) (hf : p-1 = 2^b*u) (hc : c+u = 2*sig u)
    (hd : d ∣ c) (ht : d ∣ (p+2).totient) (h : T (2^(a+1)*p)) :
    d ∣ sig u + 1 := by
  let s := sig (2^(a+1)*p) - 2^(a+1)*p - 1
  have hds : p+2 ∣ s := by
    dsimp [s]
    rw [residual hp ho]
    exact dvd_mul_left _ _
  have hφ := ht.trans (Nat.totient_dvd_of_dvd hds)
  have hform : (2^(a+1)*p).totient = 2^(a+b)*u := by
    rw [Nat.totient_mul ((Nat.coprime_two_left.mpr ho).pow_left _), phi2,
      Nat.totient_prime hp, hf, pow_add, Nat.mul_assoc]
  have he := h.2
  change sig ((2^(a+1)*p).totient) = (2^(a+1)*p).totient + 1 + s.totient at he
  rw [hform, sig_mul ((Nat.coprime_two_left.mpr hu).pow_left _)] at he
  have hs := sig2 (a+b)
  rw [pow_succ] at hs
  have identity : 2^(a+b)*c = sig u+1+s.totient := by
    nlinarith only [he, congrArg (fun t : ℕ => t*sig u) hs,
      congrArg (fun t : ℕ => 2^(a+b)*t) hc]
  have hsum : d ∣ sig u+1+s.totient := by
    rw [← identity]
    exact dvd_mul_of_dvd_right hd _
  simpa using Nat.dvd_sub hsum hφ

theorem excludes_7057 (a : ℕ) : ¬ T (2^(a+1)*7057) := by
  intro h
  have ht : 3 ∣ (7057+2:ℕ).totient :=
    dvd_trans (by decide : 3 ∣ (13:ℕ).totient)
      (Nat.totient_dvd_of_dvd (by decide : 13 ∣ (7057+2:ℕ)))
  have hs : sig 441 = 741 := by decide +kernel
  have bad := prime_obstruction (a := a) (p := 7057) (b := 4) (u := 441)
    (c := 1041) (d := 3) (by norm_num) ⟨3528, rfl⟩ ⟨220, rfl⟩
    (by decide) (by rw [hs]; decide) (by decide) ht h
  rw [hs] at bad
  omega

/-- Composite odd parts. -/
def H1 : Prop := ∀ a m : ℕ, Odd m → 1 < m → ¬ m.Prime → ¬ T (2^(a+1)*m)

/-- Prime odd parts passing the exponent-independent divisibility test. -/
def H2 : Prop := ∀ a p b u : ℕ, p.Prime → Odd p → Odd u → p-1 = 2^b*u →
  (∀ c d : ℕ, c+u = 2*sig u → d ∣ c → d ∣ (p+2).totient → d ∣ sig u+1) →
  ¬ T (2^(a+1)*p)

theorem main : H1 → H2 → OMA.R_oeis_a132794_R1.H2 := by
  intro composite prime a m ha ho hm h
  cases a with
  | zero => omega
  | succ k =>
    by_cases hp : m.Prime
    · obtain ⟨b,u,hu,hf⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m-1 ≠ 0)
      exact prime k m b u hp ho hu hf
        (fun _ _ hc hd ht => prime_obstruction hp ho hu hf hc hd ht h) h
    · exact composite k m ho hm hp h

end OMA.R_oeis_a132794_R1_H2_R2
