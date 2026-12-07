import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Prime.Infinite

namespace OMA.FixedMultipliers

/-- Every reduced residue class has a reduced subprogression on which the
first K multiples plus one are all nonsquarefree. -/
theorem obstruction_class (K M a : Nat) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ N r : Nat, 0 < N ∧ r.Coprime N ∧
      ∀ x : Nat, x ≡ r [MOD N] →
        x ≡ a [MOD M] ∧ ∀ k : Nat, 0 < k → k ≤ K → ¬Squarefree (1+k*x) := by
  induction K with
  | zero =>
    exact ⟨M,a,hM,ha,fun x hx => ⟨hx,by omega⟩⟩
  | succ K ih =>
    obtain ⟨n,b,hn,hb,old⟩ := ih
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max n (K+1)+1)
    have nq : n < q := by omega
    have kq : K+1 < q := by omega
    have cop (v : Nat) (hv : 0 < v) (h : v < q) : v.Coprime (q^2) := by
      apply Nat.Coprime.pow_right
      apply (hprime.coprime_iff_not_dvd.mpr (show ¬q∣v by
        intro d
        have := Nat.le_of_dvd hv d
        omega)).symm
    let : NeZero (q^2) := ⟨pow_ne_zero _ hprime.ne_zero⟩
    let u := ZMod.unitOfCoprime (K+1) (cop _ (by omega) kq)
    let v : ZMod (q^2) := -((u⁻¹ : (ZMod (q^2))ˣ) : ZMod (q^2))
    let r := Nat.chineseRemainder (cop n hn nq) b v.val
    have good : v.val.Coprime (q^2) := by
      apply (ZMod.isUnit_iff_coprime ..).mp
      rw [ZMod.natCast_zmod_val]
      exact (u⁻¹).isUnit.neg
    have both : r.val.Coprime (n*(q^2)) := by
      apply Nat.Coprime.mul_right
      · exact r.property.1.gcd_eq.trans hb
      · exact r.property.2.gcd_eq.trans good
    refine ⟨n*(q^2),r.val,Nat.mul_pos hn (pow_pos hprime.pos _),both,?_⟩
    intro x hx
    have xn : x ≡ b [MOD n] := (hx.of_dvd (dvd_mul_right ..)).trans r.property.1
    have xq : x ≡ v.val [MOD q^2] := (hx.of_dvd (dvd_mul_left ..)).trans r.property.2
    obtain ⟨first,prior⟩ := old x xn
    refine ⟨first,?_⟩
    intro k hk hle
    by_cases lt : k≤K
    · exact prior _ hk lt
    have fixed : k=K+1 := by omega
    subst k
    intro sf
    apply hprime.ne_one
    apply Nat.isUnit_iff.mp
    apply sf q
    rw [←pow_two,←ZMod.natCast_eq_zero_iff]
    have xc : (x : ZMod (q^2))=v := by
      exact ((ZMod.natCast_eq_natCast_iff ..).mpr xq).trans (ZMod.natCast_zmod_val _)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, xc, show ((K+1 : Nat) : ZMod (q^2)) = (u : ZMod (q^2)) from rfl]
    simp [v]

/-- Instantiating the first argument with Mathlib's
`Nat.forall_exists_prime_gt_and_modEq` gives the prime obstruction
in every reduced progression, beyond any prescribed lower bound. -/
theorem obstruction_primes_of_dirichlet
    (primes : ∀ (n : Nat) {q a : Nat}, q ≠ 0 → a.Coprime q →
      ∃ p > n, p.Prime ∧ p ≡ a [MOD q])
    (K M a B : Nat) (hM : 0 < M) (ha : a.Coprime M) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD M] ∧
      ∀ k : Nat, 0 < k → k ≤ K → ¬Squarefree (1+k*p) := by
  obtain ⟨N,r,hN,hr,bad⟩ := obstruction_class K M a hM ha
  obtain ⟨p,large,prime,con⟩ := primes B hN.ne' hr
  exact ⟨p,large,prime,bad p con⟩

end OMA.FixedMultipliers

#print axioms OMA.FixedMultipliers.obstruction_class
#print axioms OMA.FixedMultipliers.obstruction_primes_of_dirichlet
