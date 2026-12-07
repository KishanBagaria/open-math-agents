import OMAReductions.R_oeis_a232210_R2_H1_R1
import Mathlib.Data.Nat.GCD.BigOperators

open Finset OMA.S_oeis_a232210 OMA.R_oeis_a232210_R2_H1_R1

namespace OMA.CoverDensity

/-- An ordinary order prime divisor forces at least that many cover members. -/
theorem ordinary_order_prime_lower {p cutoff r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (factor : r ∣ orderOf (10 : ZMod p)) (D : Finset ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 p k) :
    r ≤ D.card := by
  let m := orderOf (10 : ZMod (3*p))
  have h : (10:ℕ)^m ≡ 1 [MOD 3*p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [m]
  have reduced := h.of_dvd (dvd_mul_left p 3)
  have hpowers : (10:ZMod p)^m=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr reduced
  have full := factor.trans (orderOf_dvd_of_pow_eq_one hpowers)
  have c := append_cover_bound hp D valid cover [r] (by simpa) (by simpa [m] using full)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at c
  have := hr.two_le
  omega

/-- Distinct prime divisors of a fixed positive integer have product dividing it. -/
private theorem distinct_prime_product_dvd {N : ℕ} (S : Finset ℕ)
    (each : ∀ p∈S, p.Prime ∧ p∣N) : (∏ p∈S,p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h := each p (mem_insert_self ..)
    have sub (q) (hq : q ∈ S) := each q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q∈S,q) := Nat.Coprime.prod_right fun q hq =>
      h.1.coprime_iff_not_dvd.mpr fun dvd =>
        hp ((Nat.prime_dvd_prime_iff_eq h.1 (sub q hq).1).mp dvd ▸ hq)
    rw [prod_insert hp]
    exact cop.mul_dvd_of_dvd_of_dvd h.2 (ih sub)

/-- The product of all distinct prefixes in an arbitrary finite set of examples divides
one explicit integer determined solely by the common upper bound on cover size. -/
theorem covered_prefix_product (K : ℕ) (S : Finset ℕ)
    (each : ∀ p∈S, p.Prime ∧ ∃ (D : Finset ℕ) (cutoff : ℕ),
      D.card ≤ K ∧ (∀ q∈D, q.Prime ∧ Nat.Coprime 10 q) ∧
      (∀ k, cutoff<k → ∃ q∈D, q∣append3 p k)) :
    (∏ p∈S,p) ∣
    ∏ m ∈ (range (2^(K-1)+1)).filter (fun m =>
        0<m ∧ (m.primeFactorsList.map (fun q => q-1)).sum<K), (10^m-1) := by
  apply distinct_prime_product_dvd
  intro p hpS
  obtain ⟨hp,D,cutoff,size,valid,cover⟩ := each p hpS
  let m := orderOf (10:ZMod (3*p))
  have all := total_cover (fun q h => ⟨(valid q h).1.pos,(valid q h).2⟩) cover
  obtain ⟨q,hq,dq⟩ := all 0
  have qp : q=p := (Nat.prime_dvd_prime_iff_eq (valid q hq).1 hp).mp
    (by simpa [append3,threes] using dq)
  have cop := (valid p (qp ▸ hq)).2
  have pos : 0<m := (orbit_finite hp.pos cop).orderOf_pos
  have prod : m.primeFactorsList.prod=m := Nat.prod_primeFactorsList pos.ne'
  have cost := append_cover_bound hp D valid cover m.primeFactorsList
    (fun _ h => Nat.prime_of_mem_primeFactorsList h) (by rw [prod])
  have le : m ≤ 2^(K-1) := calc
    _ = m.primeFactorsList.prod := prod.symm
    _ ≤ _ := prod_cost _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hi : 1≤(10:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have h : (10:ℕ)^m ≡ 1 [MOD 3*p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [m]
  have dvd := (Nat.modEq_iff_dvd' hi).mp (h.symm.of_dvd (dvd_mul_left p 3))
  exact ⟨hp,dvd.trans (dvd_prod_of_mem (fun m => 10^m-1)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),pos,by omega⟩))⟩

end OMA.CoverDensity

#print axioms OMA.CoverDensity.covered_prefix_product
#print axioms OMA.CoverDensity.ordinary_order_prime_lower
