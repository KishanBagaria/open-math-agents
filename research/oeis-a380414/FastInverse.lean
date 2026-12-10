import Xausa
import Mathlib.Data.Nat.Sqrt

namespace OMA.Xausa
open OMA.S_oeis_a380414

private def divisorPairs (t : ℕ) : List ℕ :=
  (List.range (t.sqrt+1)).flatMap fun d =>
    if 0 < d ∧ d ∣ t then [d, t/d] else []

private theorem divisor_mem {t d : ℕ} (ht : 0<t) (hd : d ∣ t) : d ∈ divisorPairs t := by
  obtain ⟨e, he⟩ := hd
  have dp : 0<d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  have ep : 0<e := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
  rcases Nat.le_sqrt_of_eq_mul he with small | small
  · apply List.mem_flatMap.mpr
    refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
    simp [dp, show d ∣ t from ⟨e,he⟩]
  · apply List.mem_flatMap.mpr
    refine ⟨e, List.mem_range.mpr (by omega), ?_⟩
    simp [ep,he,Nat.mul_div_cancel _ ep]

private def possiblePrimes (t : ℕ) : List ℕ :=
  ((divisorPairs t).dedup.map (·+1)).filter (fun p => (factors p).contains p)

private theorem support_mem {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ∈ possiblePrimes n.totient := by
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  have hd := Nat.totient_dvd_of_dvd dvd
  rw [Nat.totient_prime prime] at hd
  have hm := divisor_mem (Nat.totient_pos.mpr (Nat.pos_of_ne_zero nz)) hd
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨p-1,List.mem_dedup.mpr hm, by have := prime.two_le; omega⟩,
    List.contains_iff_mem.mpr (List.mem_toFinset.mp (factors_toFinset p ▸ prime.mem_primeFactors_self))⟩

/-- Choose the primes in the support, charging p−1 to the remaining totient. -/
private def candidates : List ℕ → ℕ → List ℕ
  | [], b => [b]
  | p::ps, b => candidates ps b ++
      (if (p-1) ∣ b then (candidates ps (b/(p-1))).map (p * ·) else [])

private theorem reconstruct (ps : List ℕ) (s : Finset ℕ) (k : ℕ)
    (inside : ∀ x∈s, x∈ps) (large : ∀ x∈s, 2≤x) :
    k * (∏ x∈s,x) ∈ candidates ps (k * ∏ x∈s,(x-1)) := by
  induction ps generalizing s with
  | nil =>
    have empty : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (inside x hx))
    simp [empty,candidates]
  | cons p ps ih =>
    by_cases mem : p∈s
    · let r := s.erase p
      have sub : ∀ x∈r,x∈ps := by
        intro x hx
        obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (inside x hx')).resolve_left hne
      have ih' := ih r sub (fun x hx => large x (Finset.mem_of_mem_erase hx))
      let b := k * ∏ x∈r,(x-1)
      have pay : k * (∏ x∈s,(x-1)) = b*(p-1) := by
        rw [← Finset.mul_prod_erase s (fun x : ℕ => x-1) mem]
        dsimp [b,r]; ring
      have value : k*(∏ x∈s,x) = p*(k*∏ x∈r,x) := by
        rw [← Finset.mul_prod_erase s (fun x : ℕ => x) mem]
        dsimp [r]; ring
      have hp : 0 < p-1 := by have := large p mem; omega
      rw [pay,value,candidates,if_pos (dvd_mul_left (p-1) b),Nat.mul_div_cancel _ hp]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih',rfl⟩)
    · apply List.mem_append_left
      apply ih _ _ large
      intro x hx
      exact (List.mem_cons.mp (inside x hx)).resolve_left (by rintro rfl; exact mem hx)

/-- The list of all natural inputs with totient t. Repeated entries are removed. -/
def totientPreimages (t : ℕ) : List ℕ :=
  if t=0 then [0] else
    ((candidates (possiblePrimes t) t).filter (fun m => phi m == t)).dedup

theorem mem_totientPreimages {t n : ℕ} : n ∈ totientPreimages t ↔ n.totient = t := by
  by_cases h : t=0
  · simp [totientPreimages,h]
  rw [totientPreimages,if_neg h,List.mem_dedup,List.mem_filter]
  simp only [beq_iff_eq,phi_eq]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  subst t
  have hc := reconstruct (possiblePrimes n.totient) n.primeFactors (n / ∏ x∈n.primeFactors, x)
    (fun _ hx => support_mem hx) (fun _ hx => (Nat.prime_of_mem_primeFactors hx).two_le)
  rw [← Nat.totient_eq_div_primeFactors_mul, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)] at hc
  exact hc

end OMA.Xausa
