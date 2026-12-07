import OMAReductions.R_oeis_a067992_R2_H2_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! In a first nonprimitive upward step with gcd four, its reduced denominator
cannot be an even number with at most two distinct prime divisors. This includes
all powers of two and all numbers of the form 2^a p^b with p an odd prime.
The counting inequality holds for every odd reduced numerator. -/

namespace OMA.FourDilation
open Finset
open scoped Classical

private theorem ceiling (p v : Nat) (hp : 0<p) :
    ∃ L, v ≤ p*L ∧ p*L<v+p ∧ ∀ j, p*j<v ↔ j<L := by
  let L := (v+p-1)/p
  have lo : v ≤ p*L := by
    have a := Nat.mod_add_div (v+p-1) p
    have b := Nat.mod_lt (v+p-1) hp
    dsimp [L];omega
  have hi : p*L<v+p := by
    have a := Nat.mod_add_div (v+p-1) p
    dsimp [L];omega
  refine ⟨L,lo,hi,?_⟩
  intro j
  constructor
  · intro h
    by_contra! h'
    have := Nat.mul_le_mul_left p h'
    omega
  · intro h
    have b := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at b
    omega

private theorem sieve_insert (s : Finset Nat) {p v L : Nat}
    (pp : p.Prime) (fresh : p∉s) (ps : ∀ q∈s,q.Prime)
    (cut : ∀ j,p*j<v ↔ j<L) :
    ((@Finset.filter Nat (fun x => ∀ r∈(insert p s), ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).card + ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range L))).card = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).card := by
  classical
  have free {q : Nat} (hq : q∈s) (j : Nat) : q∣p*j ↔ q∣j := by
    have ne : q≠p := fun h => fresh (h ▸ hq)
    rw [(ps q hq).dvd_mul]
    have nd : ¬q∣p := fun h => ne ((Nat.prime_dvd_prime_iff_eq (ps q hq) pp).mp h)
    simp [nd]
  have image : ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range L))).image (p*·) = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).filter (p∣·) := by
    ext k
    simp only [mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨j,⟨hj,away⟩,rfl⟩
      exact ⟨⟨(cut j).mpr hj,fun q hq d => away q hq ((free hq j).mp d)⟩,Nat.dvd_mul_right _ _⟩
    · rintro ⟨⟨hk,away⟩,j,rfl⟩
      exact ⟨j,⟨(cut j).mp hk,fun q hq d => away q hq ((free hq j).mpr d)⟩,rfl⟩
  have eq : (@Finset.filter Nat (fun x => ∀ r∈(insert p s), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)) = ((@Finset.filter Nat (fun x => ∀ r∈s, ¬r∣x) (fun _ => Classical.propDecidable _) (range v))).filter (fun j => ¬p∣j) := by
    ext j
    simp [and_left_comm,and_comm]
  have card := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h)] at card
  rw [eq,card,add_comm,Finset.card_filter_add_card_filter_not]

private theorem survivors_primeFactors (u v : Nat) (hu : 0<u) :
    (@Finset.filter Nat (fun x => ∀ r∈u.primeFactors, ¬r∣x) (fun _ => Classical.propDecidable _) (range v)) = (range v).filter (Nat.Coprime u) := by
  ext n
  simp only [mem_filter,mem_range]
  apply and_congr_right
  intro _
  constructor
  · intro ok
    by_contra h
    obtain ⟨p,hp,d1,d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ok p (Nat.mem_primeFactors.mpr ⟨hp,d1,hu.ne'⟩) d2
  · intro cop p h d
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors h,
      Nat.dvd_of_mem_primeFactors h,d⟩) cop

private theorem twos (v : Nat) :
    (@Finset.filter Nat (fun x => ∀ r∈({2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card=v/2 := by
  obtain ⟨L,hlo,hhi,cut⟩ := ceiling 2 v (by decide)
  have part := sieve_insert ∅ Nat.prime_two (by simp) (by simp) cut
  have same : (@Finset.filter Nat (fun x => ∀ r∈({2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card+L=v := by
    simp only [Finset.insert_empty,Finset.notMem_empty,false_implies,implies_true,Finset.filter_true_of_mem,Finset.card_range] at part
    convert part using 2
    apply congrArg Finset.card
    ext x
    simp
  omega

private theorem small_four (p v : Nat) (hp : p.Prime) (hne : p ≠ 2) (oddv : v%2=1) :
    4*(@Finset.filter Nat (fun x => ∀ r∈({p,2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range v)).card ≤
      (@Finset.filter Nat (fun x => ∀ r∈({p,2} : Finset Nat), ¬r∣x) (fun _ => Classical.propDecidable _) (range (4*v))).card := by
  obtain ⟨L,hlo,_,cut⟩ := ceiling p v hp.pos
  obtain ⟨M,_,_,cut'⟩ := ceiling p (4*v) hp.pos
  have m : M ≤ 4*L := by
    by_contra! e
    have bound := (cut' (4*L)).mpr e
    have scale := Nat.mul_le_mul_left 4 hlo
    rw [show p*(4*L)=4*(p*L) by ring] at bound
    omega
  have fresh : p∉({2}:Finset Nat) := by simpa using hne
  have prime : ∀ q∈({2}:Finset Nat),q.Prime := by simp [Nat.prime_two]
  have lin := sieve_insert ({2}:Finset Nat) hp fresh prime cut
  have big := sieve_insert ({2}:Finset Nat) hp fresh prime cut'
  rw [twos,twos] at lin big
  omega

/-- For a reduced denominator with at most one odd prime factor, the dilation
by four contradicts the strict inequality at a first nonprimitive move. -/
theorem four_count {u v : Nat} (hu : 0<u) (evenu : 2∣u) (oddv : v%2=1)
    (size : u.primeFactors.card ≤ 2) :
    2*((range v).filter (Nat.Coprime u)).card +
      2*((range v).filter (Nat.Coprime (4*u))).card ≤
      ((range (4*v)).filter (Nat.Coprime (4*u))).card := by
  have two : 2∈u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenu,hu.ne'⟩
  have same : (4*u).primeFactors=u.primeFactors := by
    rw [Nat.primeFactors_mul (by decide) hu.ne',show Nat.primeFactors 4={2} by exact Nat.primeFactors_prime_pow (k:=2) (by decide) Nat.prime_two]
    exact Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr two)
  have hpos : 0<4*u := by omega
  rw [←survivors_primeFactors u v hu,←survivors_primeFactors (4*u) v hpos,
    ←survivors_primeFactors (4*u) (4*v) hpos,same]
  by_cases e : u.primeFactors={2}
  · rw [e,twos,twos];omega
  · obtain ⟨p,hp⟩ : ∃ p,p∈u.primeFactors.erase 2 := by
      by_contra! he
      apply e
      ext p
      by_cases t : p=2
      · simp [t,two]
      · simpa [t] using (he p)
    have fresh : p≠2 := (Finset.mem_erase.mp hp).1
    have prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have one : (u.primeFactors.erase 2).card ≤ 1 := by rw [Finset.card_erase_of_mem two];omega
    have ss : u.primeFactors={p,2} := by
      ext q
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · intro hq
        by_cases t : q=2
        · exact Or.inr t
        · exact Or.inl ((Finset.card_le_one.mp one) q (Finset.mem_erase.mpr ⟨t,hq⟩) p hp)
      · rintro (rfl|rfl)
        · exact (Finset.mem_erase.mp hp).2
        · exact two
    rw [ss]
    have h := small_four p v prime fresh oddv
    omega

end OMA.FourDilation

namespace OMA.R_oeis_a067992_R2_H2_R1_H2_R1
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2 OMA.R_oeis_a067992_R2_H2_R1
open Finset

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2, 3} : Finset ℕ)

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    (¬ 2 ∣ (a n / 4) ∨ 2 < (a n / 4).primeFactors.card) → Nat.gcd (a n) (a (n+1)) ≠ 4

def H3 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ≠ 6

theorem main : H1 → H2 → H3 → OMA.R_oeis_a067992_R2_H2_R1.H2 := by
  intro small four six a n ha hg prim inc nd hp hq
  have noSmall := small a n ha hg prim inc nd hp hq
  have noSix := six a n ha hg prim inc nd hp hq
  have fourOther := four a n ha hg prim inc nd hp hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at noSmall ⊢
  intro which
  rcases which with e | e | e | e
  · exact noSmall (Or.inl e)
  · exact noSmall (Or.inr e)
  · let u := a n / 4
    let v := a (n+1) / 4
    have leftDiv := Nat.gcd_dvd_left (a n) (a (n+1))
    have rightDiv := Nat.gcd_dvd_right (a n) (a (n+1))
    rw [e] at leftDiv rightDiv
    have leftEq : a n = 4*u := (Nat.mul_div_cancel' leftDiv).symm
    have rightEq : a (n+1) = 4*v := (Nat.mul_div_cancel' rightDiv).symm
    have gr := And.intro ha hg
    have hup := positive gr n
    have hvp := positive gr (n+1)
    rw [leftEq] at hup
    rw [rightEq] at hvp
    have cop : Nat.Coprime u v := by
      have h := Nat.coprime_div_gcd_div_gcd (m := a n) (n := a (n+1)) (by omega)
      rwa [e] at h
    have ev : 2 ∣ u := by
      by_contra hn
      exact fourOther (Or.inl hn) e
    have sz : u.primeFactors.card ≤ 2 := by
      by_contra! hn
      exact fourOther (Or.inr hn) e
    have oddv : v % 2 = 1 := by
      by_contra hn
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) ev (by omega : 2 ∣ v) cop
    have lower := OMA.FourDilation.four_count (by omega : 0 < u) ev oddv sz
    have upper := refined_count gr prim (by decide : 1 < 4)
      (by omega : 0 < u) (by omega : 0 < v) leftEq rightEq
    omega
  · exact noSix e

end OMA.R_oeis_a067992_R2_H2_R1_H2_R1
