import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Finset
namespace JacobiParity

def pref (d n : ℕ) : ℤ := ∑ i ∈ range n, jacobiSym ((i+1 : ℕ) : ℤ) d

@[simp] theorem pref_zero (d : ℕ) : pref d 0 = 0 := by simp [pref]

theorem pref_succ (d n : ℕ) : pref d (n+1) = pref d n + jacobiSym ((n+1 : ℕ) : ℤ) d := by
  exact sum_range_succ _ _

theorem mirror {d : ℕ} (hd : d%4=3) (i : ℕ) (hi : i ≤ d) :
    jacobiSym ((d-i : ℕ) : ℤ) d = -jacobiSym (i : ℤ) d := by
  rw [Nat.cast_sub hi]
  have w : jacobiSym ((d:ℤ)-i) d = jacobiSym (-(i:ℤ)) d := by
    apply jacobiSym.mod_left'
    rw [sub_eq_add_neg, Int.add_emod]
    simp
  rw [w, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hd, neg_one_mul]

theorem pref_reflect {n : ℕ} (hm : (2*n+1)%4=3) (j : ℕ) (hj : j≤n) :
    pref (2*n+1) (n+j) = pref (2*n+1) (n-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j≤n := by omega
    have hh := ih hj'
    have e : n-j=(n-(j+1))+1 := by omega
    rw [e, pref_succ] at hh
    rw [show n+(j+1)=(n+j)+1 by omega, pref_succ]
    have h := mirror hm (n-(j+1)+1) (by omega)
    rw [show 2*n+1-(n-(j+1)+1)=n+j+1 by omega] at h
    omega

theorem full_zero {d : ℕ} (hd : d%4=3) : pref d d = 0 := by
  let n := d/2
  have eqn : 2*n+1=d := by dsimp [n]; omega
  have h := pref_reflect (n:=n) (by simpa [eqn] using hd) n le_rfl
  have hb : n+n+1=d := by omega
  rw [eqn, Nat.sub_self, pref_zero] at h
  calc
    pref d d = pref d (n+n) + jacobiSym (d:ℤ) d := by
      conv_lhs => arg 2; rw [← hb]
      rw [pref_succ, hb]
    _ = 0 := by
      rw [h, zero_add, jacobiSym.mod_left]
      simpa using (jacobiSym.zero_left (b:=d) (by omega))

theorem pref_period {d : ℕ} (hd : d%4=3) (n : ℕ) : pref d (d+n) = pref d n := by
  unfold pref
  rw [sum_range_add, show (∑ i ∈ range d, jacobiSym ((i+1 : ℕ) : ℤ) d) = 0 from full_zero hd, zero_add]
  apply sum_congr rfl
  intro i _
  apply jacobiSym.mod_left'
  push_cast
  rw [add_assoc,Int.add_emod]
  simp

theorem odd_half {d : ℕ} (hd : d%4=3) {e : ℕ} (he : Odd e) :
    pref d (d*e/2) = pref d (d/2) := by
  obtain ⟨k,hk⟩ := he
  have h (j : ℕ) : pref d (d*j+d/2) = pref d (d/2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show d*j+d+d/2=d+(d*j+d/2) by omega, pref_period hd, ih]
  rw [show d*e/2=d*k+d/2 by
    rw [hk,show d*(2*k+1)=2*(d*k)+d by ring, Nat.mul_add_div (by decide : 0<2)]]
  exact h k

theorem prefix_delete {d p : ℕ} (hd : d≠0) (hp : p.Prime) (n : ℕ) :
    pref (d*p^2) n = pref d n - jacobiSym (p : ℤ) d * pref d (n/p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let : NeZero p := ⟨hp.ne_zero⟩
    rw [pref_succ, pref_succ d n, ih, jacobiSym.mul_right' _ hd (pow_ne_zero _ hp.ne_zero),
      jacobiSym.pow_right]
    by_cases h : p ∣ n+1
    · have hz : jacobiSym ((n+1:ℕ):ℤ) p = 0 := by
        apply jacobiSym.eq_zero_iff_not_coprime.mpr
        rw [Int.gcd_natCast_natCast]
        exact fun hh => hp.coprime_iff_not_dvd.mp (Nat.Coprime.symm hh) h
      have he : (n/p+1)*p=n+1 := by rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
      have he' := congrArg (fun v : ℕ => jacobiSym (v : ℤ) d) he
      simp only [Nat.cast_mul, jacobiSym.mul_left] at he'
      rw [hz,Nat.succ_div_of_dvd h,pref_succ]
      linear_combination he'
    · have h1 : jacobiSym ((n+1:ℕ):ℤ) p ^ 2 = 1 := by
        apply jacobiSym.sq_one
        rw [Int.gcd_natCast_natCast]
        exact (hp.coprime_iff_not_dvd.mpr h).symm
      rw [h1,Nat.succ_div_of_not_dvd h]
      ring

theorem half_prime_square {d p : ℕ} (hd : d%4=3) (hp : p.Prime) (ho : Odd p) :
    pref (d*p^2) (d*p^2/2) = (1-jacobiSym (p:ℤ) d)*pref d (d/2) := by
  rw [prefix_delete (by omega : d≠0) hp, odd_half hd (ho.pow (n:=2))]
  have div : d*p^2/2/p=d*p/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 p, show d*p^2=p*(d*p) by ring,
      Nat.mul_div_mul_left _ _ hp.pos]
  rw [div, odd_half hd ho]
  ring

/-- Exact counting convention of A166040 (including the right endpoint 2n). -/
def zeroVisits (n : ℕ) : ℕ :=
  ((Icc 1 (2*n)).filter (fun u : ℕ => ∑ i ∈ Icc (1 : ℕ) u, jacobiSym (i:ℤ) (2*n+1) = 0)).card

theorem sum_one_to {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i+1) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext k; simp
  rw [h,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem odd_visits {n : ℕ} (hm : (2*n+1)%4=3) :
    Odd (zeroVisits n) ↔ pref (2*n+1) n ≠ 0 := by
  let F (i : ℕ) : ℕ := if pref (2*n+1) i = 0 then 1 else 0
  have atzero : F 0 = 1 := by simp [F]
  have hpair : (∑ i ∈ range n, F ((n+1)+i)) = ∑ i ∈ range n, F i := by
    rw [← sum_range_reflect F n]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have h := pref_reflect hm (i+1) (by omega)
    rw [show n+(i+1)=(n+1)+i by omega,show n-(i+1)=n-1-i by omega] at h
    simp only [F,h]
  have h1 : zeroVisits n = ∑ i ∈ range (2*n), F (i+1) := by
    unfold zeroVisits
    rw [card_filter,sum_one_to]
    apply sum_congr rfl
    intro i _
    simp only [sum_one_to, F, pref]
    rfl
  have h2 : (∑ i ∈ range (2*n+1), F i) = zeroVisits n+1 := by
    rw [sum_range_succ',h1,atzero]
  have h3 : (∑ i ∈ range (2*n+1), F i) = (∑ i ∈ range n, F i)*2 + F n := by
    rw [show 2*n+1=(n+1)+n by omega,sum_range_add,hpair,sum_range_succ]
    omega
  rw [h3] at h2
  by_cases hm' : pref (2*n+1) n = 0
  · have hFn : F n = 1 := by simp [F,hm']
    rw [hFn] at h2
    rw [Nat.odd_iff]
    omega
  · have hFn : F n = 0 := by simp [F,hm']
    rw [hFn] at h2
    rw [Nat.odd_iff]
    omega

theorem class_49 (k : ℕ) : Even (zeroVisits (54*k+49)) := by
  let d := 12*k+11
  have hd : d%4=3 := by dsimp [d]; omega
  have j3 : jacobiSym ((3:ℕ):ℤ) d=1 := by
    rw [jacobiSym.mod_right' 3 (Nat.odd_iff.mpr (by omega : d%2=1)),
      show d%(4*3)=11 by dsimp [d]; omega]
    calc
      _ = jacobiSym ((5:ℤ)^2) 11 := jacobiSym.mod_left' (by decide)
      _ = 1 := jacobiSym.sq_one' (by decide)
  have hh := half_prime_square (p:=3) hd (by decide) (by decide)
  rw [j3,sub_self,zero_mul] at hh
  have e : d*3^2=2*(54*k+49)+1 := by dsimp [d]; omega
  rw [e, show (2*(54*k+49)+1)/2=54*k+49 by omega] at hh
  have h := odd_visits (n:=54*k+49) (by omega)
  rw [Nat.even_iff]
  rw [Nat.odd_iff] at h
  omega

theorem square_mod_four {t : ℕ} (h : Odd t) : t^2%4=1 := by
  rw [Nat.pow_mod]
  have ho := Nat.odd_iff.mp h
  have h' : t%4=1 ∨ t%4=3 := by omega
  rcases h' with h|h <;> rw [h]

theorem jacobi_prime_lift {p m t : ℕ} (hp : p.Prime) (hm : m≠0) (ht : t≠0) :
    jacobiSym (p:ℤ) (m*t^2) = if p ∣ t then 0 else jacobiSym (p:ℤ) m := by
  have : NeZero t := ⟨ht⟩
  rw [jacobiSym.mul_right' _ hm (pow_ne_zero _ ht),jacobiSym.pow_right]
  by_cases h : p∣t
  · have he : jacobiSym (p:ℤ) t = 0 := by
      apply jacobiSym.eq_zero_iff_not_coprime.mpr
      rw [Int.gcd_natCast_natCast]
      exact fun hc => hp.coprime_iff_not_dvd.mp hc h
    simp [h,he]
  · have h2 : jacobiSym (p:ℤ) t ^ 2 = 1 := by
      apply jacobiSym.sq_one
      rw [Int.gcd_natCast_natCast]
      exact hp.coprime_iff_not_dvd.mpr h
    simp [h,h2]

/-- The nonvanishing condition at an arbitrary square lift, with every factor explicit. -/
theorem nonzero_square_lift (t : ℕ) {d : ℕ} (hd : d%4=3) (ht : Odd t) :
    pref (d*t^2) (d*t^2/2) ≠ 0 ↔
      pref d (d/2) ≠ 0 ∧ ∀ p : ℕ, p.Prime → p∣t → jacobiSym (p:ℤ) d ≠ 1 := by
  induction t using Nat.recOnMul generalizing d with
  | zero => simp at ht
  | one =>
    simp
    intro _ p hp h
    exact (hp.ne_one h).elim
  | prime p hp =>
    rw [half_prime_square hd hp ht]
    constructor
    · intro h
      refine ⟨fun z => h (by simp [z]), ?_⟩
      intro q hq hqp he
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp] at he
      exact h (by simp [he])
    · rintro ⟨h,hp'⟩
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm (hp' p hp dvd_rfl))) h
  | mul a b ha hb =>
    have oa : Odd a := ht.of_dvd_nat (dvd_mul_right a b)
    have ob : Odd b := ht.of_dvd_nat (dvd_mul_left b a)
    have hm : (d*a^2)%4=3 := by rw [Nat.mul_mod,hd,square_mod_four oa]
    rw [show d*(a*b)^2=(d*a^2)*b^2 by ring, hb hm ob, ha hd oa]
    constructor
    · rintro ⟨⟨hd0, hA⟩,hB⟩
      refine ⟨hd0,?_⟩
      intro p hp hpt
      by_cases hpa : p∣a
      · exact hA p hp hpa
      · have hpB := hB p hp ((hp.dvd_mul.mp hpt).resolve_left hpa)
        simpa [jacobi_prime_lift hp (by omega : d≠0) oa.pos.ne', hpa] using hpB
    · rintro ⟨hd0,hP⟩
      refine ⟨⟨hd0, fun p hp hpa => hP p hp (hpa.trans (dvd_mul_right a b))⟩,?_⟩
      intro p hp hpb
      rw [jacobi_prime_lift hp (by omega) oa.pos.ne']
      split_ifs
      · decide
      · exact hP p hp (hpb.trans (dvd_mul_left b a))

#print axioms nonzero_square_lift

#print axioms half_prime_square
#print axioms odd_visits
#print axioms class_49

end JacobiParity
