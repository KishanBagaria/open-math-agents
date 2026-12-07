import BooleCriterion
import Mathlib.NumberTheory.LucasPrimality

/-!
# Six verified prime periods of the Boole map

Explicit Lucas certificates prove the primality of each Wagstaff quotient and
the exact multiplicative order of -3. Every modular-power check uses a
kernel-verified binary exponentiation recurrence. The final six theorems
apply the precision-nine criterion to the actual rational period polynomials.
-/

namespace OMA.BoolePratt
def fast (m a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%m
  | k+1,n =>
    let b := fast m a k (n/2)
    (b*b*(if n%2=0 then 1 else a))%m

theorem fast_correct (m a k n : ℕ) (h : n<2^k) : ((fast m a k n:ℕ):ZMod m)=(a:ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have e : n=0 := by simpa using h
    simp [e,fast]
  | succ k ih =>
    have hn : n/2<2^k := by rw [pow_succ] at h;omega
    change (((fast m a k (n/2) * fast m a k (n/2) * (if n%2=0 then 1 else a))%m : ℕ):ZMod m)=_
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ hn,←pow_add]
    split
    · rename_i even
      rw [Nat.cast_one,mul_one,show n/2+n/2=n by omega]
    · rename_i odd
      rw [←pow_succ,show n/2+n/2+1=n by omega]

theorem power_one (m a k n : ℕ) (bound : n<2^k) (test : ((fast m a k n:ℕ):ZMod m)=1) :
    (a:ZMod m)^n=1 := (fast_correct m a k n bound).symm.trans test

theorem power_ne (m a k n : ℕ) (bound : n<2^k) (test : ((fast m a k n:ℕ):ZMod m)≠1) :
    (a:ZMod m)^n≠1 := fun h => test ((fast_correct m a k n bound).trans h)
end OMA.BoolePratt

namespace OMA.BoolePratt
inductive Factors (n : ℕ) (a : ZMod n) : ℕ → Prop
  | one : Factors n a 1
  | cons {q e m : ℕ} : q.Prime → a^((n-1)/q)≠1 → Factors n a m → Factors n a (q^e*m)

theorem Factors.cover {n m : ℕ} {a : ZMod n} (cert : Factors n a m) (q : ℕ) (qp : q.Prime)
    (hd : q∣m) : a^((n-1)/q)≠1 := by
  induction cert with
  | one => exact (qp.not_dvd_one hd).elim
  | @cons s e m sp no _ ih =>
    rcases qp.dvd_or_dvd hd with div | div
    · have eq := (Nat.prime_dvd_prime_iff_eq qp sp).mp (qp.dvd_of_dvd_pow div)
      exact eq ▸ no
    · exact ih div

theorem verified (n : ℕ) (a : ZMod n) (gt : 1<n) (total : a^(n-1)=1) (cert : Factors n a (n-1)) :
    n.Prime ∧ orderOf a=n-1 :=
  ⟨lucas_primality n a total cert.cover,orderOf_eq_of_pow_and_pow_div_prime (by omega) total cert.cover⟩
end OMA.BoolePratt

namespace OMA.BoolePratt
set_option maxRecDepth 20000

theorem certificate_3 : Nat.Prime 3 ∧ orderOf ((2:ℕ):ZMod 3)=2 := by
  apply verified 3 ((2:ℕ):ZMod 3) (by decide +kernel)
  · exact power_one 3 2 2 2 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1) Nat.prime_two
    · exact power_ne 3 2 1 1 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_5 : Nat.Prime 5 ∧ orderOf ((2:ℕ):ZMod 5)=4 := by
  apply verified 5 ((2:ℕ):ZMod 5) (by decide +kernel)
  · exact power_one 5 2 3 4 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=1) Nat.prime_two
    · exact power_ne 5 2 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_7 : Nat.Prime 7 ∧ orderOf ((3:ℕ):ZMod 7)=6 := by
  apply verified 7 ((3:ℕ):ZMod 7) (by decide +kernel)
  · exact power_one 7 3 3 6 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=3) Nat.prime_two
    · exact power_ne 7 3 2 3 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=1) certificate_3.1
    · exact power_ne 7 3 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_11 : Nat.Prime 11 ∧ orderOf ((8:ℕ):ZMod 11)=10 := by
  apply verified 11 ((8:ℕ):ZMod 11) (by decide +kernel)
  · exact power_one 11 8 4 10 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=5) Nat.prime_two
    · exact power_ne 11 8 3 5 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1) certificate_5.1
    · exact power_ne 11 8 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_13 : Nat.Prime 13 ∧ orderOf ((2:ℕ):ZMod 13)=12 := by
  apply verified 13 ((2:ℕ):ZMod 13) (by decide +kernel)
  · exact power_one 13 2 4 12 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=3) Nat.prime_two
    · exact power_ne 13 2 3 6 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=1) certificate_3.1
    · exact power_ne 13 2 3 4 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_17 : Nat.Prime 17 ∧ orderOf ((3:ℕ):ZMod 17)=16 := by
  apply verified 17 ((3:ℕ):ZMod 17) (by decide +kernel)
  · exact power_one 17 3 5 16 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=4) (m:=1) Nat.prime_two
    · exact power_ne 17 3 4 8 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_19 : Nat.Prime 19 ∧ orderOf ((2:ℕ):ZMod 19)=18 := by
  apply verified 19 ((2:ℕ):ZMod 19) (by decide +kernel)
  · exact power_one 19 2 5 18 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=9) Nat.prime_two
    · exact power_ne 19 2 4 9 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=1) certificate_3.1
    · exact power_ne 19 2 3 6 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_23 : Nat.Prime 23 ∧ orderOf ((5:ℕ):ZMod 23)=22 := by
  apply verified 23 ((5:ℕ):ZMod 23) (by decide +kernel)
  · exact power_one 23 5 5 22 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=11) Nat.prime_two
    · exact power_ne 23 5 4 11 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=1) certificate_11.1
    · exact power_ne 23 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_29 : Nat.Prime 29 ∧ orderOf ((2:ℕ):ZMod 29)=28 := by
  apply verified 29 ((2:ℕ):ZMod 29) (by decide +kernel)
  · exact power_one 29 2 5 28 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=7) Nat.prime_two
    · exact power_ne 29 2 4 14 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=1) certificate_7.1
    · exact power_ne 29 2 3 4 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_31 : Nat.Prime 31 ∧ orderOf ((3:ℕ):ZMod 31)=30 := by
  apply verified 31 ((3:ℕ):ZMod 31) (by decide +kernel)
  · exact power_one 31 3 5 30 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=15) Nat.prime_two
    · exact power_ne 31 3 4 15 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=5) certificate_3.1
    · exact power_ne 31 3 4 10 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1) certificate_5.1
    · exact power_ne 31 3 3 6 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_41 : Nat.Prime 41 ∧ orderOf ((6:ℕ):ZMod 41)=40 := by
  apply verified 41 ((6:ℕ):ZMod 41) (by decide +kernel)
  · exact power_one 41 6 6 40 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=5) Nat.prime_two
    · exact power_ne 41 6 5 20 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1) certificate_5.1
    · exact power_ne 41 6 4 8 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_47 : Nat.Prime 47 ∧ orderOf ((5:ℕ):ZMod 47)=46 := by
  apply verified 47 ((5:ℕ):ZMod 47) (by decide +kernel)
  · exact power_one 47 5 6 46 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=23) Nat.prime_two
    · exact power_ne 47 5 5 23 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=23) (e:=1) (m:=1) certificate_23.1
    · exact power_ne 47 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_53 : Nat.Prime 53 ∧ orderOf ((2:ℕ):ZMod 53)=52 := by
  apply verified 53 ((2:ℕ):ZMod 53) (by decide +kernel)
  · exact power_one 53 2 6 52 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=13) Nat.prime_two
    · exact power_ne 53 2 5 26 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=13) (e:=1) (m:=1) certificate_13.1
    · exact power_ne 53 2 3 4 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_67 : Nat.Prime 67 ∧ orderOf ((2:ℕ):ZMod 67)=66 := by
  apply verified 67 ((2:ℕ):ZMod 67) (by decide +kernel)
  · exact power_one 67 2 7 66 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=33) Nat.prime_two
    · exact power_ne 67 2 6 33 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=11) certificate_3.1
    · exact power_ne 67 2 5 22 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=1) certificate_11.1
    · exact power_ne 67 2 3 6 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_73 : Nat.Prime 73 ∧ orderOf ((5:ℕ):ZMod 73)=72 := by
  apply verified 73 ((5:ℕ):ZMod 73) (by decide +kernel)
  · exact power_one 73 5 7 72 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=9) Nat.prime_two
    · exact power_ne 73 5 6 36 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=1) certificate_3.1
    · exact power_ne 73 5 5 24 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_83 : Nat.Prime 83 ∧ orderOf ((2:ℕ):ZMod 83)=82 := by
  apply verified 83 ((2:ℕ):ZMod 83) (by decide +kernel)
  · exact power_one 83 2 7 82 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=41) Nat.prime_two
    · exact power_ne 83 2 6 41 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=41) (e:=1) (m:=1) certificate_41.1
    · exact power_ne 83 2 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_89 : Nat.Prime 89 ∧ orderOf ((3:ℕ):ZMod 89)=88 := by
  apply verified 89 ((3:ℕ):ZMod 89) (by decide +kernel)
  · exact power_one 89 3 7 88 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=11) Nat.prime_two
    · exact power_ne 89 3 6 44 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=1) certificate_11.1
    · exact power_ne 89 3 4 8 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_101 : Nat.Prime 101 ∧ orderOf ((2:ℕ):ZMod 101)=100 := by
  apply verified 101 ((2:ℕ):ZMod 101) (by decide +kernel)
  · exact power_one 101 2 7 100 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=25) Nat.prime_two
    · exact power_ne 101 2 6 50 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=2) (m:=1) certificate_5.1
    · exact power_ne 101 2 5 20 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_167 : Nat.Prime 167 ∧ orderOf ((5:ℕ):ZMod 167)=166 := by
  apply verified 167 ((5:ℕ):ZMod 167) (by decide +kernel)
  · exact power_one 167 5 8 166 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=83) Nat.prime_two
    · exact power_ne 167 5 7 83 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1) certificate_83.1
    · exact power_ne 167 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_179 : Nat.Prime 179 ∧ orderOf ((2:ℕ):ZMod 179)=178 := by
  apply verified 179 ((2:ℕ):ZMod 179) (by decide +kernel)
  · exact power_one 179 2 8 178 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=89) Nat.prime_two
    · exact power_ne 179 2 7 89 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=89) (e:=1) (m:=1) certificate_89.1
    · exact power_ne 179 2 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_191 : Nat.Prime 191 ∧ orderOf ((19:ℕ):ZMod 191)=190 := by
  apply verified 191 ((19:ℕ):ZMod 191) (by decide +kernel)
  · exact power_one 191 19 8 190 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=95) Nat.prime_two
    · exact power_ne 191 19 7 95 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=19) certificate_5.1
    · exact power_ne 191 19 6 38 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=1) certificate_19.1
    · exact power_ne 191 19 4 10 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_251 : Nat.Prime 251 ∧ orderOf ((6:ℕ):ZMod 251)=250 := by
  apply verified 251 ((6:ℕ):ZMod 251) (by decide +kernel)
  · exact power_one 251 6 8 250 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=125) Nat.prime_two
    · exact power_ne 251 6 7 125 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=3) (m:=1) certificate_5.1
    · exact power_ne 251 6 6 50 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_257 : Nat.Prime 257 ∧ orderOf ((3:ℕ):ZMod 257)=256 := by
  apply verified 257 ((3:ℕ):ZMod 257) (by decide +kernel)
  · exact power_one 257 3 9 256 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=8) (m:=1) Nat.prime_two
    · exact power_ne 257 3 8 128 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_271 : Nat.Prime 271 ∧ orderOf ((6:ℕ):ZMod 271)=270 := by
  apply verified 271 ((6:ℕ):ZMod 271) (by decide +kernel)
  · exact power_one 271 6 9 270 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=135) Nat.prime_two
    · exact power_ne 271 6 8 135 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=3) (m:=5) certificate_3.1
    · exact power_ne 271 6 7 90 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1) certificate_5.1
    · exact power_ne 271 6 6 54 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_379 : Nat.Prime 379 ∧ orderOf ((2:ℕ):ZMod 379)=378 := by
  apply verified 379 ((2:ℕ):ZMod 379) (by decide +kernel)
  · exact power_one 379 2 9 378 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=189) Nat.prime_two
    · exact power_ne 379 2 8 189 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=3) (m:=7) certificate_3.1
    · exact power_ne 379 2 7 126 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=1) certificate_7.1
    · exact power_ne 379 2 6 54 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_383 : Nat.Prime 383 ∧ orderOf ((5:ℕ):ZMod 383)=382 := by
  apply verified 383 ((5:ℕ):ZMod 383) (by decide +kernel)
  · exact power_one 383 5 9 382 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=191) Nat.prime_two
    · exact power_ne 383 5 8 191 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=191) (e:=1) (m:=1) certificate_191.1
    · exact power_ne 383 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_491 : Nat.Prime 491 ∧ orderOf ((2:ℕ):ZMod 491)=490 := by
  apply verified 491 ((2:ℕ):ZMod 491) (by decide +kernel)
  · exact power_one 491 2 9 490 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=245) Nat.prime_two
    · exact power_ne 491 2 8 245 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=49) certificate_5.1
    · exact power_ne 491 2 7 98 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=2) (m:=1) certificate_7.1
    · exact power_ne 491 2 7 70 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_499 : Nat.Prime 499 ∧ orderOf ((7:ℕ):ZMod 499)=498 := by
  apply verified 499 ((7:ℕ):ZMod 499) (by decide +kernel)
  · exact power_one 499 7 9 498 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=249) Nat.prime_two
    · exact power_ne 499 7 8 249 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=83) certificate_3.1
    · exact power_ne 499 7 8 166 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1) certificate_83.1
    · exact power_ne 499 7 3 6 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_601 : Nat.Prime 601 ∧ orderOf ((7:ℕ):ZMod 601)=600 := by
  apply verified 601 ((7:ℕ):ZMod 601) (by decide +kernel)
  · exact power_one 601 7 10 600 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=75) Nat.prime_two
    · exact power_ne 601 7 9 300 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=25) certificate_3.1
    · exact power_ne 601 7 8 200 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=2) (m:=1) certificate_5.1
    · exact power_ne 601 7 7 120 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_683 : Nat.Prime 683 ∧ orderOf ((5:ℕ):ZMod 683)=682 := by
  apply verified 683 ((5:ℕ):ZMod 683) (by decide +kernel)
  · exact power_one 683 5 10 682 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=341) Nat.prime_two
    · exact power_ne 683 5 9 341 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=31) certificate_11.1
    · exact power_ne 683 5 6 62 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=31) (e:=1) (m:=1) certificate_31.1
    · exact power_ne 683 5 5 22 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_983 : Nat.Prime 983 ∧ orderOf ((5:ℕ):ZMod 983)=982 := by
  apply verified 983 ((5:ℕ):ZMod 983) (by decide +kernel)
  · exact power_one 983 5 10 982 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=491) Nat.prime_two
    · exact power_ne 983 5 9 491 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=491) (e:=1) (m:=1) certificate_491.1
    · exact power_ne 983 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_1153 : Nat.Prime 1153 ∧ orderOf ((5:ℕ):ZMod 1153)=1152 := by
  apply verified 1153 ((5:ℕ):ZMod 1153) (by decide +kernel)
  · exact power_one 1153 5 11 1152 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=7) (m:=9) Nat.prime_two
    · exact power_ne 1153 5 10 576 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=1) certificate_3.1
    · exact power_ne 1153 5 9 384 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_1163 : Nat.Prime 1163 ∧ orderOf ((5:ℕ):ZMod 1163)=1162 := by
  apply verified 1163 ((5:ℕ):ZMod 1163) (by decide +kernel)
  · exact power_one 1163 5 11 1162 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=581) Nat.prime_two
    · exact power_ne 1163 5 10 581 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=83) certificate_7.1
    · exact power_ne 1163 5 8 166 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1) certificate_83.1
    · exact power_ne 1163 5 4 14 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_1801 : Nat.Prime 1801 ∧ orderOf ((11:ℕ):ZMod 1801)=1800 := by
  apply verified 1801 ((11:ℕ):ZMod 1801) (by decide +kernel)
  · exact power_one 1801 11 11 1800 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=225) Nat.prime_two
    · exact power_ne 1801 11 10 900 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=25) certificate_3.1
    · exact power_ne 1801 11 10 600 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=2) (m:=1) certificate_5.1
    · exact power_ne 1801 11 9 360 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2281 : Nat.Prime 2281 ∧ orderOf ((7:ℕ):ZMod 2281)=2280 := by
  apply verified 2281 ((7:ℕ):ZMod 2281) (by decide +kernel)
  · exact power_one 2281 7 12 2280 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=285) Nat.prime_two
    · exact power_ne 2281 7 11 1140 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=95) certificate_3.1
    · exact power_ne 2281 7 10 760 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=19) certificate_5.1
    · exact power_ne 2281 7 9 456 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=1) certificate_19.1
    · exact power_ne 2281 7 7 120 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2531 : Nat.Prime 2531 ∧ orderOf ((2:ℕ):ZMod 2531)=2530 := by
  apply verified 2531 ((2:ℕ):ZMod 2531) (by decide +kernel)
  · exact power_one 2531 2 12 2530 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1265) Nat.prime_two
    · exact power_ne 2531 2 11 1265 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=253) certificate_5.1
    · exact power_ne 2531 2 9 506 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=23) certificate_11.1
    · exact power_ne 2531 2 8 230 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=23) (e:=1) (m:=1) certificate_23.1
    · exact power_ne 2531 2 7 110 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2657 : Nat.Prime 2657 ∧ orderOf ((3:ℕ):ZMod 2657)=2656 := by
  apply verified 2657 ((3:ℕ):ZMod 2657) (by decide +kernel)
  · exact power_one 2657 3 12 2656 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=5) (m:=83) Nat.prime_two
    · exact power_ne 2657 3 11 1328 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1) certificate_83.1
    · exact power_ne 2657 3 6 32 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2711 : Nat.Prime 2711 ∧ orderOf ((7:ℕ):ZMod 2711)=2710 := by
  apply verified 2711 ((7:ℕ):ZMod 2711) (by decide +kernel)
  · exact power_one 2711 7 12 2710 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1355) Nat.prime_two
    · exact power_ne 2711 7 11 1355 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=271) certificate_5.1
    · exact power_ne 2711 7 10 542 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=271) (e:=1) (m:=1) certificate_271.1
    · exact power_ne 2711 7 4 10 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_4049 : Nat.Prime 4049 ∧ orderOf ((3:ℕ):ZMod 4049)=4048 := by
  apply verified 4049 ((3:ℕ):ZMod 4049) (by decide +kernel)
  · exact power_one 4049 3 12 4048 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=4) (m:=253) Nat.prime_two
    · exact power_ne 4049 3 11 2024 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=23) certificate_11.1
    · exact power_ne 4049 3 9 368 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=23) (e:=1) (m:=1) certificate_23.1
    · exact power_ne 4049 3 8 176 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_4051 : Nat.Prime 4051 ∧ orderOf ((10:ℕ):ZMod 4051)=4050 := by
  apply verified 4051 ((10:ℕ):ZMod 4051) (by decide +kernel)
  · exact power_one 4051 10 12 4050 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=2025) Nat.prime_two
    · exact power_ne 4051 10 11 2025 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=4) (m:=25) certificate_3.1
    · exact power_ne 4051 10 11 1350 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=2) (m:=1) certificate_5.1
    · exact power_ne 4051 10 10 810 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_4481 : Nat.Prime 4481 ∧ orderOf ((3:ℕ):ZMod 4481)=4480 := by
  apply verified 4481 ((3:ℕ):ZMod 4481) (by decide +kernel)
  · exact power_one 4481 3 13 4480 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=7) (m:=35) Nat.prime_two
    · exact power_ne 4481 3 12 2240 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=7) certificate_5.1
    · exact power_ne 4481 3 10 896 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=1) certificate_7.1
    · exact power_ne 4481 3 10 640 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_8101 : Nat.Prime 8101 ∧ orderOf ((6:ℕ):ZMod 8101)=8100 := by
  apply verified 8101 ((6:ℕ):ZMod 8101) (by decide +kernel)
  · exact power_one 8101 6 13 8100 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=2025) Nat.prime_two
    · exact power_ne 8101 6 12 4050 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=4) (m:=25) certificate_3.1
    · exact power_ne 8101 6 12 2700 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=2) (m:=1) certificate_5.1
    · exact power_ne 8101 6 11 1620 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_8963 : Nat.Prime 8963 ∧ orderOf ((2:ℕ):ZMod 8963)=8962 := by
  apply verified 8963 ((2:ℕ):ZMod 8963) (by decide +kernel)
  · exact power_one 8963 2 14 8962 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=4481) Nat.prime_two
    · exact power_ne 8963 2 13 4481 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=4481) (e:=1) (m:=1) certificate_4481.1
    · exact power_ne 8963 2 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_43691 : Nat.Prime 43691 ∧ orderOf ((43688:ℕ):ZMod 43691)=43690 := by
  apply verified 43691 ((43688:ℕ):ZMod 43691) (by decide +kernel)
  · exact power_one 43691 43688 16 43690 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=21845) Nat.prime_two
    · exact power_ne 43691 43688 15 21845 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=4369) certificate_5.1
    · exact power_ne 43691 43688 14 8738 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=17) (e:=1) (m:=257) certificate_17.1
    · exact power_ne 43691 43688 12 2570 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=257) (e:=1) (m:=1) certificate_257.1
    · exact power_ne 43691 43688 8 170 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_59957 : Nat.Prime 59957 ∧ orderOf ((2:ℕ):ZMod 59957)=59956 := by
  apply verified 59957 ((2:ℕ):ZMod 59957) (by decide +kernel)
  · exact power_one 59957 2 16 59956 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=14989) Nat.prime_two
    · exact power_ne 59957 2 15 29978 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=13) (e:=1) (m:=1153) certificate_13.1
    · exact power_ne 59957 2 13 4612 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=1153) (e:=1) (m:=1) certificate_1153.1
    · exact power_ne 59957 2 6 52 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_155377 : Nat.Prime 155377 ∧ orderOf ((5:ℕ):ZMod 155377)=155376 := by
  apply verified 155377 ((5:ℕ):ZMod 155377) (by decide +kernel)
  · exact power_one 155377 5 18 155376 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=4) (m:=9711) Nat.prime_two
    · exact power_ne 155377 5 17 77688 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=1079) certificate_3.1
    · exact power_ne 155377 5 16 51792 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=13) (e:=1) (m:=83) certificate_13.1
    · exact power_ne 155377 5 14 11952 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1) certificate_83.1
    · exact power_ne 155377 5 11 1872 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_174763 : Nat.Prime 174763 ∧ orderOf ((17:ℕ):ZMod 174763)=174762 := by
  apply verified 174763 ((17:ℕ):ZMod 174763) (by decide +kernel)
  · exact power_one 174763 17 18 174762 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=87381) Nat.prime_two
    · exact power_ne 174763 17 17 87381 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=9709) certificate_3.1
    · exact power_ne 174763 17 16 58254 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=1387) certificate_7.1
    · exact power_ne 174763 17 15 24966 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=73) certificate_19.1
    · exact power_ne 174763 17 14 9198 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=73) (e:=1) (m:=1) certificate_73.1
    · exact power_ne 174763 17 12 2394 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_268501 : Nat.Prime 268501 ∧ orderOf ((6:ℕ):ZMod 268501)=268500 := by
  apply verified 268501 ((6:ℕ):ZMod 268501) (by decide +kernel)
  · exact power_one 268501 6 19 268500 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=67125) Nat.prime_two
    · exact power_ne 268501 6 18 134250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=22375) certificate_3.1
    · exact power_ne 268501 6 17 89500 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=3) (m:=179) certificate_5.1
    · exact power_ne 268501 6 16 53700 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=179) (e:=1) (m:=1) certificate_179.1
    · exact power_ne 268501 6 11 1500 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_414991 : Nat.Prime 414991 ∧ orderOf ((6:ℕ):ZMod 414991)=414990 := by
  apply verified 414991 ((6:ℕ):ZMod 414991) (by decide +kernel)
  · exact power_one 414991 6 19 414990 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=207495) Nat.prime_two
    · exact power_ne 414991 6 18 207495 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=3) (m:=7685) certificate_3.1
    · exact power_ne 414991 6 18 138330 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1537) certificate_5.1
    · exact power_ne 414991 6 17 82998 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=29) (e:=1) (m:=53) certificate_29.1
    · exact power_ne 414991 6 14 14310 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=53) (e:=1) (m:=1) certificate_53.1
    · exact power_ne 414991 6 13 7830 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_524287 : Nat.Prime 524287 ∧ orderOf ((3:ℕ):ZMod 524287)=524286 := by
  apply verified 524287 ((3:ℕ):ZMod 524287) (by decide +kernel)
  · exact power_one 524287 3 19 524286 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=262143) Nat.prime_two
    · exact power_ne 524287 3 18 262143 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=3) (m:=9709) certificate_3.1
    · exact power_ne 524287 3 18 174762 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=1387) certificate_7.1
    · exact power_ne 524287 3 17 74898 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=73) certificate_19.1
    · exact power_ne 524287 3 15 27594 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=73) (e:=1) (m:=1) certificate_73.1
    · exact power_ne 524287 3 13 7182 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_623531 : Nat.Prime 623531 ∧ orderOf ((2:ℕ):ZMod 623531)=623530 := by
  apply verified 623531 ((2:ℕ):ZMod 623531) (by decide +kernel)
  · exact power_one 623531 2 20 623530 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=311765) Nat.prime_two
    · exact power_ne 623531 2 19 311765 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=62353) certificate_5.1
    · exact power_ne 623531 2 17 124706 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=23) (e:=1) (m:=2711) certificate_23.1
    · exact power_ne 623531 2 15 27110 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2711) (e:=1) (m:=1) certificate_2711.1
    · exact power_ne 623531 2 8 230 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_1247063 : Nat.Prime 1247063 ∧ orderOf ((5:ℕ):ZMod 1247063)=1247062 := by
  apply verified 1247063 ((5:ℕ):ZMod 1247063) (by decide +kernel)
  · exact power_one 1247063 5 21 1247062 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=623531) Nat.prime_two
    · exact power_ne 1247063 5 20 623531 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=623531) (e:=1) (m:=1) certificate_623531.1
    · exact power_ne 1247063 5 2 2 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2216897 : Nat.Prime 2216897 ∧ orderOf ((3:ℕ):ZMod 2216897)=2216896 := by
  apply verified 2216897 ((3:ℕ):ZMod 2216897) (by decide +kernel)
  · exact power_one 2216897 3 22 2216896 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=6) (m:=34639) Nat.prime_two
    · exact power_ne 2216897 3 21 1108448 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=3149) certificate_11.1
    · exact power_ne 2216897 3 18 201536 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=47) (e:=1) (m:=67) certificate_47.1
    · exact power_ne 2216897 3 16 47168 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=67) (e:=1) (m:=1) certificate_67.1
    · exact power_ne 2216897 3 16 33088 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2489947 : Nat.Prime 2489947 ∧ orderOf ((3:ℕ):ZMod 2489947)=2489946 := by
  apply verified 2489947 ((3:ℕ):ZMod 2489947) (by decide +kernel)
  · exact power_one 2489947 3 22 2489946 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1244973) Nat.prime_two
    · exact power_ne 2489947 3 21 1244973 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=414991) certificate_3.1
    · exact power_ne 2489947 3 20 829982 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=414991) (e:=1) (m:=1) certificate_414991.1
    · exact power_ne 2489947 3 3 6 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2796203 : Nat.Prime 2796203 ∧ orderOf ((2796200:ℕ):ZMod 2796203)=2796202 := by
  apply verified 2796203 ((2796200:ℕ):ZMod 2796203) (by decide +kernel)
  · exact power_one 2796203 2796200 22 2796202 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1398101) Nat.prime_two
    · exact power_ne 2796203 2796200 21 1398101 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=23) (e:=1) (m:=60787) certificate_23.1
    · exact power_ne 2796203 2796200 17 121574 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=89) (e:=1) (m:=683) certificate_89.1
    · exact power_ne 2796203 2796200 15 31418 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=683) (e:=1) (m:=1) certificate_683.1
    · exact power_ne 2796203 2796200 12 4094 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_17735177 : Nat.Prime 17735177 ∧ orderOf ((3:ℕ):ZMod 17735177)=17735176 := by
  apply verified 17735177 ((3:ℕ):ZMod 17735177) (by decide +kernel)
  · exact power_one 17735177 3 25 17735176 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=2216897) Nat.prime_two
    · exact power_ne 17735177 3 24 8867588 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2216897) (e:=1) (m:=1) certificate_2216897.1
    · exact power_ne 17735177 3 4 8 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_19628971 : Nat.Prime 19628971 ∧ orderOf ((2:ℕ):ZMod 19628971)=19628970 := by
  apply verified 19628971 ((2:ℕ):ZMod 19628971) (by decide +kernel)
  · exact power_one 19628971 2 25 19628970 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=9814485) Nat.prime_two
    · exact power_ne 19628971 2 24 9814485 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=3271495) certificate_3.1
    · exact power_ne 19628971 2 23 6542990 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=654299) certificate_5.1
    · exact power_ne 19628971 2 22 3925794 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=73) (e:=1) (m:=8963) certificate_73.1
    · exact power_ne 19628971 2 19 268890 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=8963) (e:=1) (m:=1) certificate_8963.1
    · exact power_ne 19628971 2 12 2190 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_420778751 : Nat.Prime 420778751 ∧ orderOf ((7:ℕ):ZMod 420778751)=420778750 := by
  apply verified 420778751 ((7:ℕ):ZMod 420778751) (by decide +kernel)
  · exact power_one 420778751 7 29 420778750 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=210389375) Nat.prime_two
    · exact power_ne 420778751 7 28 210389375 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=4) (m:=336623) certificate_5.1
    · exact power_ne 420778751 7 27 84155750 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=48089) certificate_7.1
    · exact power_ne 420778751 7 26 60111250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=2531) certificate_19.1
    · exact power_ne 420778751 7 25 22146250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2531) (e:=1) (m:=1) certificate_2531.1
    · exact power_ne 420778751 7 18 166250 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_13455809771 : Nat.Prime 13455809771 ∧ orderOf ((6:ℕ):ZMod 13455809771)=13455809770 := by
  apply verified 13455809771 ((6:ℕ):ZMod 13455809771) (by decide +kernel)
  · exact power_one 13455809771 6 34 13455809770 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=6727904885) Nat.prime_two
    · exact power_ne 13455809771 6 33 6727904885 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1345580977) certificate_5.1
    · exact power_ne 13455809771 6 32 2691161954 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=13) (e:=1) (m:=103506229) certificate_13.1
    · exact power_ne 13455809771 6 30 1035062290 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=1247063) certificate_83.1
    · exact power_ne 13455809771 6 28 162118190 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=1247063) (e:=1) (m:=1) certificate_1247063.1
    · exact power_ne 13455809771 6 14 10790 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_30327152671 : Nat.Prime 30327152671 ∧ orderOf ((3:ℕ):ZMod 30327152671)=30327152670 := by
  apply verified 30327152671 ((3:ℕ):ZMod 30327152671) (by decide +kernel)
  · exact power_one 30327152671 3 35 30327152670 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=15163576335) Nat.prime_two
    · exact power_ne 30327152671 3 34 15163576335 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=1684841815) certificate_3.1
    · exact power_ne 30327152671 3 34 10109050890 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=336968363) certificate_5.1
    · exact power_ne 30327152671 3 33 6065430534 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=17735177) certificate_19.1
    · exact power_ne 30327152671 3 31 1596165930 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=17735177) (e:=1) (m:=1) certificate_17735177.1
    · exact power_ne 30327152671 3 11 1710 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_88114244437 : Nat.Prime 88114244437 ∧ orderOf ((2:ℕ):ZMod 88114244437)=88114244436 := by
  apply verified 88114244437 ((2:ℕ):ZMod 88114244437) (by decide +kernel)
  · exact power_one 88114244437 2 37 88114244436 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=22028561109) Nat.prime_two
    · exact power_ne 88114244437 2 36 44057122218 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=2) (m:=2447617901) certificate_3.1
    · exact power_ne 88114244437 2 35 29371414812 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=983) (e:=1) (m:=2489947) certificate_983.1
    · exact power_ne 88114244437 2 27 89638092 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2489947) (e:=1) (m:=1) certificate_2489947.1
    · exact power_ne 88114244437 2 16 35388 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_2812085643403 : Nat.Prime 2812085643403 ∧ orderOf ((3:ℕ):ZMod 2812085643403)=2812085643402 := by
  apply verified 2812085643403 ((3:ℕ):ZMod 2812085643403) (by decide +kernel)
  · exact power_one 2812085643403 3 42 2812085643402 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1406042821701) Nat.prime_two
    · exact power_ne 2812085643403 3 41 1406042821701 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=3) (m:=52075660063) certificate_3.1
    · exact power_ne 2812085643403 3 40 937361881134 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=7) (e:=1) (m:=7439380009) certificate_7.1
    · exact power_ne 2812085643403 3 39 401726520486 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=379) (e:=1) (m:=19628971) certificate_379.1
    · exact power_ne 2812085643403 3 33 7419751038 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19628971) (e:=1) (m:=1) certificate_19628971.1
    · exact power_ne 2812085643403 3 18 143262 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_11248342573613 : Nat.Prime 11248342573613 ∧ orderOf ((2:ℕ):ZMod 11248342573613)=11248342573612 := by
  apply verified 11248342573613 ((2:ℕ):ZMod 11248342573613) (by decide +kernel)
  · exact power_one 11248342573613 2 44 11248342573612 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=2) (m:=2812085643403) Nat.prime_two
    · exact power_ne 11248342573613 2 43 5624171286806 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2812085643403) (e:=1) (m:=1) certificate_2812085643403.1
    · exact power_ne 11248342573613 2 3 4 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_3011347479614249131 : Nat.Prime 3011347479614249131 ∧ orderOf ((11:ℕ):ZMod 3011347479614249131)=3011347479614249130 := by
  apply verified 3011347479614249131 ((11:ℕ):ZMod 3011347479614249131) (by decide +kernel)
  · exact power_one 3011347479614249131 11 62 3011347479614249130 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=1505673739807124565) Nat.prime_two
    · exact power_ne 3011347479614249131 11 61 1505673739807124565 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3) (e:=1) (m:=501891246602374855) certificate_3.1
    · exact power_ne 3011347479614249131 11 60 1003782493204749710 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=100378249320474971) certificate_5.1
    · exact power_ne 3011347479614249131 11 60 602269495922849826 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=19) (e:=1) (m:=5283065753709209) certificate_19.1
    · exact power_ne 3011347479614249131 11 58 158491972611276270 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=59957) (e:=1) (m:=88114244437) certificate_59957.1
    · exact power_ne 3011347479614249131 11 46 50225119329090 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=88114244437) (e:=1) (m:=1) certificate_88114244437.1
    · exact power_ne 3011347479614249131 11 26 34175490 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_57912614113275649087721 : Nat.Prime 57912614113275649087721 ∧ orderOf ((6:ℕ):ZMod 57912614113275649087721)=57912614113275649087720 := by
  apply verified 57912614113275649087721 ((6:ℕ):ZMod 57912614113275649087721) (by decide +kernel)
  · exact power_one 57912614113275649087721 6 76 57912614113275649087720 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=3) (m:=7239076764159456135965) Nat.prime_two
    · exact power_ne 57912614113275649087721 6 75 28956307056637824543860 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=1) (m:=1447815352831891227193) certificate_5.1
    · exact power_ne 57912614113275649087721 6 74 11582522822655129817544 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=83) (e:=1) (m:=17443558467854111171) certificate_83.1
    · exact power_ne 57912614113275649087721 6 70 697742338714164446840 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=383) (e:=1) (m:=45544539080559037) certificate_383.1
    · exact power_ne 57912614113275649087721 6 68 151207869747456002840 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=4049) (e:=1) (m:=11248342573613) certificate_4049.1
    · exact power_ne 57912614113275649087721 6 64 14302942482903346280 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11248342573613) (e:=1) (m:=1) certificate_11248342573613.1
    · exact power_ne 57912614113275649087721 6 33 5148546440 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 ∧ orderOf ((845100400152152934331135470248:ℕ):ZMod 845100400152152934331135470251)=845100400152152934331135470250 := by
  apply verified 845100400152152934331135470251 ((845100400152152934331135470248:ℕ):ZMod 845100400152152934331135470251) (by decide +kernel)
  · exact power_one 845100400152152934331135470251 845100400152152934331135470248 100 845100400152152934331135470250 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=422550200076076467165567735125) Nat.prime_two
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 99 422550200076076467165567735125 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=5) (e:=3) (m:=3380401600608611737324541881) certificate_5.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 98 169020080030430586866227094050 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=307309236418964703393140171) certificate_11.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 96 76827309104741175848285042750 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=31) (e:=1) (m:=9913201174805313012681941) certificate_31.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 95 27261303230714610784875337750 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=41) (e:=1) (m:=241785394507446658845901) certificate_41.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 95 20612204881759827666613060250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=101) (e:=1) (m:=2393914797103432265801) certificate_101.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 93 8367330694575771627040945250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=251) (e:=1) (m:=9537509151806503051) certificate_251.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 92 3366933865148019658689782750 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=601) (e:=1) (m:=15869399587032451) certificate_601.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 91 1406157071800587245143320250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=1801) (e:=1) (m:=8811437860651) certificate_1801.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 89 469239533676931112899020250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=4051) (e:=1) (m:=2175126601) certificate_4051.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 88 208615255530030346662832750 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=8101) (e:=1) (m:=268501) certificate_8101.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 87 104320503660307731678945250 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=268501) (e:=1) (m:=1) certificate_268501.1
    · exact power_ne 845100400152152934331135470251 845100400152152934331135470248 82 3147475801401681685845250 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 ∧ orderOf ((62357403192785191176690552862561408838653121833640:ℕ):ZMod 62357403192785191176690552862561408838653121833643)=62357403192785191176690552862561408838653121833642 := by
  apply verified 62357403192785191176690552862561408838653121833643 ((62357403192785191176690552862561408838653121833640:ℕ):ZMod 62357403192785191176690552862561408838653121833643) (by decide +kernel)
  · exact power_one 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 166 62357403192785191176690552862561408838653121833642 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=31178701596392595588345276431280704419326560916821) Nat.prime_two
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 165 31178701596392595588345276431280704419326560916821 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=167) (e:=1) (m:=186698811954446680169732194199285655205548268963) certificate_167.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 159 373397623908893360339464388398571310411096537926 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=499) (e:=1) (m:=374145915740374108556577543485542395201499537) certificate_499.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 157 124964735857284952257896899524171159997300845358 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=1163) (e:=1) (m:=321707580172290721028871490529271191058899) certificate_1163.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 156 53617715556995005310997895840551512329022460734 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2657) (e:=1) (m:=121079254863489168622081855675299657907) certificate_2657.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 155 23469101690924046359311461370930150108638736106 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=155377) (e:=1) (m:=779261118849566979810923467921891) certificate_155377.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 149 401329689675982875050300577708164070864111946 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=13455809771) (e:=1) (m:=57912614113275649087721) certificate_13455809771.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 132 4634236382204068183291988132741670047102 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=57912614113275649087721) (e:=1) (m:=1) certificate_57912614113275649087721.1
    · exact power_ne 62357403192785191176690552862561408838653121833643 62357403192785191176690552862561408838653121833640 90 1076749930003429718271634202 (by decide +kernel) (by decide +kernel)
    exact Factors.one

theorem certificate_1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 ∧ orderOf ((1046183622564446793972631570534611069350392574077339085480:ℕ):ZMod 1046183622564446793972631570534611069350392574077339085483)=1046183622564446793972631570534611069350392574077339085482 := by
  apply verified 1046183622564446793972631570534611069350392574077339085483 ((1046183622564446793972631570534611069350392574077339085480:ℕ):ZMod 1046183622564446793972631570534611069350392574077339085483) (by decide +kernel)
  · exact power_one 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 190 1046183622564446793972631570534611069350392574077339085482 (by decide +kernel) (by decide +kernel)
  ·
    apply Factors.cons (q:=2) (e:=1) (m:=523091811282223396986315785267305534675196287038669542741) Nat.prime_two
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 189 523091811282223396986315785267305534675196287038669542741 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=11) (e:=1) (m:=47553801025656672453301435024300503152290571548969958431) certificate_11.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 186 95107602051313344906602870048601006304581143097939916862 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=31) (e:=1) (m:=1533993581472795885590368871751629133944857146740966401) certificate_31.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 185 33747858792401509482988115178535840946786857228301260822 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=191) (e:=1) (m:=8031380007710973222986224459432613266727000768277311) certificate_191.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 182 5477401165258883738076605081333042247907814523965126102 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=2281) (e:=1) (m:=3520990796892140825509085690237883939818939398631) certificate_2281.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 179 458651303184764048212464520181767237768694683944471322 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=174763) (e:=1) (m:=20147232519996457061901464785096867985894837) certificate_174763.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 172 5986299288547614735227889029912573424296862459887614 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=524287) (e:=1) (m:=38427869697315510515998803680230232651) certificate_524287.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 171 1995440708170232704554245233115852709203914218886486 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=420778751) (e:=1) (m:=91325594759692393582866078901) certificate_420778751.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 161 2486303360324501733151043956909818075272514352982 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=30327152671) (e:=1) (m:=3011347479614249131) certificate_30327152671.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 155 34496598936069859374522076132645029917269432342 (by decide +kernel) (by decide +kernel)
    apply Factors.cons (q:=3011347479614249131) (e:=1) (m:=1) certificate_3011347479614249131.1
    · exact power_ne 1046183622564446793972631570534611069350392574077339085483 1046183622564446793972631570534611069350392574077339085480 129 347413783911268175208721342252213146622 (by decide +kernel) (by decide +kernel)
    exact Factors.one

end OMA.BoolePratt

namespace OMA.BoolePrimeCases
open OMA.BooleNine OMA.BoolePratt
set_option maxRecDepth 20000

/-- The Boole period polynomial for prime period 5 is irreducible over the rationals. -/
theorem irreducible_5 : Irreducible (OMA.S_mo_503833.g 5) := by
  apply irreducible_criterion 5 (by decide +kernel) (by decide +kernel)
  · exact certificate_11.1
  · change orderOf (-3:ZMod 11)=10
    rw [show (-3:ZMod 11)=((8:ℕ):ZMod 11) by decide +kernel]
    exact certificate_11.2

/-- The Boole period polynomial for prime period 17 is irreducible over the rationals. -/
theorem irreducible_17 : Irreducible (OMA.S_mo_503833.g 17) := by
  apply irreducible_criterion 17 (by decide +kernel) (by decide +kernel)
  · exact certificate_43691.1
  · change orderOf (-3:ZMod 43691)=43690
    rw [show (-3:ZMod 43691)=((43688:ℕ):ZMod 43691) by decide +kernel]
    exact certificate_43691.2

/-- The Boole period polynomial for prime period 23 is irreducible over the rationals. -/
theorem irreducible_23 : Irreducible (OMA.S_mo_503833.g 23) := by
  apply irreducible_criterion 23 (by decide +kernel) (by decide +kernel)
  · exact certificate_2796203.1
  · change orderOf (-3:ZMod 2796203)=2796202
    rw [show (-3:ZMod 2796203)=((2796200:ℕ):ZMod 2796203) by decide +kernel]
    exact certificate_2796203.2

/-- The Boole period polynomial for prime period 101 is irreducible over the rationals. -/
theorem irreducible_101 : Irreducible (OMA.S_mo_503833.g 101) := by
  apply irreducible_criterion 101 (by decide +kernel) (by decide +kernel)
  · exact certificate_845100400152152934331135470251.1
  · change orderOf (-3:ZMod 845100400152152934331135470251)=845100400152152934331135470250
    rw [show (-3:ZMod 845100400152152934331135470251)=((845100400152152934331135470248:ℕ):ZMod 845100400152152934331135470251) by decide +kernel]
    exact certificate_845100400152152934331135470251.2

/-- The Boole period polynomial for prime period 167 is irreducible over the rationals. -/
theorem irreducible_167 : Irreducible (OMA.S_mo_503833.g 167) := by
  apply irreducible_criterion 167 (by decide +kernel) (by decide +kernel)
  · exact certificate_62357403192785191176690552862561408838653121833643.1
  · change orderOf (-3:ZMod 62357403192785191176690552862561408838653121833643)=62357403192785191176690552862561408838653121833642
    rw [show (-3:ZMod 62357403192785191176690552862561408838653121833643)=((62357403192785191176690552862561408838653121833640:ℕ):ZMod 62357403192785191176690552862561408838653121833643) by decide +kernel]
    exact certificate_62357403192785191176690552862561408838653121833643.2

/-- The Boole period polynomial for prime period 191 is irreducible over the rationals. -/
theorem irreducible_191 : Irreducible (OMA.S_mo_503833.g 191) := by
  apply irreducible_criterion 191 (by decide +kernel) (by decide +kernel)
  · exact certificate_1046183622564446793972631570534611069350392574077339085483.1
  · change orderOf (-3:ZMod 1046183622564446793972631570534611069350392574077339085483)=1046183622564446793972631570534611069350392574077339085482
    rw [show (-3:ZMod 1046183622564446793972631570534611069350392574077339085483)=((1046183622564446793972631570534611069350392574077339085480:ℕ):ZMod 1046183622564446793972631570534611069350392574077339085483) by decide +kernel]
    exact certificate_1046183622564446793972631570534611069350392574077339085483.2

end OMA.BoolePrimeCases
