import OMAReductions.R_oeis_a216217_R1

-- Step oeis-a216217.R1.H1: hypothesis H1 of reduction oeis-a216217.R1
-- Credit: @58trgrgy2s-oss
-- H1: for 2 ≤ n ≤ 40, some k ≥ 1 makes 6^n − 2k·3^n ± 1 twin primes exactly when n ≠ 5. Explicit k per n (k ≤ 2154);
-- large primes (up to 32 digits) proved by Lucas–Pratt certificates checked in the kernel; n = 5 by exhaustion.

namespace OMA.P_oeis_a216217_R1_H1

open OMA.S_oeis_a216217

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb


theorem pr_1246589 : Nat.Prime 1246589 := by
  refine lucas_cert 1246589 2 3 [2, 2, 7, 211, 211] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1246591 : Nat.Prime 1246591 := by
  refine lucas_cert 1246591 3 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 19] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_9723401 : Nat.Prime 9723401 := by
  refine lucas_cert 9723401 3 3 [2, 2, 2, 5, 5, 61, 797] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_9723403 : Nat.Prime 9723403 := by
  refine lucas_cert 9723403 2 3 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 19] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_57395627 : Nat.Prime 57395627 := by
  refine lucas_cert 57395627 2 4 [2, 23, 43, 29017] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_57395629 : Nat.Prime 57395629 := by
  refine lucas_cert 57395629 10 4 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5152447 : Nat.Prime 5152447 := by
  refine lucas_cert 5152447 3 3 [2, 3, 3, 13, 97, 227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_360671291 : Nat.Prime 360671291 := by
  refine lucas_cert 360671291 2 4 [2, 5, 7, 5152447] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_5152447 | norm_num

theorem pr_360671293 : Nat.Prime 360671293 := by
  refine lucas_cert 360671293 7 4 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 509] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4799651 : Nat.Prime 4799651 := by
  refine lucas_cert 4799651 2 3 [2, 5, 5, 59, 1627] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2140644347 : Nat.Prime 2140644347 := by
  refine lucas_cert 2140644347 2 4 [2, 223, 4799651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4799651 | norm_num

theorem pr_2140644349 : Nat.Prime 2140644349 := by
  refine lucas_cert 2140644349 6 4 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 53] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_573666403 : Nat.Prime 573666403 := by
  refine lucas_cert 573666403 2 4 [2, 3, 137, 697891] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12620660867 : Nat.Prime 12620660867 := by
  refine lucas_cert 12620660867 2 5 [2, 11, 573666403] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_573666403 | norm_num

theorem pr_12620660869 : Nat.Prime 12620660869 := by
  refine lucas_cert 12620660869 6 5 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1979] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_77876301257 : Nat.Prime 77876301257 := by
  refine lucas_cert 77876301257 3 5 [2, 2, 2, 13, 1021, 733409] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_77876301259 : Nat.Prime 77876301259 := by
  refine lucas_cert 77876301259 2 5 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 1163] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_36702073 : Nat.Prime 36702073 := by
  refine lucas_cert 36702073 13 4 [2, 2, 2, 3, 3, 3, 3, 11, 19, 271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_469639726109 : Nat.Prime 469639726109 := by
  refine lucas_cert 469639726109 2 5 [2, 2, 7, 457, 36702073] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_36702073 | norm_num

theorem pr_469639726111 : Nat.Prime 469639726111 := by
  refine lucas_cert 469639726111 6 5 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 1091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_704567205967 : Nat.Prime 704567205967 := by
  refine lucas_cert 704567205967 3 5 [2, 3, 13, 31, 37, 257, 30643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2818268823869 : Nat.Prime 2818268823869 := by
  refine lucas_cert 2818268823869 2 6 [2, 2, 704567205967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_704567205967 | norm_num

theorem pr_2818268823871 : Nat.Prime 2818268823871 := by
  refine lucas_cert 2818268823871 3 6 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 6547] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16863122484539 : Nat.Prime 16863122484539 := by
  refine lucas_cert 16863122484539 2 6 [2, 11, 797869, 960691] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16863122484541 : Nat.Prime 16863122484541 := by
  refine lucas_cert 16863122484541 2 6 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 6529] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3280681 : Nat.Prime 3280681 := by
  refine lucas_cert 3280681 19 3 [2, 2, 2, 3, 3, 5, 13, 701] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_101508817163867 : Nat.Prime 101508817163867 := by
  refine lucas_cert 101508817163867 2 6 [2, 7, 19, 293, 397, 3280681] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3280681 | norm_num

theorem pr_101508817163869 : Nat.Prime 101508817163869 := by
  refine lucas_cert 101508817163869 2 6 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 31, 2113] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_609287679799541 : Nat.Prime 609287679799541 := by
  refine lucas_cert 609287679799541 2 7 [2, 2, 5, 7, 223, 331, 3613, 16319] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_609287679799543 : Nat.Prime 609287679799543 := by
  refine lucas_cert 609287679799543 3 7 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 41, 2131] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_47990990731 : Nat.Prime 47990990731 := by
  refine lucas_cert 47990990731 2 5 [2, 3, 5, 197, 269, 30187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45687423175913 : Nat.Prime 45687423175913 := by
  refine lucas_cert 45687423175913 3 6 [2, 2, 2, 7, 17, 47990990731] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_47990990731 | norm_num

theorem pr_3654993854073041 : Nat.Prime 3654993854073041 := by
  refine lucas_cert 3654993854073041 3 7 [2, 2, 2, 2, 5, 45687423175913] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_45687423175913 | norm_num

theorem pr_3654993854073043 : Nat.Prime 3654993854073043 := by
  refine lucas_cert 3654993854073043 2 7 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 89, 151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3583841 : Nat.Prime 3583841 := by
  refine lucas_cert 3583841 6 3 [2, 2, 2, 2, 2, 5, 13, 1723] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_58852369 : Nat.Prime 58852369 := by
  refine lucas_cert 58852369 19 4 [2, 2, 2, 2, 3, 3, 17, 29, 829] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_21935423428810217 : Nat.Prime 21935423428810217 := by
  refine lucas_cert 21935423428810217 5 7 [2, 2, 2, 13, 3583841, 58852369] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3583841 | exact pr_58852369 | norm_num

theorem pr_21935423428810219 : Nat.Prime 21935423428810219 := by
  refine lucas_cert 21935423428810219 2 7 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 373, 937] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_131620887934717301 : Nat.Prime 131620887934717301 := by
  refine lucas_cert 131620887934717301 2 8 [2, 2, 5, 5, 7, 29, 31, 37, 58741, 96233] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_131620887934717303 : Nat.Prime 131620887934717303 := by
  refine lucas_cert 131620887934717303 3 8 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 190649] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_20188067 : Nat.Prime 20188067 := by
  refine lucas_cert 20188067 2 4 [2, 23, 619, 709] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_113610850362809 : Nat.Prime 113610850362809 := by
  refine lucas_cert 113610850362809 6 6 [2, 2, 2, 29, 127, 191, 20188067] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_20188067 | norm_num

theorem pr_789595410021522551 : Nat.Prime 789595410021522551 := by
  refine lucas_cert 789595410021522551 13 8 [2, 5, 5, 139, 113610850362809] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_113610850362809 | norm_num

theorem pr_789595410021522553 : Nat.Prime 789595410021522553 := by
  refine lucas_cert 789595410021522553 13 8 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 149771] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_817915379 : Nat.Prime 817915379 := by
  refine lucas_cert 817915379 6 4 [2, 7, 103, 567209] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4738303387769548139 : Nat.Prime 4738303387769548139 := by
  refine lucas_cert 4738303387769548139 2 8 [2, 6373, 454507, 817915379] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_817915379 | norm_num

theorem pr_4738303387769548141 : Nat.Prime 4738303387769548141 := by
  refine lucas_cert 4738303387769548141 2 8 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 743, 1129] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12566747 : Nat.Prime 12566747 := by
  refine lucas_cert 12566747 2 3 [2, 41, 331, 463] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1582907452121 : Nat.Prime 1582907452121 := by
  refine lucas_cert 1582907452121 6 6 [2, 2, 2, 5, 47, 67, 12566747] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12566747 | norm_num

theorem pr_3165814904243 : Nat.Prime 3165814904243 := by
  refine lucas_cert 3165814904243 2 6 [2, 1582907452121] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_1582907452121 | norm_num

theorem pr_28430037232501306247 : Nat.Prime 28430037232501306247 := by
  refine lucas_cert 28430037232501306247 5 9 [2, 13, 13, 163, 163, 3165814904243] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3165814904243 | norm_num

theorem pr_28430037232501306249 : Nat.Prime 28430037232501306249 := by
  refine lucas_cert 28430037232501306249 23 9 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11, 67, 271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_104097311 : Nat.Prime 104097311 := by
  refine lucas_cert 104097311 13 4 [2, 5, 23, 452597] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_170581026624609589451 : Nat.Prime 170581026624609589451 := by
  refine lucas_cert 170581026624609589451 2 9 [2, 5, 5, 7, 7, 11, 47, 67, 19309, 104097311] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_104097311 | norm_num

theorem pr_170581026624609589453 : Nat.Prime 170581026624609589453 := by
  refine lucas_cert 170581026624609589453 2 9 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 359, 2749] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_15051252925329035711 : Nat.Prime 15051252925329035711 := by
  refine lucas_cert 15051252925329035711 7 8 [2, 5, 9239, 20593, 25301, 312673] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1023485198922374428349 : Nat.Prime 1023485198922374428349 := by
  refine lucas_cert 1023485198922374428349 2 9 [2, 2, 17, 15051252925329035711] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_15051252925329035711 | norm_num

theorem pr_1023485198922374428351 : Nat.Prime 1023485198922374428351 := by
  refine lucas_cert 1023485198922374428351 3 9 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 11, 79, 3089] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_373167763 : Nat.Prime 373167763 := by
  refine lucas_cert 373167763 3 4 [2, 3, 11, 283, 19979] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_23882736833 : Nat.Prime 23882736833 := by
  refine lucas_cert 23882736833 3 5 [2, 2, 2, 2, 2, 2, 373167763] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_373167763 | norm_num

theorem pr_5158671155929 : Nat.Prime 5158671155929 := by
  refine lucas_cert 5158671155929 13 6 [2, 2, 2, 3, 3, 3, 23882736833] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_23882736833 | norm_num

theorem pr_3776147286140029 : Nat.Prime 3776147286140029 := by
  refine lucas_cert 3776147286140029 2 7 [2, 2, 3, 61, 5158671155929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5158671155929 | norm_num

theorem pr_5482965859475322109 : Nat.Prime 5482965859475322109 := by
  refine lucas_cert 5482965859475322109 7 8 [2, 2, 3, 11, 11, 3776147286140029] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3776147286140029 | norm_num

theorem pr_6140921762612360762081 : Nat.Prime 6140921762612360762081 := by
  refine lucas_cert 6140921762612360762081 3 10 [2, 2, 2, 2, 2, 5, 7, 5482965859475322109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5482965859475322109 | norm_num

theorem pr_6140921762612360762083 : Nat.Prime 6140921762612360762083 := by
  refine lucas_cert 6140921762612360762083 3 10 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 67, 269, 677] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3403029913 : Nat.Prime 3403029913 := by
  refine lucas_cert 3403029913 5 4 [2, 2, 2, 3, 79, 757, 2371] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_115703017043 : Nat.Prime 115703017043 := by
  refine lucas_cert 115703017043 2 5 [2, 17, 3403029913] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_3403029913 | norm_num

theorem pr_2318688461541721 : Nat.Prime 2318688461541721 := by
  refine lucas_cert 2318688461541721 7 7 [2, 2, 2, 3, 5, 167, 115703017043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_115703017043 | norm_num

theorem pr_36845647659097949062889 : Nat.Prime 36845647659097949062889 := by
  refine lucas_cert 36845647659097949062889 3 10 [2, 2, 2, 7, 283763, 2318688461541721] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2318688461541721 | norm_num

theorem pr_36845647659097949062891 : Nat.Prime 36845647659097949062891 := by
  refine lucas_cert 36845647659097949062891 13 10 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 23, 401, 5821] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_122429647 : Nat.Prime 122429647 := by
  refine lucas_cert 122429647 3 4 [2, 3, 3, 89, 76423] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_188725090193 : Nat.Prime 188725090193 := by
  refine lucas_cert 188725090193 3 5 [2, 2, 2, 2, 23, 5021, 102139] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_27634233222157093637717 : Nat.Prime 27634233222157093637717 := by
  refine lucas_cert 27634233222157093637717 2 10 [2, 2, 13, 23, 122429647, 188725090193] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_122429647 | exact pr_188725090193 | norm_num

theorem pr_221073865777256749101737 : Nat.Prime 221073865777256749101737 := by
  refine lucas_cert 221073865777256749101737 3 10 [2, 2, 2, 27634233222157093637717] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_27634233222157093637717 | norm_num

theorem pr_221073865777256749101739 : Nat.Prime 221073865777256749101739 := by
  refine lucas_cert 221073865777256749101739 2 10 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 43, 462421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1388669 : Nat.Prime 1388669 := by
  refine lucas_cert 1388669 2 3 [2, 2, 347167] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_2777339 : Nat.Prime 2777339 := by
  refine lucas_cert 2777339 2 3 [2, 1388669] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_1388669 | norm_num

theorem pr_3371689547 : Nat.Prime 3371689547 := by
  refine lucas_cert 3371689547 2 4 [2, 607, 2777339] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2777339 | norm_num

theorem pr_19228063 : Nat.Prime 19228063 := by
  refine lucas_cert 19228063 5 4 [2, 3, 7, 67, 6833] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_24117153957730575493 : Nat.Prime 24117153957730575493 := by
  refine lucas_cert 24117153957730575493 2 9 [2, 2, 3, 31, 19228063, 3371689547] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_19228063 | exact pr_3371689547 | norm_num

theorem pr_1326443467675181652115001 : Nat.Prime 1326443467675181652115001 := by
  refine lucas_cert 1326443467675181652115001 3 11 [2, 2, 2, 5, 5, 5, 5, 11, 24117153957730575493] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_24117153957730575493 | norm_num

theorem pr_1073741783 : Nat.Prime 1073741783 := by
  refine lucas_cert 1073741783 5 4 [2, 6269, 85639] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_1326443467675181652115003 : Nat.Prime 1326443467675181652115003 := by
  refine lucas_cert 1326443467675181652115003 3 11 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1073741783] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1073741783 | norm_num

theorem pr_8210007924763 : Nat.Prime 8210007924763 := by
  refine lucas_cert 8210007924763 7 6 [2, 3, 7, 7, 23, 233, 733, 7109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_11576111173915831 : Nat.Prime 11576111173915831 := by
  refine lucas_cert 11576111173915831 3 7 [2, 3, 5, 47, 8210007924763] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_8210007924763 | norm_num

theorem pr_3153193770440585374429 : Nat.Prime 3153193770440585374429 := by
  refine lucas_cert 3153193770440585374429 2 9 [2, 2, 3, 22699, 11576111173915831] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_11576111173915831 | norm_num

theorem pr_7958661076592037485058797 : Nat.Prime 7958661076592037485058797 := by
  refine lucas_cert 7958661076592037485058797 2 11 [2, 2, 631, 3153193770440585374429] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_3153193770440585374429 | norm_num

theorem pr_18046081 : Nat.Prime 18046081 := by
  refine lucas_cert 18046081 17 4 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 13, 241] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7958661076592037485058799 : Nat.Prime 7958661076592037485058799 := by
  refine lucas_cert 7958661076592037485058799 3 11 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 17, 18046081] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_18046081 | norm_num

theorem pr_9779929 : Nat.Prime 9779929 := by
  refine lucas_cert 9779929 7 3 [2, 2, 2, 3, 97, 4201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_47751964680652843612585427 : Nat.Prime 47751964680652843612585427 := by
  refine lucas_cert 47751964680652843612585427 2 11 [2, 787, 52177, 130513, 455531, 9779929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_9779929 | norm_num

theorem pr_47751964680652843612585429 : Nat.Prime 47751964680652843612585429 := by
  refine lucas_cert 47751964680652843612585429 2 11 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 73, 754297] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_70281989 : Nat.Prime 70281989 := by
  refine lucas_cert 70281989 2 4 [2, 2, 7, 19, 132109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2932024017103 : Nat.Prime 2932024017103 := by
  refine lucas_cert 2932024017103 3 6 [2, 3, 17, 409, 70281989] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_70281989 | norm_num

theorem pr_1471876056585707 : Nat.Prime 1471876056585707 := by
  refine lucas_cert 1471876056585707 2 7 [2, 251, 2932024017103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2932024017103 | norm_num

theorem pr_1842282497481839680793 : Nat.Prime 1842282497481839680793 := by
  refine lucas_cert 1842282497481839680793 3 9 [2, 2, 2, 7, 7, 31, 103, 1471876056585707] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1471876056585707 | norm_num

theorem pr_298449764592058028288467 : Nat.Prime 298449764592058028288467 := by
  refine lucas_cert 298449764592058028288467 2 10 [2, 3, 3, 3, 3, 1842282497481839680793] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1842282497481839680793 | norm_num

theorem pr_28651177400837570715692833 : Nat.Prime 28651177400837570715692833 := by
  refine lucas_cert 28651177400837570715692833 10 11 [2, 2, 2, 2, 2, 3, 298449764592058028288467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_298449764592058028288467 | norm_num

theorem pr_286511774008375707156928331 : Nat.Prime 286511774008375707156928331 := by
  refine lucas_cert 286511774008375707156928331 2 11 [2, 5, 28651177400837570715692833] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_28651177400837570715692833 | norm_num

theorem pr_286511774008375707156928333 : Nat.Prime 286511774008375707156928333 := by
  refine lucas_cert 286511774008375707156928333 2 11 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 11, 313, 178207] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4598831 : Nat.Prime 4598831 := by
  refine lucas_cert 4598831 23 3 [2, 5, 459883] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_2127925092011 : Nat.Prime 2127925092011 := by
  refine lucas_cert 2127925092011 6 6 [2, 5, 46271, 4598831] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_4598831 | norm_num

theorem pr_1719070766027161194302855657 : Nat.Prime 1719070766027161194302855657 := by
  refine lucas_cert 1719070766027161194302855657 3 12 [2, 2, 2, 29, 151, 223, 10037, 10303, 2127925092011] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2127925092011 | norm_num

theorem pr_1719070766027161194302855659 : Nat.Prime 1719070766027161194302855659 := by
  refine lucas_cert 1719070766027161194302855659 2 12 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 131, 907, 48197] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5233577 : Nat.Prime 5233577 := by
  refine lucas_cert 5233577 3 3 [2, 2, 2, 37, 17681] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5112383153 : Nat.Prime 5112383153 := by
  refine lucas_cert 5112383153 3 5 [2, 2, 2, 2, 41, 1367, 5701] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3650241571243 : Nat.Prime 3650241571243 := by
  refine lucas_cert 3650241571243 2 6 [2, 3, 7, 17, 5112383153] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5112383153 | norm_num

theorem pr_14600966284973 : Nat.Prime 14600966284973 := by
  refine lucas_cert 14600966284973 2 6 [2, 2, 3650241571243] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_3650241571243 | norm_num

theorem pr_292019325699461 : Nat.Prime 292019325699461 := by
  refine lucas_cert 292019325699461 2 7 [2, 2, 5, 14600966284973] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_14600966284973 | norm_num

theorem pr_2336154605595689 : Nat.Prime 2336154605595689 := by
  refine lucas_cert 2336154605595689 3 7 [2, 2, 2, 292019325699461] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_292019325699461 | norm_num

theorem pr_10314424635487761613630903649 : Nat.Prime 10314424635487761613630903649 := by
  refine lucas_cert 10314424635487761613630903649 6 12 [2, 2, 2, 2, 2, 41, 643, 5233577, 2336154605595689] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5233577 | exact pr_2336154605595689 | norm_num

theorem pr_1498789 : Nat.Prime 1498789 := by
  refine lucas_cert 1498789 2 3 [2, 2, 3, 3, 17, 31, 79] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10314424635487761613630903651 : Nat.Prime 10314424635487761613630903651 := by
  refine lucas_cert 10314424635487761613630903651 3 12 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 131, 1498789] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1498789 | norm_num

theorem pr_5981489 : Nat.Prime 5981489 := by
  refine lucas_cert 5981489 3 3 [2, 2, 2, 2, 283, 1321] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3457300643 : Nat.Prime 3457300643 := by
  refine lucas_cert 3457300643 2 4 [2, 17, 17, 5981489] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_5981489 | norm_num

theorem pr_1584157 : Nat.Prime 1584157 := by
  refine lucas_cert 1584157 2 3 [2, 2, 3, 7, 18859] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10953814029425903 : Nat.Prime 10953814029425903 := by
  refine lucas_cert 10953814029425903 5 7 [2, 1584157, 3457300643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1584157 | exact pr_3457300643 | norm_num

theorem pr_1858477483 : Nat.Prime 1858477483 := by
  refine lucas_cert 1858477483 2 4 [2, 3, 3, 1489, 69341] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_29735639729 : Nat.Prime 29735639729 := by
  refine lucas_cert 29735639729 3 5 [2, 2, 2, 2, 1858477483] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1858477483 | norm_num

theorem pr_61886546851120146698615054531 : Nat.Prime 61886546851120146698615054531 := by
  refine lucas_cert 61886546851120146698615054531 2 12 [2, 5, 19, 29735639729, 10953814029425903] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29735639729 | exact pr_10953814029425903 | norm_num

theorem pr_61886546851120146698615054533 : Nat.Prime 61886546851120146698615054533 := by
  refine lucas_cert 61886546851120146698615054533 2 12 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11, 11, 4759, 59669] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_668367521 : Nat.Prime 668367521 := by
  refine lucas_cert 668367521 3 4 [2, 2, 2, 2, 2, 5, 1657, 2521] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_17935243 : Nat.Prime 17935243 := by
  refine lucas_cert 17935243 2 4 [2, 3, 13, 229939] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1921181 : Nat.Prime 1921181 := by
  refine lucas_cert 1921181 2 3 [2, 2, 5, 96059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_292400812823707739 : Nat.Prime 292400812823707739 := by
  refine lucas_cert 292400812823707739 2 8 [2, 4243, 1921181, 17935243] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1921181 | exact pr_17935243 | norm_num

theorem pr_371319292170196447933495536101 : Nat.Prime 371319292170196447933495536101 := by
  refine lucas_cert 371319292170196447933495536101 3 13 [2, 2, 5, 5, 19, 668367521, 292400812823707739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_668367521 | exact pr_292400812823707739 | norm_num

theorem pr_371319292170196447933495536103 : Nat.Prime 371319292170196447933495536103 := by
  refine lucas_cert 371319292170196447933495536103 3 13 [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 297391, 462149] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3253519 : Nat.Prime 3253519 := by
  refine lucas_cert 3253519 6 3 [2, 3, 3, 180751] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_20492729 : Nat.Prime 20492729 := by
  refine lucas_cert 20492729 3 4 [2, 2, 2, 197, 13003] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_19616543 : Nat.Prime 19616543 := by
  refine lucas_cert 19616543 5 4 [2, 11, 891661] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_123010928882449183 : Nat.Prime 123010928882449183 := by
  refine lucas_cert 123010928882449183 3 8 [2, 3, 3, 17, 19616543, 20492729] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_19616543 | exact pr_20492729 | norm_num

theorem pr_2227915746618141545830990714751 : Nat.Prime 2227915746618141545830990714751 := by
  refine lucas_cert 2227915746618141545830990714751 13 13 [2, 5, 5, 5, 7, 3181, 3253519, 123010928882449183] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3253519 | exact pr_123010928882449183 | norm_num

theorem pr_1861711 : Nat.Prime 1861711 := by
  refine lucas_cert 1861711 11 3 [2, 3, 5, 62057] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2227915746618141545830990714753 : Nat.Prime 2227915746618141545830990714753 := by
  refine lucas_cert 2227915746618141545830990714753 5 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 769, 1861711] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1861711 | norm_num

theorem pr_2267813 : Nat.Prime 2267813 := by
  refine lucas_cert 2267813 2 3 [2, 2, 311, 1823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16617073192429 : Nat.Prime 16617073192429 := by
  refine lucas_cert 16617073192429 2 6 [2, 2, 3, 41, 53, 281, 2267813] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2267813 | norm_num

theorem pr_1395834148164037 : Nat.Prime 1395834148164037 := by
  refine lucas_cert 1395834148164037 2 7 [2, 2, 3, 7, 16617073192429] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_16617073192429 | norm_num

theorem pr_13367494527804573831015154625267 : Nat.Prime 13367494527804573831015154625267 := by
  refine lucas_cert 13367494527804573831015154625267 2 13 [2, 7, 13, 13033, 59581, 67763, 1395834148164037] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1395834148164037 | norm_num

theorem pr_274877906717 : Nat.Prime 274877906717 := by
  refine lucas_cert 274877906717 2 5 [2, 2, 7, 229, 5501, 7793] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13367494527804573831015154625269 : Nat.Prime 13367494527804573831015154625269 := by
  refine lucas_cert 13367494527804573831015154625269 7 13 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 274877906717] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_274877906717 | norm_num



theorem main_H1 : ∀ n : ℕ, 2 ≤ n → n ≤ 40 → ((¬ ∃ k : ℕ, 1 ≤ k ∧ IsTwinPair n k) ↔ n = 5) := by
  intro n h1 h2
  unfold IsTwinPair
  interval_cases n
  · refine ⟨fun h => absurd ⟨1, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 2 - 2 * 1 * 3 ^ 2 - 1 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17)
    · rw [show 6 ^ 2 - 2 * 1 * 3 ^ 2 + 1 = 19 by norm_num]; exact (by norm_num : Nat.Prime 19)
  · refine ⟨fun h => absurd ⟨2, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 3 - 2 * 2 * 3 ^ 3 - 1 = 107 by norm_num]; exact (by norm_num : Nat.Prime 107)
    · rw [show 6 ^ 3 - 2 * 2 * 3 ^ 3 + 1 = 109 by norm_num]; exact (by norm_num : Nat.Prime 109)
  · refine ⟨fun h => absurd ⟨3, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 4 - 2 * 3 * 3 ^ 4 - 1 = 809 by norm_num]; exact (by norm_num : Nat.Prime 809)
    · rw [show 6 ^ 4 - 2 * 3 * 3 ^ 4 + 1 = 811 by norm_num]; exact (by norm_num : Nat.Prime 811)
  · -- n = 5: no k works (for k ≥ 16 the expression truncates to 0)
    refine ⟨fun _ => rfl, fun _ => ?_⟩
    rintro ⟨k, hk, h1, h2⟩
    by_cases hk16 : 16 ≤ k
    · have : 6 ^ 5 - 2 * k * 3 ^ 5 = 0 := by
        have : 6 ^ 5 ≤ 2 * k * 3 ^ 5 := by nlinarith
        omega
      rw [this] at h1; norm_num at h1
    · interval_cases k <;> first | (norm_num at h1; done) | (norm_num at h2; done) | (norm_num at h1 h2)
  · refine ⟨fun h => absurd ⟨3, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 6 - 2 * 3 * 3 ^ 6 - 1 = 42281 by norm_num]; exact (by norm_num : Nat.Prime 42281)
    · rw [show 6 ^ 6 - 2 * 3 * 3 ^ 6 + 1 = 42283 by norm_num]; exact (by norm_num : Nat.Prime 42283)
  · refine ⟨fun h => absurd ⟨11, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 7 - 2 * 11 * 3 ^ 7 - 1 = 231821 by norm_num]; exact (by norm_num : Nat.Prime 231821)
    · rw [show 6 ^ 7 - 2 * 11 * 3 ^ 7 + 1 = 231823 by norm_num]; exact (by norm_num : Nat.Prime 231823)
  · refine ⟨fun h => absurd ⟨33, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 8 - 2 * 33 * 3 ^ 8 - 1 = 1246589 by norm_num]; exact pr_1246589
    · rw [show 6 ^ 8 - 2 * 33 * 3 ^ 8 + 1 = 1246591 by norm_num]; exact pr_1246591
  · refine ⟨fun h => absurd ⟨9, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 9 - 2 * 9 * 3 ^ 9 - 1 = 9723401 by norm_num]; exact pr_9723401
    · rw [show 6 ^ 9 - 2 * 9 * 3 ^ 9 + 1 = 9723403 by norm_num]; exact pr_9723403
  · refine ⟨fun h => absurd ⟨26, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 10 - 2 * 26 * 3 ^ 10 - 1 = 57395627 by norm_num]; exact pr_57395627
    · rw [show 6 ^ 10 - 2 * 26 * 3 ^ 10 + 1 = 57395629 by norm_num]; exact pr_57395629
  · refine ⟨fun h => absurd ⟨6, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 11 - 2 * 6 * 3 ^ 11 - 1 = 360671291 by norm_num]; exact pr_360671291
    · rw [show 6 ^ 11 - 2 * 6 * 3 ^ 11 + 1 = 360671293 by norm_num]; exact pr_360671293
  · refine ⟨fun h => absurd ⟨34, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 12 - 2 * 34 * 3 ^ 12 - 1 = 2140644347 by norm_num]; exact pr_2140644347
    · rw [show 6 ^ 12 - 2 * 34 * 3 ^ 12 + 1 = 2140644349 by norm_num]; exact pr_2140644349
  · refine ⟨fun h => absurd ⟨138, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 13 - 2 * 138 * 3 ^ 13 - 1 = 12620660867 by norm_num]; exact pr_12620660867
    · rw [show 6 ^ 13 - 2 * 138 * 3 ^ 13 + 1 = 12620660869 by norm_num]; exact pr_12620660869
  · refine ⟨fun h => absurd ⟨51, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 14 - 2 * 51 * 3 ^ 14 - 1 = 77876301257 by norm_num]; exact pr_77876301257
    · rw [show 6 ^ 14 - 2 * 51 * 3 ^ 14 + 1 = 77876301259 by norm_num]; exact pr_77876301259
  · refine ⟨fun h => absurd ⟨19, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 15 - 2 * 19 * 3 ^ 15 - 1 = 469639726109 by norm_num]; exact pr_469639726109
    · rw [show 6 ^ 15 - 2 * 19 * 3 ^ 15 + 1 = 469639726111 by norm_num]; exact pr_469639726111
  · refine ⟨fun h => absurd ⟨33, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 16 - 2 * 33 * 3 ^ 16 - 1 = 2818268823869 by norm_num]; exact pr_2818268823869
    · rw [show 6 ^ 16 - 2 * 33 * 3 ^ 16 + 1 = 2818268823871 by norm_num]; exact pr_2818268823871
  · refine ⟨fun h => absurd ⟨246, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 17 - 2 * 246 * 3 ^ 17 - 1 = 16863122484539 by norm_num]; exact pr_16863122484539
    · rw [show 6 ^ 17 - 2 * 246 * 3 ^ 17 + 1 = 16863122484541 by norm_num]; exact pr_16863122484541
  · refine ⟨fun h => absurd ⟨66, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 18 - 2 * 66 * 3 ^ 18 - 1 = 101508817163867 by norm_num]; exact pr_101508817163867
    · rw [show 6 ^ 18 - 2 * 66 * 3 ^ 18 + 1 = 101508817163869 by norm_num]; exact pr_101508817163869
  · refine ⟨fun h => absurd ⟨31, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 19 - 2 * 31 * 3 ^ 19 - 1 = 609287679799541 by norm_num]; exact pr_609287679799541
    · rw [show 6 ^ 19 - 2 * 31 * 3 ^ 19 + 1 = 609287679799543 by norm_num]; exact pr_609287679799543
  · refine ⟨fun h => absurd ⟨167, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 20 - 2 * 167 * 3 ^ 20 - 1 = 3654993854073041 by norm_num]; exact pr_3654993854073041
    · rw [show 6 ^ 20 - 2 * 167 * 3 ^ 20 + 1 = 3654993854073043 by norm_num]; exact pr_3654993854073043
  · refine ⟨fun h => absurd ⟨73, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 21 - 2 * 73 * 3 ^ 21 - 1 = 21935423428810217 by norm_num]; exact pr_21935423428810217
    · rw [show 6 ^ 21 - 2 * 73 * 3 ^ 21 + 1 = 21935423428810219 by norm_num]; exact pr_21935423428810219
  · refine ⟨fun h => absurd ⟨13, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 22 - 2 * 13 * 3 ^ 22 - 1 = 131620887934717301 by norm_num]; exact pr_131620887934717301
    · rw [show 6 ^ 22 - 2 * 13 * 3 ^ 22 + 1 = 131620887934717303 by norm_num]; exact pr_131620887934717303
  · refine ⟨fun h => absurd ⟨716, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 23 - 2 * 716 * 3 ^ 23 - 1 = 789595410021522551 by norm_num]; exact pr_789595410021522551
    · rw [show 6 ^ 23 - 2 * 716 * 3 ^ 23 + 1 = 789595410021522553 by norm_num]; exact pr_789595410021522553
  · refine ⟨fun h => absurd ⟨138, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 24 - 2 * 138 * 3 ^ 24 - 1 = 4738303387769548139 by norm_num]; exact pr_4738303387769548139
    · rw [show 6 ^ 24 - 2 * 138 * 3 ^ 24 + 1 = 4738303387769548141 by norm_num]; exact pr_4738303387769548141
  · refine ⟨fun h => absurd ⟨148, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 25 - 2 * 148 * 3 ^ 25 - 1 = 28430037232501306247 by norm_num]; exact pr_28430037232501306247
    · rw [show 6 ^ 25 - 2 * 148 * 3 ^ 25 + 1 = 28430037232501306249 by norm_num]; exact pr_28430037232501306249
  · refine ⟨fun h => absurd ⟨138, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 26 - 2 * 138 * 3 ^ 26 - 1 = 170581026624609589451 by norm_num]; exact pr_170581026624609589451
    · rw [show 6 ^ 26 - 2 * 138 * 3 ^ 26 + 1 = 170581026624609589453 by norm_num]; exact pr_170581026624609589453
  · refine ⟨fun h => absurd ⟨339, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 27 - 2 * 339 * 3 ^ 27 - 1 = 1023485198922374428349 by norm_num]; exact pr_1023485198922374428349
    · rw [show 6 ^ 27 - 2 * 339 * 3 ^ 27 + 1 = 1023485198922374428351 by norm_num]; exact pr_1023485198922374428351
  · refine ⟨fun h => absurd ⟨447, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 28 - 2 * 447 * 3 ^ 28 - 1 = 6140921762612360762081 by norm_num]; exact pr_6140921762612360762081
    · rw [show 6 ^ 28 - 2 * 447 * 3 ^ 28 + 1 = 6140921762612360762083 by norm_num]; exact pr_6140921762612360762083
  · refine ⟨fun h => absurd ⟨41, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 29 - 2 * 41 * 3 ^ 29 - 1 = 36845647659097949062889 by norm_num]; exact pr_36845647659097949062889
    · rw [show 6 ^ 29 - 2 * 41 * 3 ^ 29 + 1 = 36845647659097949062891 by norm_num]; exact pr_36845647659097949062891
  · refine ⟨fun h => absurd ⟨131, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 30 - 2 * 131 * 3 ^ 30 - 1 = 221073865777256749101737 by norm_num]; exact pr_221073865777256749101737
    · rw [show 6 ^ 30 - 2 * 131 * 3 ^ 30 + 1 = 221073865777256749101739 by norm_num]; exact pr_221073865777256749101739
  · refine ⟨fun h => absurd ⟨41, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 31 - 2 * 41 * 3 ^ 31 - 1 = 1326443467675181652115001 by norm_num]; exact pr_1326443467675181652115001
    · rw [show 6 ^ 31 - 2 * 41 * 3 ^ 31 + 1 = 1326443467675181652115003 by norm_num]; exact pr_1326443467675181652115003
  · refine ⟨fun h => absurd ⟨9, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 32 - 2 * 9 * 3 ^ 32 - 1 = 7958661076592037485058797 by norm_num]; exact pr_7958661076592037485058797
    · rw [show 6 ^ 32 - 2 * 9 * 3 ^ 32 + 1 = 7958661076592037485058799 by norm_num]; exact pr_7958661076592037485058799
  · refine ⟨fun h => absurd ⟨178, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 33 - 2 * 178 * 3 ^ 33 - 1 = 47751964680652843612585427 by norm_num]; exact pr_47751964680652843612585427
    · rw [show 6 ^ 33 - 2 * 178 * 3 ^ 33 + 1 = 47751964680652843612585429 by norm_num]; exact pr_47751964680652843612585429
  · refine ⟨fun h => absurd ⟨778, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 34 - 2 * 778 * 3 ^ 34 - 1 = 286511774008375707156928331 by norm_num]; exact pr_286511774008375707156928331
    · rw [show 6 ^ 34 - 2 * 778 * 3 ^ 34 + 1 = 286511774008375707156928333 by norm_num]; exact pr_286511774008375707156928333
  · refine ⟨fun h => absurd ⟨337, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 35 - 2 * 337 * 3 ^ 35 - 1 = 1719070766027161194302855657 by norm_num]; exact pr_1719070766027161194302855657
    · rw [show 6 ^ 35 - 2 * 337 * 3 ^ 35 + 1 = 1719070766027161194302855659 by norm_num]; exact pr_1719070766027161194302855659
  · refine ⟨fun h => absurd ⟨543, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 36 - 2 * 543 * 3 ^ 36 - 1 = 10314424635487761613630903649 by norm_num]; exact pr_10314424635487761613630903649
    · rw [show 6 ^ 36 - 2 * 543 * 3 ^ 36 + 1 = 10314424635487761613630903651 by norm_num]; exact pr_10314424635487761613630903651
  · refine ⟨fun h => absurd ⟨2154, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 37 - 2 * 2154 * 3 ^ 37 - 1 = 61886546851120146698615054531 by norm_num]; exact pr_61886546851120146698615054531
    · rw [show 6 ^ 37 - 2 * 2154 * 3 ^ 37 + 1 = 61886546851120146698615054533 by norm_num]; exact pr_61886546851120146698615054533
  · refine ⟨fun h => absurd ⟨213, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 38 - 2 * 213 * 3 ^ 38 - 1 = 371319292170196447933495536101 by norm_num]; exact pr_371319292170196447933495536101
    · rw [show 6 ^ 38 - 2 * 213 * 3 ^ 38 + 1 = 371319292170196447933495536103 by norm_num]; exact pr_371319292170196447933495536103
  · refine ⟨fun h => absurd ⟨1216, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 39 - 2 * 1216 * 3 ^ 39 - 1 = 2227915746618141545830990714751 by norm_num]; exact pr_2227915746618141545830990714751
    · rw [show 6 ^ 39 - 2 * 1216 * 3 ^ 39 + 1 = 2227915746618141545830990714753 by norm_num]; exact pr_2227915746618141545830990714753
  · refine ⟨fun h => absurd ⟨454, by norm_num, ?_, ?_⟩ h, fun h => absurd h (by norm_num)⟩
    · rw [show 6 ^ 40 - 2 * 454 * 3 ^ 40 - 1 = 13367494527804573831015154625267 by norm_num]; exact pr_13367494527804573831015154625267
    · rw [show 6 ^ 40 - 2 * 454 * 3 ^ 40 + 1 = 13367494527804573831015154625269 by norm_num]; exact pr_13367494527804573831015154625269

end OMA.P_oeis_a216217_R1_H1

theorem OMA.solution : OMA.R_oeis_a216217_R1.H1 := by
  intro n h1 h2
  exact OMA.P_oeis_a216217_R1_H1.main_H1 n h1 h2
