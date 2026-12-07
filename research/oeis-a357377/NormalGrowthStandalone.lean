import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# OEIS A357377: least unused number whose difference from the previous term is not a substring

Source: https://oeis.org/A357377
Credit: Sudharsan Rajendiran

A357377: a(0) = 0; for n > 0, a(n) is the smallest positive number not occurring earlier such that
|a(n) - a(n-1)| does not appear in the string concatenation of a(0)..a(n-1).
The entry (Oct 2022) conjectures that the sequence is a permutation of the positive integers, and
states that in the first 200000 terms the only fixed points are 20, 24, 43 and 115 and it is likely
no more exist. Besides these, `a(0) = 0` and `a(1) = 1` are (forced) fixed points not mentioned in
that list; we state the conjecture as: the set of all `n` with `a(n) = n` is
`{0, 1, 20, 24, 43, 115}`, together with the permutation claim (for `a` restricted to `n ≥ 1`).

Conventions: the decimal string of `x` is the list of its decimal digits, most significant first,
with `0` written as `[0]` (`dstr`). The concatenation of the terms so far is the `flatMap` of
`dstr` over them, oldest first, and appearing in it means being a contiguous sublist
(`List.IsInfix`). `terms k` is the list of `a(0), ..., a(k)`, newest first; `next l` is the least
positive `m` not in `l` whose distance to `l.head` is not an infix (it always exists, since the
string is finite). `a n` is the head of `terms n` (offset 0).
-/

namespace OMA.S_oeis_a357377

/-- The decimal digit string of `x`, most significant digit first, with `dstr 0 = [0]`. -/
def dstr (x : ℕ) : List ℕ := if x = 0 then [0] else (Nat.digits 10 x).reverse

/-- The next term after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ l ∧
    ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ)))) (l.reverse.flatMap dstr)}

/-- `terms k` is `[a k, ..., a 1, a 0]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => next (terms k) :: terms k

/-- A357377(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).headD 0

end OMA.S_oeis_a357377

namespace OMA.SubstringGreedy
open OMA.S_oeis_a357377

private theorem infix_value {g k : ℕ} {s : List ℕ} (hg : 0 < g)
    (len : (dstr g).length = k) (h : (dstr g).IsInfix s) :
    g ∈ (Finset.range s.length).image
      (fun i => Nat.ofDigits 10 (((s.drop i).take k).reverse)) := by
  obtain ⟨l, r, eq⟩ := h
  have lenpos : 0 < k := by
    rw [← len, dstr, if_neg (by omega), List.length_reverse]
    have low := Nat.lt_base_pow_length_digits (b := 10) (m := g) (by decide)
    by_contra! zero
    have zz : (Nat.digits 10 g).length = 0 := by omega
    simp [zz] at low
    omega
  apply Finset.mem_image.mpr
  refine ⟨l.length, Finset.mem_range.mpr ?_, ?_⟩
  · rw [← eq]
    simp only [List.length_append]
    omega
  · rw [← eq,List.append_assoc,List.drop_left, ← len, List.take_left]
    simp [dstr, hg.ne', Nat.ofDigits_digits]

private theorem flat_length (l : List ℕ) (k : ℕ)
    (h : ∀ u ∈ l, (dstr u).length ≤ k) :
    (l.flatMap dstr).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have tail := ih (fun u hu => h u (by simp [hu]))
    have head := h a (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    omega

/-- A k+1 digit gap can block only one candidate per starting position in the history. -/
theorem next_bound (l : List ℕ) (k : ℕ)
    (bounded : ∀ v ∈ l, v < 10 ^ (k+1))
    (capacity : l.length * (k+2) < 4 * 10 ^ k) :
    next l < 10 ^ (k+1) ∧ 0 < next l ∧ next l ∉ l ∧
    ¬ (dstr (((next l : ℤ) - (l.headD 0 : ℤ)).natAbs)).IsInfix (l.reverse.flatMap dstr) := by
  classical
  let s := l.reverse.flatMap dstr
  let v := l.headD 0
  let T := 10 ^ k
  let subwords := (Finset.range s.length).image
    (fun i => Nat.ofDigits 10 (((s.drop i).take (k+1)).reverse))
  let used := l.toFinset.image (fun u : ℕ => ((u : ℤ) - (v : ℤ)).natAbs)
  have Tpos : 0 < T := pow_pos (by decide) _
  have vmax : v < 10*T := by
    cases l with
    | nil => dsimp [v]; omega
    | cons a as =>
      have h := bounded a (by simp)
      simpa [v,T,pow_succ,Nat.mul_comm] using h
  have textlen : s.length ≤ l.length * (k+1) := by
    have flat := flat_length l.reverse (k+1) (by
      intro u hu
      have ub := bounded u (List.mem_reverse.mp hu)
      by_cases uz : u=0
      · simp [dstr,uz]
      · simpa [dstr,uz] using (Nat.digits_length_le_iff (by decide : 1<10) u).mpr ub)
    simpa [s] using flat
  have usedcard : used.card ≤ l.length := Finset.card_image_le.trans l.toFinset_card_le
  have subcard : subwords.card ≤ s.length := Finset.card_image_le.trans (by simp)
  have card : (used ∪ subwords).card < (Finset.Ico T (5*T)).card := by
    have union := Finset.card_union_le used subwords
    rw [Nat.card_Ico]
    change l.length * (k+2) < 4*T at capacity
    rw [show k+2=(k+1)+1 by omega,Nat.mul_add,Nat.mul_one] at capacity
    omega
  obtain ⟨g,hg,free⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hg
  have gp : 0 < g := by omega
  have len : (dstr g).length = k+1 := by
    rw [dstr, if_neg gp.ne', List.length_reverse]
    have lower := (Nat.lt_digits_length_iff (by decide : 1<10) g).mpr lo
    have upper := (Nat.digits_length_le_iff (k:=k+1) (by decide : 1<10) g).mpr
      (by rw [pow_succ]; change g < T * 10; omega)
    omega
  let x := if v < 5*T then v+g else v-g
  have hx : 0<x ∧ x<10*T ∧ ((x:ℤ)-(v:ℤ)).natAbs=g := by
    dsimp [x]
    split <;> omega
  let C : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ¬ (dstr (((m : ℤ)-(v : ℤ)).natAbs)).IsInfix s}
  have entry : x ∈ C := by
    refine ⟨hx.1, ?_, ?_⟩
    · intro hxmem
      exact free (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨x,List.mem_toFinset.mpr hxmem,hx.2.2⟩))
    · rw [hx.2.2]
      intro appears
      exact free (Finset.mem_union_right _ (infix_value gp len appears))
  have smallest := Nat.sInf_le entry
  have legal := Nat.sInf_mem (Set.nonempty_of_mem entry)
  change sInf C < 10^(k+1) ∧ sInf C ∈ C
  refine ⟨smallest.trans_lt ?_, legal⟩
  simpa [T,pow_succ,Nat.mul_comm] using hx.2.1

private theorem terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms,ih]

/-- Every term up to index n lies below 10^(k+1) whenever the displayed
capacity is available. Taking k minimal gives a uniform O(n log n) bound. -/
theorem prefix_bound (k n : ℕ) (cap : n * (k+2) < 4*10^k) :
    ∀ v ∈ terms n, v < 10^(k+1) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have capn : n*(k+2) < 4*10^k := by
      rw [Nat.succ_mul] at cap
      omega
    have prev := ih capn
    have step := next_bound (terms n) k prev (by simpa [terms_length] using cap)
    simpa [terms] using And.intro step.1 prev

private theorem capacity_at (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n*(k+2) < 4*10^k ∧ 10^(k+1) ≤ 1000*n*(Nat.log 10 n+1) := by
  let D := Nat.log 10 n+1
  let E := Nat.log 10 D
  have dpos : 0 < D := Nat.succ_pos _
  have elog : E < D := Nat.log_lt_self 10 dpos.ne'
  have first := Nat.lt_pow_succ_log_self (by decide : 1<10) n
  have second := Nat.lt_pow_succ_log_self (by decide : 1<10) D
  have pfirst := Nat.pow_log_le_self 10 hn.ne'
  have psecond := Nat.pow_log_le_self 10 dpos.ne'
  refine ⟨D+(E+1), ?_, ?_⟩
  · have total : n*D < 10^D * 10^(E+1) :=
      (Nat.mul_lt_mul_of_pos_right first dpos).trans_le (Nat.mul_le_mul_left _ second.le)
    rw [pow_add]
    have scale : D+(E+1)+2 ≤ 4*D := by omega
    calc
      n*(D+(E+1)+2) ≤ n*(4*D) := Nat.mul_le_mul_left n scale
      _ = 4*(n*D) := by ring
      _ < 4*(10^D * 10^(E+1)) := by omega
  · have mul := Nat.mul_le_mul pfirst psecond
    change 10^((Nat.log 10 n+1)+(Nat.log 10 D+1)+1) ≤ 1000*n*D
    rw [pow_add,pow_add,pow_succ,pow_succ]
    nlinarith only [mul]

/-- Explicit growth bound for each term of Shannon's sequence. -/
theorem a_log_bound (n : ℕ) (hn : 0<n) : a n < 1000*n*(Nat.log 10 n+1) := by
  obtain ⟨k, cap, upper⟩ := capacity_at n hn
  cases n with
  | zero => omega
  | succ n =>
    apply lt_of_lt_of_le _ upper
    exact prefix_bound k (n+1) cap _ (by simp [terms,a])

/-- The minimum in the official definition is always attained. -/
theorem actual_step (n : ℕ) :
    0 < a (n+1) ∧ a (n+1) ∉ terms n ∧
    ¬ (dstr (((a (n+1) : ℤ) - (a n : ℤ)).natAbs)).IsInfix ((terms n).reverse.flatMap dstr) := by
  obtain ⟨k,cap,_⟩ := capacity_at (n+1) (Nat.succ_pos _)
  have capn : n*(k+2) < 4*10^k := by rw [Nat.succ_mul] at cap; omega
  exact (next_bound (terms n) k (prefix_bound k n capn) (by simpa [terms_length] using cap)).2

/-- The prefix contains n+1 distinct natural numbers. -/
theorem prefix_nodup (n : ℕ) : (terms n).Nodup := by
  induction n with
  | zero => simp [terms]
  | succ n ih => exact List.nodup_cons.mpr ⟨(actual_step n).2.1,ih⟩

end OMA.SubstringGreedy
