import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace OMA.BinaryRays
open Polynomial
private theorem wt_pack_pair (x y w : ℕ) (hx : x < 2^w) :
    (Nat.digits 2 (x + 2^w*y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  by_cases hy : y = 0
  · simp [hy]
  have hlen : (Nat.digits 2 x).length ≤ w :=
    (Nat.digits_length_le_iff (by decide) x).mpr hx
  have he := Nat.digits_append_zeroes_append_digits (b := 2) (n := x) (m := y)
    (k := w - (Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [Nat.add_sub_of_le hlen] at he
  rw [← he]
  simp

private def pack (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + q * pack q cs

private theorem pack_weight (n : ℕ) (cs : List ℕ) (h : ∀ c ∈ cs, c < 2^n) :
    (Nat.digits 2 (pack (2^n) cs)).sum =
      (cs.map fun c => (Nat.digits 2 c).sum).sum := by
  induction cs with
  | nil => simp [pack]
  | cons c cs ih =>
    rw [pack, wt_pack_pair _ _ _ (h c (by simp)), ih (fun v hv => h v (by simp [hv]))]
    rfl

private theorem pack_range (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    pack q ((List.range k).map f) = ∑ i ∈ Finset.range k, f i * q^i := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, pack, ih,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Above the total coefficient mass, changing binary block spacing preserves weight. -/
theorem polynomial_stability (P : Polynomial ℕ) (n t : ℕ)
    (hn : P.eval 1 < 2^n) (ht : P.eval 1 < 2^t) :
    (Nat.digits 2 (P.eval (2^n))).sum = (Nat.digits 2 (P.eval (2^t))).sum := by
  let k := P.natDegree+1
  let cs := (List.range k).map P.coeff
  have he (q : ℕ) : pack q cs = P.eval q := by
    rw [Polynomial.eval_eq_sum_range, pack_range]
  have bound (c : ℕ) (hc : c ∈ cs) : c ≤ P.eval 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum_of_canonicallyOrdered (f:=P.coeff)
      (Finset.mem_range.mpr <| List.mem_range.mp hi)
  rw [← he, ← he, pack_weight _ _ (fun c hc => lt_of_le_of_lt (bound c hc) hn),
    pack_weight _ _ (fun c hc => lt_of_le_of_lt (bound c hc) ht)]

noncomputable def sheet (a b c i j : ℕ) : Polynomial ℕ :=
  1 + C (2^a)*X^j + C (2^b)*X^i + C (2^c)*X^(i+j)

theorem eval_sheet (a b c i j n : ℕ) :
    (sheet a b c i j).eval (2^n) =
      1+2^(a+j*n)+2^(b+i*n)+2^(c+(i+j)*n) := by
  simp only [sheet, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_mul']

theorem stable_powers (a b c i j n t L m : ℕ)
    (hs : (sheet a b c i j).eval 1 < 2^L) (hm : 0<m)
    (hn : m*L ≤ n) (ht : m*L ≤ t) :
    (Nat.digits 2 ((1+2^(a+j*n)+2^(b+i*n)+2^(c+(i+j)*n))^m)).sum =
    (Nat.digits 2 ((1+2^(a+j*t)+2^(b+i*t)+2^(c+(i+j)*t))^m)).sum := by
  let P := sheet a b c i j
  have hlt : (P^m).eval 1 < 2^(m*L) := by
    rw [eval_pow,Nat.mul_comm m L,pow_mul]
    exact Nat.pow_lt_pow_left hs (by omega)
  have h := polynomial_stability (P^m) n t
    (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hn))
    (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) ht))
  simpa only [P,eval_pow,eval_sheet] using h

end OMA.BinaryRays
#print axioms OMA.BinaryRays.stable_powers
