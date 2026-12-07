import OMAReductions.R_oeis_a063108_R1
import Mathlib.Tactic.Ring

/-! A decimal-prefix certificate for bounded synchronisation of A063108.
The bounds on the digit product and the growing-iterate lemma are due to
samyycX (the parent reduction). The repunit approach of asieke uses a
related digit traversal. Here the stopping barrier and prefix are arbitrary. -/

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108 OMA.R_oeis_a063108_R1

theorem product_join {p r k : ℕ} (hr : r < 10^k) :
    prodNonzeroDigits (p*10^k+r) = prodNonzeroDigits p * prodNonzeroDigits r := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [show prodNonzeroDigits 0 = 1 by decide]
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) r).2 hr
  have hd := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := k - (Nat.digits 10 r).length) (m := p) (n := r)
    (by decide) (by omega)
  rw [Nat.add_sub_of_le hlen, Nat.mul_comm (10^k) p, add_comm r] at hd
  simp [prodNonzeroDigits, ← hd, List.filter_append, List.prod_append, mul_comm]

theorem append_digit {p d : ℕ} (hd : d < 10) :
    prodNonzeroDigits (10*p+d) = prodNonzeroDigits p * max 1 d := by
  have hsingle : prodNonzeroDigits d = max 1 d := by
    interval_cases d <;> decide
  simpa [hsingle, Nat.mul_comm] using product_join (p:=p) (k:=1) hd

/-- Traverse exactly the decimal prefix cells that can contain a crossing of B.
The caller supplies a predicate on the crossing's image. -/
def scan (B : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, a, w => if a < B ∧ B ≤ a+w then accept (a+w) else true
  | h+1, a, w =>
    if B ≤ a*10^(h+1) ∨ (a+1)*10^(h+1)+w*9^(h+1) ≤ B then true
    else (List.range 10).all fun d => scan B accept h (10*a+d) (w*max 1 d)

theorem scan_sound {B : ℕ} {accept : ℕ → Bool} (h a w : ℕ)
    (hw : w = prodNonzeroDigits a) (hpass : scan B accept h a w = true)
    {r : ℕ} (hr : r < 10^h) (hlo : a*10^h+r < B)
    (hhi : B ≤ step (a*10^h+r)) : accept (step (a*10^h+r)) = true := by
  induction h generalizing a w r with
  | zero =>
    have hz : r = 0 := by simpa using hr
    subst r
    simp only [pow_zero, mul_one, add_zero] at hlo hhi ⊢
    simpa [scan, hw, hlo, show B ≤ a+prodNonzeroDigits a from hhi, step] using hpass
  | succ h ih =>
    have hlo' : ¬ B ≤ a*10^(h+1) := by omega
    have hp : prodNonzeroDigits r ≤ 9^(h+1) := by
      have hh := step_bound hr
      simp only [step] at hh
      omega
    have hhi' : ¬ (a+1)*10^(h+1)+w*9^(h+1) ≤ B := by
      simp only [step, product_join hr, ← hw] at hhi
      have := Nat.mul_le_mul_left w hp
      rw [Nat.add_mul, one_mul]
      omega
    simp only [scan, hlo', hhi', or_self, if_false, List.all_eq_true] at hpass
    let t := 10^h
    have ht : 0 < t := by dsimp [t]; positivity
    have hd : r/t < 10 := (Nat.div_lt_iff_lt_mul ht).2 (by simpa [t,pow_succ,Nat.mul_comm] using hr)
    have hr' : r%t < 10^h := Nat.mod_lt _ ht
    have heq : a*10^(h+1)+r = (10*a+r/t)*10^h+r%t := by
      have hh := Nat.div_add_mod r t
      change t*(r/t)+r%t = r at hh
      rw [pow_succ]
      calc
        _ = 10*a*10^h+(t*(r/t)+r%t) := by rw [hh]; ring
        _ = _ := by dsimp [t]; ring
    rw [heq] at hlo hhi ⊢
    exact ih _ _ (by rw [append_digit hd, hw]) (hpass _ (List.mem_range.mpr hd)) hr' hlo hhi

theorem first_crossing {B s : ℕ} (hs : s < B) :
    ∃ n : ℕ, step^[n] s < B ∧ B ≤ step (step^[n] s) := by
  let P := fun n : ℕ => B ≤ step^[n] s
  have ex : ∃ n, P n := ⟨B, by dsimp [P]; have := iterate_ge B s; omega⟩
  have he := Nat.find_spec ex
  cases hn : Nat.find ex with
  | zero => simp [P, hn, Nat.not_le_of_lt hs] at he
  | succ n =>
    have hh := Nat.find_min ex (m:=n) (by omega)
    refine ⟨n, Nat.lt_of_not_ge hh, ?_⟩
    simpa only [P, hn, Function.iterate_succ_apply'] using he

theorem reach_of_scan {B M h : ℕ} (accept : ℕ → Bool)
    (hB : B ≤ 10^h) (hc : scan B accept h 0 1 = true)
    (hgo : ∀ x, accept x = true → ∃ j : ℕ, step^[j] x = M) {s : ℕ} (hs : s < B) :
    ∃ i : ℕ, step^[i] s = M := by
  obtain ⟨n,hn,hx⟩ := first_crossing hs
  have := scan_sound h 0 1 (by decide) hc (hn.trans_le hB) (by simpa using hn) (by simpa using hx)
  obtain ⟨j, hj⟩ := hgo _ (by simpa using this)
  exact ⟨j+(n+1), by simpa only [Function.iterate_add_apply,Function.iterate_succ_apply'] using hj⟩

theorem bounded_sync_of_scan {B M : ℕ} (accept : ℕ → Bool)
    (hB : 9^20 < B) (hB' : B ≤ 10^20) (hM : M < 10^20)
    (hc : scan B accept 20 0 1 = true)
    (hgo : ∀ x, accept x = true → ∃ j : ℕ, step^[j] x = M) :
    H1 ∧ H2 := by
  have common {s : ℕ} (hs : s ≤ 9^20) := reach_of_scan accept hB' hc hgo (hs.trans_lt hB)
  obtain ⟨j,hj⟩ := common (s:=1) (by decide)
  have go {s : ℕ} (hs : s ≤ 9^20) : ∃ i j : ℕ, step^[i] s = step^[j] 1 ∧ step^[i] s < 10^20 := by
    obtain ⟨i,hi⟩ := common hs
    exact ⟨i,j,hi.trans hj.symm,hi ▸ hM⟩
  exact ⟨fun _ hs => go (hs.le.trans (by decide)),fun _ _ hs => go hs⟩

/-- Within a decimal suffix cell a whole path can be shared between all
prefixes with the same product. The last step may leave the cell. -/
theorem lift_suffix_path (a h r n : ℕ)
    (stay : ∀ j < n, (fun x => x + prodNonzeroDigits a * prodNonzeroDigits x)^[j] r < 10^h) :
    step^[n] (a*10^h+r) = a*10^h + (fun x => x + prodNonzeroDigits a * prodNonzeroDigits x)^[n] r := by
  let f := fun x => x + prodNonzeroDigits a * prodNonzeroDigits x
  change (∀ j < n, f^[j] r < 10^h) at stay
  change _ = _ + f^[n] r
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun j hj => stay j (by omega))]
    simp [step, f, product_join (stay n (by omega)), Nat.add_assoc]

/-- A compact path certificate may use exact suffix-cell transfers, with
intervening junctions checked by equality. -/
theorem compose_cells {A B C : ℕ}
    (hAB : ∃ i : ℕ, step^[i] A = B) (hBC : ∃ i : ℕ, step^[i] B = C) :
    ∃ i : ℕ, step^[i] A = C := by
  obtain ⟨i,hi⟩ := hAB
  obtain ⟨j,hj⟩ := hBC
  exact ⟨j+i, by rw [Function.iterate_add_apply, hi, hj]⟩

end OMA.DigitBarrier
