import Barrier

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108

/-- If the product of a fixed suffix supplies a complete power of ten after
multiplication by the fixed coefficient, its digits persist for the entire orbit. -/
theorem frozen_suffix {P q k t : ℕ} (ht : t < 10^k)
    (hm : P*prodNonzeroDigits t = q*10^k) (y n : ℕ) :
    (fun x => x + P*prodNonzeroDigits x)^[n] (y*10^k+t) =
      ((fun x => x+q*prodNonzeroDigits x)^[n] y)*10^k+t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [product_join ht]
    generalize (fun x => x+q*prodNonzeroDigits x)^[n] y = z
    calc
      _ = z*10^k+t + prodNonzeroDigits z*(P*prodNonzeroDigits t) := by ring
      _ = _ := by rw [hm]; ring

/-- In a coefficient-two digit orbit, a terminal five stays fixed and the
remaining decimal word follows the original A063108 step. -/
theorem frozen_five (y n : ℕ) :
    (fun x => x+2*prodNonzeroDigits x)^[n] (y*10+5) = step^[n] y*10+5 := by
  change _ = (fun x => x+prodNonzeroDigits x)^[n] y * 10 + 5
  simpa only [pow_one,one_mul] using
    frozen_suffix (P:=2) (t:=5) (q:=1) (k:=1) (by decide) (by decide) y n

end OMA.DigitBarrier
