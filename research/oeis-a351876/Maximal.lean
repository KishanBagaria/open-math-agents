import Basin

namespace OMA.A351876Basin
open OMA.S_oeis_a351876

private theorem step_shift (m k : ℕ) : iterNonzeroDigitCube m (k+1) =
    iterNonzeroDigitCube (nonzeroDigitCube m) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg nonzeroDigitCube ih

private theorem zeros {x : ℕ} (hx : 0<x) (z : ℕ) :
    nonzeroDigitCube (10^z*x)=nonzeroDigitCube x := by
  unfold nonzeroDigitCube
  rw [Nat.digits_base_pow_mul (by decide) hx,List.filter_append]
  simp

/-- Every integer with digit product 25 times a power of ten first hits 1 at step ten. -/
theorem exact_ten_of_product {n z : ℕ}
    (h : ((Nat.digits 10 n).filter (fun d => d≠0)).prod = 25*10^z) :
    iterNonzeroDigitCube n 10 = 1 ∧ ∀ k<10, iterNonzeroDigitCube n k≠1 := by
  have first : nonzeroDigitCube n=10^(z*3)*15625 := by
    unfold nonzeroDigitCube
    rw [h,mul_pow,pow_mul]
    ring
  have second : nonzeroDigitCube (nonzeroDigitCube n)=27000000 := by
    rw [first,zeros (by decide)]
    decide +kernel
  have nine : ∀ i : Fin 8, iterNonzeroDigitCube 27000000 i.val≠1 := by decide +kernel
  have t : iterNonzeroDigitCube 27000000 8=1 := by decide +kernel
  constructor
  · rw [step_shift n 9,step_shift _ 8,second]
    exact t
  · intro k lt
    cases k with
    | zero =>
      change n≠1
      rintro rfl
      have one : ((Nat.digits 10 1).filter (fun d => d≠0)).prod = 1 := by decide +kernel
      rw [one] at h
      have dv : 25∣1 := ⟨_,h⟩
      exact (by decide : ¬25∣1) dv
    | succ k =>
      cases k with
      | zero =>
        change nonzeroDigitCube n≠1
        rw [first]
        have hp : 0<10^(z*3) := by positivity
        omega
      | succ k =>
        rw [step_shift n,step_shift _ k,second]
        exact nine ⟨k,by omega⟩

end OMA.A351876Basin
