import Suffixes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic

namespace OMA.ElevenSuffix

/-- Count ones among the indicated number of least-significant decimal digits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => (if n%10=1 then 1 else 0) + ones w (n/10)

private theorem digit_sum (z : ℕ) :
    (∑ a : Fin 10, z^(if a.val=1 then 1 else 0 : ℕ))=9+z := by
  simp [Fin.sum_univ_succ];omega

theorem free_histogram (d z : ℕ) :
    (∑ w : Fin (10^d), z^(ones d w.val))=(9+z)^d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [pow_succ 10,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    change (∑ i : Fin (10^d), ∑ a : Fin 10,
      z^((if (a.val+10*i.val)%10=1 then 1 else 0)+ones d ((a.val+10*i.val)/10)))=_
    simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0<10)]
    simp only [Nat.mod_eq_of_lt (Fin.isLt _),Nat.div_eq_of_lt (Fin.isLt _),Nat.zero_add,pow_add]
    simp_rw [← Finset.sum_mul,digit_sum]
    rw [←Finset.mul_sum,ih,pow_succ];ring

def ending (i : Fin 50) := 40*(i.val/2)+1+10*(i.val%2)

private theorem ending_histogram (z : ℕ) :
    (∑ i : Fin 50, z^(ones 3 (ending i)))=41*z+9*z^2 := by
  have spec : ∀ i : Fin 50, ones 3 (ending i)=1 ∨ ones 3 (ending i)=2 := by decide +kernel
  have first : (Finset.univ.filter (fun i : Fin 50 => ones 3 (ending i)=1)).card = 41 := by decide +kernel
  have second : (Finset.univ.filter (fun i : Fin 50 => ones 3 (ending i)=2)).card = 9 := by decide +kernel
  calc
    _ = ∑ i : Fin 50, ((if ones 3 (ending i)=1 then z else 0)
        + (if ones 3 (ending i)=2 then z^2 else 0)) := by
      apply Finset.sum_congr rfl; intro i _; rcases spec i with h|h <;> simp [h]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter];simp [first,second]

private theorem split_ones (w k e : ℕ) (he : e<1000) :
    ones (w+3) (1000*k+e)=ones 3 e+ones w k := by
  simp only [ones]
  have h₁ : (1000*k+e)%10=e%10 := by omega
  have h₂ : ((1000*k+e)/10)%10=e/10%10 := by omega
  have h₃ : ((1000*k+e)/10/10)%10=e/10/10%10 := by omega
  have h₄ : ((1000*k+e)/10/10/10)=k := by omega
  rw [h₁,h₂,h₃,h₄];omega

/-- Exact probability-generating polynomial (evaluated at arbitrary natural z)
for the rightmost d+3 digits of 11^k over a complete period. -/
theorem histogram (d z : ℕ) :
    (∑ k : Fin (period d), z^(ones (d+3) (((11:ℤ)^k.val % modulus d).toNat)))=
      (41*z+9*z^2)*(9+z)^d := by
  rw [← (exponent_bijective d).sum_comp]
  simp_rw [exponent_spec]; rw [Fintype.sum_prod_type]
  have he (i : Fin 50) : ending i<1000 := by unfold ending;have := i.isLt;omega
  have en (i : Fin 50) (w : Fin (10^d)) :
      (encode d (i,w)).toNat=1000*w.val+ending i := by simp only [encode,ending];omega
  simp_rw [en,split_ones _ _ _ (he _),pow_add,←Finset.mul_sum,free_histogram,
    ←Finset.sum_mul,ending_histogram]

/-- Splitting off a zero-padded suffix preserves the official decimal digit count. -/
theorem split_digits (w n : ℕ) : ones w n+(Nat.digits 10 (n/10^w)).count 1 =
    (Nat.digits 10 n).count 1 := by
  induction w generalizing n with
  | zero => simp [ones]
  | succ w ih =>
    have h := ih (n/10)
    rw [Nat.div_div_eq_div_mul] at h
    rw [pow_succ',ones]
    cases n with
    | zero => simp_all
    | succ n =>
      rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<n+1),List.count_cons]
      by_cases e : (n+1)%10=1 <;> simp_all
      omega

end OMA.ElevenSuffix
