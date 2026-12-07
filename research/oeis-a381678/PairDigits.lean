import Carry
import Histogram

namespace OMA.ElevenSuffix.Carry

/-- An unrestricted position is marked true. -/
def accepts : List Bool → Fin 11 → ℕ → Bool
  | [], _, _ => true
  | bit :: rest, s, n =>
      let a : Fin 10 := ⟨n%10,Nat.mod_lt _ (by decide)⟩
      (bit || allowed s a) && accepts rest (next s a) (n/10)

theorem decimal_step (n : ℕ) (s : Fin 11) :
    (11*n+s.val)%10=(n%10+s.val)%10 ∧
    (11*n+s.val)/10=11*(n/10)+(n%10+(n%10+s.val)/10) := by omega

/-- On unrestricted d-digit input, the automaton counts its accepted decimal words exactly. -/
theorem paths_eq_count (bits : List Bool) (s : Fin 11) :
    (∑ w : Fin (10^bits.length), if accepts bits s w.val then 1 else 0)=paths bits s := by
  induction bits generalizing s with
  | nil => simp [accepts,paths]
  | cons bit rest ih =>
    rw [List.length_cons,pow_succ,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
    change (∑ i : Fin (10^rest.length), ∑ a : Fin 10,
      if accepts (bit::rest) s (a.val+10*i.val) then 1 else 0)=_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro a _
    simp only [accepts,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt,
      Nat.add_mul_div_left _ _ (by decide : 0<10),Nat.div_eq_of_lt a.isLt,Nat.zero_add]
    by_cases h : (bit || allowed s a)=true <;> simp [h,ih]

/-- A defect-free block omits digit one both before and after multiplication by eleven. -/
theorem accepts_spec (d : ℕ) (s : Fin 11) (n : ℕ) :
    accepts (List.replicate d false) s n=true ↔
      ones d n=0 ∧ ones d (11*n+s.val)=0 := by
  induction d generalizing s n with
  | zero => simp [accepts,ones]
  | succ d ih =>
    have e := decimal_step n s
    simp only [List.replicate_succ,accepts,Bool.false_or,Bool.and_eq_true,allowed,decide_eq_true_eq,
      ih,ones,Nat.add_eq_zero_iff,e.1,e.2,next]
    by_cases a : n%10=1 <;> by_cases b : (n%10+s.val)%10=1 <;> simp [a,b]
    tauto

end OMA.ElevenSuffix.Carry
