import Count
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.A351876Basin
open OMA.S_oeis_a351876

private def pad {L : ℕ} (n : Fin (10^L)) (i : Fin L) : Fin 10 :=
  let d := Nat.digitsAppend 10 L n
  have hi : i.val<d.length := (Nat.length_digitsAppend (by decide) L n.isLt).symm ▸ i.isLt
  ⟨d[i.val], Nat.lt_of_mem_digitsAppend (by decide) L _ (List.getElem_mem hi)⟩

private theorem pad_list {L : ℕ} (n : Fin (10^L)) :
    List.ofFn (fun i => (pad n i).val) = Nat.digitsAppend 10 L n := by
  apply List.ext_getElem
  · simp [Nat.length_digitsAppend (by decide) _ n.isLt]
  · intro i hi hj
    simp [pad]

private theorem values (l : List ℕ) :
    (l.map (fun d => if d=0 then 1 else d)).prod = (l.filter (·≠0)).prod := by
  induction l with
  | nil => simp
  | cons d ds ih => by_cases h : d=0 <;> simp [h,ih]

private theorem pad_value {L : ℕ} (n : Fin (10^L)) :
    ∏ i, digitValue (pad n i) = ((Nat.digits 10 n.val).filter (·≠0)).prod := by
  rw [←Fin.prod_ofFn]
  have map : List.ofFn (fun i => digitValue (pad n i)) =
      (Nat.digitsAppend 10 L n).map (fun d => if d=0 then 1 else d) := by
    rw [←pad_list n,List.map_ofFn]
    rfl
  rw [map,values]
  simp [Nat.digitsAppend]

theorem two_step_integer_bound (L : ℕ) :
    ((Finset.univ : Finset (Fin (10^L))).filter fun n =>
      iterNonzeroDigitCube n.val 2=1).card * 8^L ≤ 67^L := by
  apply le_trans (Nat.mul_le_mul_right (8^L) _) (two_step_word_bound L)
  apply Finset.card_le_card_of_injOn pad
  · intro n hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [pad_value]
    exact (Finset.mem_filter.mp hn).2
  · intro n _ m _ eq
    have same := congrArg (fun f : Fin L→Fin 10 => List.ofFn fun i => (f i).val) eq
    change List.ofFn (fun i => (pad n i).val) = List.ofFn (fun i => (pad m i).val) at same
    rw [pad_list,pad_list] at same
    apply Fin.ext
    exact (Nat.bijOn_digitsAppend (by decide : 1<10) L).injOn n.isLt m.isLt same

end OMA.A351876Basin
