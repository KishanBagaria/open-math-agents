import Rays
namespace OMA.BinaryRays
open Polynomial

theorem ray_origin (a b i j : ℕ) (ha : 4≤a) (hb : 4≤b)
    (hi : 0<i) (hi' : i≤22) (hj : j≤22)
    (hab : i*a≤j*b+97) (hba : j*b≤i*a+97) :
    ∃ A B n : ℕ, 4≤A ∧ A≤700 ∧ 4≤B ∧ B≤700 ∧ a=A+j*n ∧ b=B+i*n := by
  by_cases cut : j+4≤a ∧ i+4≤b
  · have ea : a=a-j+j := by omega
    have eb : b=b-i+i := by omega
    have h₁ : i*(a-j)+i*j=i*a := by rw [←Nat.mul_add,←ea]
    have h₂ : j*(b-i)+i*j=j*b := by rw [Nat.mul_comm i j,←Nat.mul_add,←eb]
    obtain ⟨A,B,n,hA,uA,hB,uB,wa,wb⟩ := ray_origin (a-j) (b-i) i j
      (by omega) (by omega) hi hi' hj (by omega) (by omega)
    refine ⟨A,B,n+1,hA,uA,hB,uB,?_,?_⟩ <;> simp only [Nat.mul_succ] <;> omega
  · refine ⟨a,b,0,ha,?_,hb,?_,by simp,by simp⟩
    · by_cases h : a<j+4
      · omega
      · have h' : b≤25 := by omega
        have m := Nat.mul_le_mul hj h'
        have u := Nat.le_mul_of_pos_left a hi
        omega
    · by_cases h : b<i+4
      · omega
      · have h' : a≤25 := by omega
        have m := Nat.mul_le_mul hi' h'
        have u := Nat.le_mul_of_pos_left b (show 0<j by omega)
        omega
termination_by a+b
decreasing_by omega

def FiniteOffsets : Prop :=
  ∀ a b c : ℕ, 0<a → a<b → b<c → b≤2200700 → (c+3=a+b ∨ a+b+3=c) →
    ∃ m : ℕ, 0<m ∧ m≤64 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem compress_near (small : FiniteOffsets) (a b c i j : ℕ)
    (ha : 4≤a) (hab : a<b) (hbc : b<c) (off : c+3=a+b ∨ a+b+3=c)
    (hi : i≤22) (hj : j≤22) (nz : i≠0 ∨ j≠0)
    (near₁ : i*a≤j*b+97) (near₂ : j*b≤i*a+97) :
    ∃ m : ℕ, 0<m ∧ m≤64 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  by_cases hsmall : b≤2200700
  · exact small a b c (by omega) hab hbc hsmall off
  have ipos : 0<i := by
    by_contra! q
    have e : i=0 := by omega
    have jpos : 0<j := by omega
    have u := Nat.le_mul_of_pos_left b jpos
    simp only [e,Nat.zero_mul,Nat.zero_add] at near₂
    omega
  obtain ⟨A,B,n,hA,uA,hB,uB,wa,wb⟩ := ray_origin a b i j ha (by omega) ipos hi hj near₁ near₂
  have hn : 100000<n := by
    by_contra! hn
    have h := Nat.mul_le_mul hi hn
    omega
  let a' := A+j*100000
  let b' := B+i*100000
  have order : j≤i := by
    by_contra! h
    have h' := Nat.mul_le_mul_right n (show i+1≤j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega
  have hab' : a'<b' := by
    dsimp [a',b']
    rcases eq_or_lt_of_le order with h|h
    · subst j; omega
    · omega
  let C := if c+3=a+b then A+B-3 else A+B+3
  have hc₀ : C+3=A+B ∨ A+B+3=C := by unfold C; split <;> omega
  have wC : c=C+(i+j)*n := by
    dsimp [C]; rw [Nat.add_mul]; split <;> omega
  let c' := C+(i+j)*100000
  have off' : c'+3=a'+b' ∨ a'+b'+3=c' := by
    simp only [a',b',c',Nat.add_mul]; omega
  obtain ⟨m,hm,um,hwt⟩ := small a' b' c' (by dsimp [a'];omega) hab'
    (by dsimp [a',b',c'] at *;omega) (by dsimp [b'];omega) off'
  refine ⟨m,hm,um,?_⟩
  have hC : C≤1403 := by omega
  have bound : (sheet A B C i j).eval 1 < 2^1500 := by
    simp only [sheet,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    have e₁ := Nat.pow_le_pow_right (n:=2) (by decide) uA
    have e₂ := Nat.pow_le_pow_right (n:=2) (by decide) uB
    have e₃ := Nat.pow_le_pow_right (n:=2) (by decide) hC
    omega
  rw [wa,wb,wC,stable_powers A B C i j n 100000 1500 m bound hm (by omega) (by omega)]
  exact hwt

end OMA.BinaryRays
#print axioms OMA.BinaryRays.compress_near
