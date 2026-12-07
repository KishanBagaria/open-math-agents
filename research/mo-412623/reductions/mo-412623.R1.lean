import OMAStatements.S_mo_412623

/-!
# First divisions and successive division values in Recamán's digit-count map

Source: Bernardo Recamán Santos, https://mathoverflow.net/questions/412623
Credit: @KishanBagaria
-/
namespace OMA.R_mo_412623_R1
open OMA.S_mo_412623

private theorem digit_pos {x : ℕ} (hx : 0<x) : 0<(Nat.digits 10 x).length := by
  exact (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).2 (by simpa using (show 1≤x by omega))

private theorem pos_step {x : ℕ} (hx : 0<x) : 0<step x := by
  simp only [step]
  split
  · exact Nat.div_pos (Nat.le_of_dvd hx ‹_›) (digit_pos hx)
  · exact Nat.mul_pos hx (digit_pos hx)

private theorem pos_iter {x : ℕ} (hx : 0<x) (i : ℕ) : 0<step^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply'];exact pos_step ih

private theorem dominated_by_division (h : ∀ x : ℕ, 0<x →
    let m := fun v : ℕ => v*(Nat.digits 10 v).length
    ∃ i : ℕ, (Nat.digits 10 (m^[i] x)).length ∣ m^[i] x) (x : ℕ) (hx : 0<x) :
    ∃ i : ℕ, x≤step^[i] x ∧ (Nat.digits 10 (step^[i] x)).length ∣ step^[i] x := by
  let m := fun v : ℕ => v*(Nat.digits 10 v).length
  obtain ⟨k,w⟩ := h x hx
  change (Nat.digits 10 (m^[k] x)).length ∣ m^[k] x at w
  induction k generalizing x with
  | zero => exact ⟨0,le_rfl,w⟩
  | succ k ih =>
    by_cases div : (Nat.digits 10 x).length∣x
    · exact ⟨0,le_rfl,div⟩
    have st : step x=m x := by simp [step,m,div]
    have incr : x≤m x := Nat.le_mul_of_pos_right _ (digit_pos hx)
    rw [Function.iterate_succ_apply] at w
    obtain ⟨i,hi,good⟩ := ih (m x) (hx.trans_le incr) w
    refine ⟨i+1,?_,?_⟩ <;> rw [Function.iterate_succ_apply,st]
    · exact incr.trans hi
    · exact good

/-- Starting from any positive seed, uninterrupted multiplication by the decimal
digit count eventually reaches a value divisible by its own digit count. -/
def H1 : Prop := ∀ x : ℕ, 0<x →
    let m := fun v : ℕ => v*(Nat.digits 10 v).length
    ∃ i : ℕ, (Nat.digits 10 (m^[i] x)).length ∣ m^[i] x

/-- From each divisible seed, the values seen immediately before division have
a finite ceiling. The ceiling can depend on the seed. -/
def H2 : Prop := ∀ x : ℕ, 0<x → (Nat.digits 10 x).length∣x →
    ∃ B : ℕ, ∀ i : ℕ, (Nat.digits 10 (step^[i] x)).length ∣ step^[i] x → step^[i] x≤B

theorem main : H1 → H2 → type_of% @OMA.S_mo_412623.main := by
  intro h1 h2 x hx
  obtain ⟨a,_,diva⟩ := dominated_by_division h1 x hx
  let y := step^[a] x
  have py : 0<y := pos_iter hx a
  obtain ⟨B,cap⟩ := h2 y py diva
  have bounded (i : ℕ) : step^[i] y ≤ B := by
    obtain ⟨j,le,div⟩ := dominated_by_division h1 (step^[i] y) (pos_iter py i)
    have join := Function.iterate_add_apply step j i y
    rw [←join] at div
    change step^[i] y ≤ step^[j] (step^[i] y) at le
    rw [←join] at le
    exact le.trans (cap (j+i) div)
  let seq : ℕ → Fin (B+1) := fun i => ⟨step^[i] y,Nat.lt_succ_of_le (bounded i)⟩
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  have eqv : step^[i] y=step^[j] y := congrArg Fin.val eq
  have extract (i j : ℕ) (lt : i<j) (hit : step^[i] y=step^[j] y) :
      ∃ start period : ℕ, 0<period ∧ ∀ t≥start, step^[t+period] x=step^[t] x := by
    refine ⟨i+a,j-i,by omega,fun t ht => ?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
    have hleft : t+(j-i)=k+j+a := by omega
    have hright : t=k+i+a := by omega
    rw [hleft,hright,Function.iterate_add_apply step (k+j) a,Function.iterate_add_apply step (k+i) a]
    change step^[k+j] y = step^[k+i] y
    rw [Function.iterate_add_apply,Function.iterate_add_apply,hit]
  rcases lt_or_gt_of_ne ne with l|g
  · exact extract i j l eqv
  · exact extract j i g eqv.symm

end OMA.R_mo_412623_R1
