import NormalGrowth
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Prod

namespace OMA.SubstringGreedy
open OMA.S_oeis_a357377

private theorem avoidance {B m : ℕ} (hm : m < B) (t : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (B-1)^t ∧ ∀ x < B^t,
      (∀ j < t, x / B^j % B ≠ m) → x ∈ S := by
  induction t with
  | zero =>
    exact ⟨{0}, by simp, fun x hx _ => by simpa using (by simpa using hx : x=0)⟩
  | succ t ih =>
    obtain ⟨S,card,contains⟩ := ih
    let digits := (Finset.range B).erase m
    let next := (S ×ˢ digits).image (fun uv : ℕ×ℕ => uv.2 + B*uv.1)
    refine ⟨next, ?_, ?_⟩
    · have cd : digits.card = B-1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]
      exact Finset.card_image_le.trans (by rw [Finset.card_product, cd, pow_succ]; gcongr)
    · intro x hx avoid
      have tail : x / B ∈ S := contains _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by simpa [pow_succ] using hx)) (fun j hj => by
          rw [Nat.div_div_eq_div_mul]
          simpa [pow_succ'] using avoid (j+1) (by omega))
      have digit : x%B ∈ digits := Finset.mem_erase.mpr
        ⟨by simpa using avoid 0 (by omega), Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      exact Finset.mem_image.mpr ⟨(x/B,x%B), Finset.mem_product.mpr ⟨tail,digit⟩,
        Nat.mod_add_div _ _⟩

/-- Exponential growth beats the linear cost of the digit history. -/
private theorem room {B : ℕ} (hB : 1 < B) (h : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 10*(B-1)^t*(h*t+2) < B^t := by
  let c := B-1
  let s := 20*(h+2)*c^2
  have cp : 0<c := by dsimp [c];omega
  have base : c+1=B := by dsimp [c];omega
  have mid : h*(s+2)+2 ≤ (h+2)*(s+2) := by nlinarith
  have twice : 2*(10*(h*(s+2)+2)*c^2) < (s+2)*(s+1) := calc
    _ ≤ 20*((h+2)*(s+2))*c^2 := by nlinarith [Nat.mul_le_mul_right (20*c^2) mid]
    _ = (s+2)*s := by dsimp [s];ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have small : 10*(h*(s+2)+2)*c^2 < (s+2).choose 2 := by
    rw [Nat.choose_two_right,show s+2-1=s+1 by omega]
    have even := (Nat.even_mul_succ_self (s+1)).two_dvd
    rw [Nat.mul_comm] at even
    have even' : 2 ∣ (s+2)*(s+1) := even
    have exactDiv := Nat.mul_div_cancel' even'
    omega
  have bin : (s+2).choose 2 * c^s ≤ B^(s+2) := by
    rw [←base,add_comm c 1,add_pow]
    have one := Finset.single_le_sum (f:=fun i : ℕ => 1^i*c^(s+2-i)*((s+2).choose i))
      (fun _ _ => Nat.zero_le _) (show 2 ∈ Finset.range (s+2+1) from Finset.mem_range.mpr (by omega))
    simpa [Nat.mul_comm] using one
  refine ⟨s+2, by omega, lt_of_lt_of_le ?_ bin⟩
  calc
    10*(B-1)^(s+2)*(h*(s+2)+2) = (10*(h*(s+2)+2)*c^2)*c^s := by
      change 10*c^(s+2)*(h*(s+2)+2)=_
      rw [pow_add];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right small (pow_pos cp _)

theorem terms_iff (v n : ℕ) : v ∈ terms n ↔ ∃ i ≤ n, a i=v := by
  induction n with
  | zero => simp [terms,a,eq_comm]
  | succ n ih =>
    change v ∈ next (terms n) :: terms n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (eq|⟨i,hi,e⟩)
      · exact ⟨n+1,le_rfl,eq.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|lt
      · exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩

/-- Every prescribed positive word is an aligned base-10^h digit of an attained term. -/
theorem aligned_block {m h : ℕ} (hm : 0<m) (hh : 0<h) (limit : m<10^h) :
    ∃ i j : ℕ, 0<i ∧ (a i)/(10^h)^j % 10^h=m := by
  let B := 10^h
  have hB : 1<B := Nat.one_lt_pow hh.ne' (by decide)
  obtain ⟨t,tp,space⟩ := room hB h
  let N := (B-1)^t
  let k := h*t-1
  have ht : 0<h*t := Nat.mul_pos hh tp
  have one : k+1=h*t := by dsimp [k];omega
  have high : 10^(k+1)=B^t := by rw [one,pow_mul]
  have cap : N*(k+2) < 4*10^k := by
    change 10*N*(h*t+2) < B^t at space
    rw [←high,pow_succ] at space
    have hlin : N*(k+2) ≤ N*(h*t+2) := Nat.mul_le_mul_left _ (by omega)
    nlinarith only [space,hlin]
  obtain ⟨S,card,mem⟩ := avoidance (B:=B) limit t
  by_contra! no
  have sub : (terms N).toFinset ⊆ S := by
    intro v hv
    have vl := List.mem_toFinset.mp hv
    have ub := (prefix_bound k N cap v vl)
    rw [high] at ub
    obtain ⟨i,ile,iv⟩ := (terms_iff v N).mp vl
    apply mem v ub
    intro j _
    rcases Nat.eq_zero_or_pos i with rfl|ip
    · have ve : v=0 := iv.symm
      simp [ve,hm.ne]
    · rw [←iv]
      exact no i j ip
  have imposs := Finset.card_le_card sub
  have dist := List.toFinset_card_of_nodup (prefix_nodup N)
  have len : ∀ n : ℕ, (terms n).length = n+1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [terms,ih]
  rw [dist,len] at imposs
  change S.card ≤ N at card
  omega

end OMA.SubstringGreedy
