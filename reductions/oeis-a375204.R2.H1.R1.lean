import OMAReductions.R_oeis_a375204_R2

/-! Integer rotations for the least coordinate in a sum of three squares.
Credit: @KishanBagaria. The parent coordinate bound is due to @Air-crypto (reduction R2).
The record-value conjecture is due to Chai Wah Wu (OEIS A375204). -/

namespace OMA.R_oeis_a375204_R2_H1_R1
open OMA.S_oeis_a375204

private theorem reflected {n m i j h : ℤ} (repr : n = i^2+j^2+h^2)
    (mn : 0≤m) (mi : m≤ i) (mj : m≤j) (mh : m≤h)
    (bad : n<6*m^2) (dv : (i+j-h)%3=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  wlog ij : i≤j generalizing i j
  · exact this (by linarith [repr]) mj mi (by simpa [add_comm i j] using dv) (by omega)
  have upper (a b c : ℤ) (ab : m≤a) (bb : m≤b) (cc : m≤c) (e : n=a^2+b^2+c^2) : a<2*m := by
    by_contra! contra
    nlinarith [mul_nonneg (show 0≤a-2*m by omega) (show 0≤a+2*m by omega),
      mul_nonneg (show 0≤b-m by omega) (show 0≤b+m by omega),
      mul_nonneg (show 0≤c-m by omega) (show 0≤c+m by omega)]
  have iu := upper i j h mi mj mh repr
  have ju := upper j i h mj mi mh (by linarith [repr])
  have hu := upper h i j mh mi mj (by linarith [repr])
  let t := (i+j-h)/3
  have he : 3*t=i+j-h := by dsimp [t];omega
  have re : n = (i-2*t)^2+(j-2*t)^2+(-h-2*t)^2 := by
    nlinarith [congrArg (fun v : ℤ => v*t) he]
  have lo := least _ _ _ re
  rw [le_abs] at lo
  rcases lo with pos | neg <;> omega

private theorem signs {i j h : ℤ} (e : (i^2+j^2+h^2)%3=2) :
    (i+j-h)%3=0 ∨ (i+h-j)%3=0 ∨ (j+h-i)%3=0 := by
  have mod3 (x : ℤ) : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rw [Int.add_emod (i^2+j^2) (h^2), Int.add_emod (i^2) (j^2),
    sq i,sq j,sq h,Int.mul_emod i i, Int.mul_emod j j, Int.mul_emod h h] at e
  rcases mod3 i with hi|hi|hi <;> rcases mod3 j with hj|hj|hj <;>
    rcases mod3 h with hh|hh|hh <;> simp [hi,hj,hh] at e <;> omega

theorem small_coordinate (n m a b c : ℤ) (mn : 0≤m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (repr : n=a^2+b^2+c^2) (res : n%3=2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : 6*m^2≤n := by
  by_contra! bad
  rcases signs (repr ▸ res) with h|h|h
  · exact reflected repr mn ma mb mc bad h least
  · exact reflected (by linarith [repr] : n=a^2+c^2+b^2) mn ma mc mb bad h least
  · exact reflected (by linarith [repr] : n=b^2+c^2+a^2) mn mb mc ma bad h least

private theorem rotate_five {n m a b c : ℤ} (mn : 0≤m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (e : n=a^2+b^2+c^2) (bad : n<6*m^2) (hv : (3*a-4*b)%5=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  have upper (u v w : ℤ) (hu : m≤u) (hv : m≤v) (hw : m≤w) (he : n=u^2+v^2+w^2) : u<2*m := by
    by_contra! contra
    nlinarith [mul_nonneg (show 0≤u-2*m by omega) (show 0≤u+2*m by omega),
      mul_nonneg (show 0≤v-m by omega) (show 0≤v+m by omega),
      mul_nonneg (show 0≤w-m by omega) (show 0≤w+m by omega)]
  have au := upper a b c ma mb mc e
  have bu := upper b a c mb ma mc (by linarith only [e])
  let x := (3*a-4*b)/5
  let y := (4*a+3*b)/5
  have hx : 5*x=3*a-4*b := by dsimp [x];omega
  have hy : 5*y=4*a+3*b := by dsimp [y];omega
  have ex := congrArg (fun x : ℤ => x^2) hx
  have ey := congrArg (fun x : ℤ => x^2) hy
  have bound := least x y c (by nlinarith only [e,ex,ey])
  rw [le_abs] at bound
  rcases bound with h|h <;> omega

private theorem residue_five (a b c : ZMod 5)
    (h₂ : a^2+b^2+c^2 ≠ 2) (h₃ : a^2+b^2+c^2 ≠ 3) :
    3*a-4*b=0 ∨ 3*b-4*a=0 ∨ 3*b-4*c=0 ∨ 3*c-4*b=0 ∨ 3*c-4*a=0 ∨ 3*a-4*c=0 := by
  revert h₂ h₃ a b c
  decide

theorem small_coordinate_five (n m a b c : ℤ) (mn : 0≤m) (ma : m≤a) (mb : m≤b) (mc : m≤c)
    (e : n=a^2+b^2+c^2) (h₂ : n%5≠2) (h₃ : n%5≠3)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : 6*m^2≤n := by
  have cast_ne (r : ℤ) (small : 0 ≤ r) (big : r < 5) (ne : n%5≠r) : (n:ZMod 5) ≠ (r:ZMod 5) := by
    intro eq
    have hm := (ZMod.intCast_eq_intCast_iff n r 5).mp eq
    apply ne
    change n%5=r%5 at hm
    exact hm.trans (Int.emod_eq_of_lt small big)
  have e' : (n:ZMod 5)=(a:ZMod 5)^2+(b:ZMod 5)^2+(c:ZMod 5)^2 := by rw [e]; push_cast; rfl
  have h2 : (n:ZMod 5)≠2 := by simpa using cast_ne 2 (by decide) (by decide) h₂
  have h3 : (n:ZMod 5)≠3 := by simpa using cast_ne 3 (by decide) (by decide) h₃
  rw [e'] at h2 h3
  have lift (x y : ℤ) (h : 3*(x:ZMod 5)-4*(y:ZMod 5)=0) : (3*x-4*y)%5=0 := by
    have hh : ((3*x-4*y : ℤ):ZMod 5)=(0:ℤ) := by simpa using h
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hh
  by_contra! bad
  rcases residue_five _ _ _ h2 h3 with t|t|t|t|t|t
  · exact rotate_five mn ma mb mc e bad (lift _ _ t) least
  · exact rotate_five mn mb ma mc (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mb mc ma (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mc mb ma (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn mc ma mb (by linarith only [e]) bad (lift _ _ t) least
  · exact rotate_five mn ma mc mb (by linarith only [e]) bad (lift _ _ t) least

theorem congruence_bound (n : ℕ) (hn : n%3=2 ∨ (n%5≠2 ∧ n%5≠3)) : 6*(a n).toNat^2≤n := by
  classical
  unfold a
  split
  next h =>
    let m := Nat.find h
    obtain ⟨y,z,e⟩ := Nat.find_spec h
    have minimal (v w t : ℤ) (eqn : (n:ℤ)=v^2+w^2+t^2) : (m:ℤ)≤|v| := by
      have ev : (n:ℤ)=(v.natAbs:ℤ)^2+w^2+t^2 := by simpa [Int.natCast_natAbs] using eqn
      have small : m ≤ v.natAbs := Nat.find_min' h ⟨w,t,ev⟩
      simpa [Int.natCast_natAbs] using (show (m:ℤ)≤(v.natAbs:ℤ) by exact_mod_cast small)
    have ey : (m:ℤ)≤|y| := minimal y (Nat.find h : ℤ) z (by linarith only [e])
    have ez : (m:ℤ)≤|z| := minimal z y (Nat.find h : ℤ) (by linarith only [e])
    have ei : (n:ℤ)=(m:ℤ)^2+|y|^2+|z|^2 := by simpa [m] using e
    have bound : 6*(m:ℤ)^2≤(n:ℤ) := by
      rcases hn with three|⟨five,two⟩
      · exact small_coordinate _ _ _ _ _ (by positivity) le_rfl ey ez ei (by exact_mod_cast three) minimal
      · exact small_coordinate_five _ _ _ _ _ (by positivity) le_rfl ey ez ei (by exact_mod_cast five) (by exact_mod_cast two) minimal
    simpa [m] using (show 6*m^2≤n by exact_mod_cast bound)
  next _ => simp

/-- The remaining multiples of three have residue two or three modulo five. -/
def H1 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → (n%15=3 ∨ n%15=12) → 6*(a n).toNat^2≤n

/-- The remaining indices congruent to one modulo three have the same two residues modulo five. -/
def H2 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → (n%15=7 ∨ n%15=13) → 6*(a n).toNat^2≤n

theorem main : H1 → H2 → OMA.R_oeis_a375204_R2.H1 := by
  intro h1 h2 n hn hfour
  by_cases cls : n%3=2 ∨ (n%5≠2 ∧ n%5≠3)
  · exact congruence_bound n cls
  by_cases e : n%15=3 ∨ n%15=12
  · exact h1 n hn hfour e
  · exact h2 n hn hfour (by omega)

end OMA.R_oeis_a375204_R2_H1_R1
