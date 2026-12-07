import OMAReductions.R_oeis_a375204_R2_H1_R1

namespace OMA.ThreeSquareAxisBases
open OMA.S_oeis_a375204 OMA.R_oeis_a375204_R2_H1_R1

-- The dyadic identity and the height of 3·4^j were established by @Air-crypto
-- in the R2 reduction. Its lemmas are private, so replay their argument here.
private def Rep (n x : ℕ) : Prop := ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2

private noncomputable def h (n : ℕ) : ℕ := (a n).toNat

private theorem h_rep {n : ℕ} (ex : ∃ x, Rep n x) :
    Rep n (h n) ∧ ∀ x, Rep n x → h n ≤ x := by
  classical
  have ha : a n = (Nat.find ex : ℕ) := by
    unfold a
    simp [Rep] at ex ⊢
    split <;> rename_i hh
    · rfl
    · exact (hh ex).elim
  simp only [h, ha, Int.toNat_natCast]
  exact ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩

private theorem h_zero {n : ℕ} (no : ¬ ∃ x, Rep n x) : h n = 0 := by
  classical
  have hno : ¬ ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 := no
  simp [h, a, hno]

private theorem even_coords {x y z : ℤ} (hm : (x^2 + y^2 + z^2)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 := by
  have sq (v : ℤ) : v^2 % 4 = v%2 := by
    have h : v%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have h' : 0 ≤ v%4 := Int.emod_nonneg _ (by decide)
    rw [pow_two, Int.mul_emod]
    have e : v%4%2 = v%2 := Int.emod_emod_of_dvd _ (by decide)
    rw [←e]
    interval_cases v%4 <;> decide
  rw [Int.add_emod, Int.add_emod (x^2), sq, sq, sq] at hm
  omega

private theorem rep_four {n x : ℕ} :
    Rep (4*n) x ↔ 2 ∣ x ∧ Rep n (x/2) := by
  constructor
  · rintro ⟨y,z,he⟩
    push_cast at he
    obtain ⟨hx, hy, hz⟩ := even_coords (x := (x:ℤ)) (y := y) (z := z) (by rw [← he]; omega)
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    have h1 : y/2*2 = y := by omega
    have h2 : z/2*2 = z := by omega
    refine ⟨by omega, y/2, z/2, ?_⟩
    rw [←hh, ←h1, ←h2] at he
    nlinarith
  · rintro ⟨hd,y,z,he⟩
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    refine ⟨2*y,2*z,?_⟩
    push_cast
    rw [←hh]
    nlinarith

private theorem h_four (n : ℕ) : h (4*n) = 2*h n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨hr,hl⟩ := h_rep ex
    have lift : Rep (4*n) (2*h n) := rep_four.mpr ⟨by simp, by simpa using hr⟩
    obtain ⟨hr',hl'⟩ := h_rep ⟨_,lift⟩
    obtain ⟨he,hq⟩ := rep_four.mp hr'
    have lo := hl _ hq
    have hi := hl' _ lift
    omega
  · rw [h_zero ex, h_zero (n := 4*n) (by rintro ⟨x,hx⟩; exact ex ⟨_,(rep_four.mp hx).2⟩)]



private theorem exact_height (n k : ℕ) (rep : Rep n k)
    (lo : ∀ x : Fin k, ∀ y z : ZMod 72, (x.val : ZMod 72)^2+y^2+z^2 ≠ n) :
    h n=k := by
  obtain ⟨⟨y,z,e⟩,least⟩ := h_rep ⟨k,rep⟩
  have cap := least k rep
  by_contra ne
  have low : h n<k := by omega
  apply lo ⟨_,low⟩ y z
  have modEq := congrArg (Int.cast (R:=ZMod 72)) e
  simpa using modEq.symm

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem heights : (a 22).toNat=2 ∧ (a 43).toNat=3 :=
  ⟨exact_height 22 2 ⟨3,3,by norm_num⟩ (by decide),
   exact_height 43 3 ⟨3,5,by norm_num⟩ (by decide)⟩

private theorem scaled (n j : ℕ) : h (n*4^j)=h n*2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show n*4^(j+1)=4*(n*4^j) by ring,h_four,ih,pow_succ];ring

theorem dyadic_axes (j : ℕ) : (a (22*4^j)).toNat=2*2^j ∧ (a (43*4^j)).toNat=3*2^j := by
  change h (22*4^j)=_ ∧ h (43*4^j)=_
  rw [scaled,scaled,show h 22=2 from heights.1,show h 43=3 from heights.2]
  exact ⟨rfl,rfl⟩

theorem axes_are_exceptions (j : ℕ) : 22*4^j<6*(a (22*4^j)).toNat^2 ∧
    43*4^j<6*(a (43*4^j)).toNat^2 := by
  obtain ⟨s,t⟩ := dyadic_axes j
  have id : (2^j:ℕ)^2=4^j := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul];rfl
  rw [s,t,mul_pow,mul_pow,id]
  have pos : 0<4^j := by positivity
  omega

#print axioms heights
#print axioms axes_are_exceptions
end OMA.ThreeSquareAxisBases
