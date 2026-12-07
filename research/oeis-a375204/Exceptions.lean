import OMAReductions.R_oeis_a375204_R2_H1_R1

namespace OMA.ThreeSquareExceptions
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



private theorem height_three : h 3=1 := by
  have ex : ∃ x : ℕ, Rep 3 x := ⟨1,1,1,by norm_num⟩
  obtain ⟨rep,least⟩ := h_rep ex
  have cap := least 1 ⟨1,1,by norm_num⟩
  by_contra ne
  have hz : h 3=0 := by omega
  obtain ⟨y,z,e⟩ := rep
  rw [hz] at e
  have no : ∀ y z : ZMod 4, y^2+z^2≠3 := by decide
  apply no y z
  have eq := congrArg (Int.cast (R:=ZMod 4)) e
  simpa using eq.symm

private theorem scaled_three (j : ℕ) : h (3*4^j)=2^j := by
  induction j with
  | zero => simpa using height_three
  | succ j ih =>
    rw [show 3*4^(j+1)=4*(3*4^j) by ring,h_four,ih,pow_succ]
    ring

theorem exact_seven_exceptions (n : ℕ) (res : n%7=3 ∨ n%7=5 ∨ n%7=6) :
    n<6*(a n).toNat^2 ↔ ∃ j : ℕ, n=3*4^j := by
  change n<6*(h n)^2 ↔ _
  constructor
  · intro bad
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases dv : 4∣n
      · obtain ⟨k,rfl⟩ := dv
        have kp : 0<k := by omega
        have kr : k%7=3 ∨ k%7=5 ∨ k%7=6 := by omega
        rw [h_four] at bad
        obtain ⟨j,hj⟩ := ih k (by omega) kr (by nlinarith only [bad])
        exact ⟨j+1,by rw [hj];ring⟩
      · by_cases big : 3<n
        · have b := seven_short n big dv res
          change 6*(h n)^2≤n at b
          omega
        · exact ⟨0,by simp;omega⟩
  · rintro ⟨j,rfl⟩
    rw [scaled_three,←pow_mul,Nat.mul_comm j 2,pow_mul]
    norm_num

#print axioms exact_seven_exceptions
end OMA.ThreeSquareExceptions
