import FiniteSharpCover
import OfficialElementary

namespace OMA.ThreeSquareSharp
open OMA.S_oeis_a375204 OMA.StrongCover

private theorem sort_three (a b c : ℤ) :
    ∃ x y z : ℤ, 0≤x ∧ x≤y ∧ y≤z ∧ a^2+b^2+c^2=x^2+y^2+z^2 := by
  have aux (x y z : ℤ) (x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z) :
      ∃ i j k : ℤ, 0 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ x^2+y^2+z^2=i^2+j^2+k^2 := by
    rcases le_total x y with xy|yx
    · rcases le_total y z with yz|zy
      · exact ⟨x,y,z,x0,xy,yz,rfl⟩
      · rcases le_total x z with xz|zx
        · exact ⟨x,z,y,x0,xz,zy,by ring⟩
        · exact ⟨z,x,y,z0,zx,xy,by ring⟩
    · rcases le_total x z with xz|zx
      · exact ⟨y,x,z,y0,yx,xz,by ring⟩
      · rcases le_total y z with yz|zy
        · exact ⟨y,z,x,y0,yz,zx,by ring⟩
        · exact ⟨z,y,x,z0,zy,yx,by ring⟩
  simpa only [sq_abs] using aux |a| |b| |c| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

theorem prime_bound_of_cover (P : ℕ) (hp : 0<P)
    (cover : ∀ (m : ℤ) (X : V), 0 < m →
      (m ≤ X.1 ∧ X.1 ≤ X.2.1 ∧ X.2.1 ≤ X.2.2) → 25*norm2 X < 507*m^2 →
      ∃ A : M, isometry (P:ℤ) A ∧ |dot A.1 X| < (P:ℤ)*m) (d : ℕ) :
    507*(a (P^2*d)).toNat^2 ≤ 25*(P^2*d) := by
  classical
  let N := P^2*d
  by_cases ex : ∃ x : ℕ, ∃ y z : ℤ, (N:ℤ)=(x:ℤ)^2+y^2+z^2
  · let m : ℤ := Nat.find ex
    have m0 : 0≤m := by dsimp [m]; positivity
    have least (x y z : ℤ) (e : (N:ℤ)=x^2+y^2+z^2) : m≤|x| := by
      have h := Nat.find_min' ex (m:=x.natAbs) (by
        exact ⟨y,z,by simpa only [Int.natCast_natAbs,sq_abs] using e⟩)
      simpa only [m,Int.natCast_natAbs] using (show (Nat.find ex:ℤ)≤(x.natAbs:ℤ) by exact_mod_cast h)
    obtain ⟨k,v,w,e⟩ := ex
    obtain ⟨i,j,l,ep⟩ := OMA.ThreeSquareAubry.descend (d:ℤ) P hp k v w (by exact_mod_cast e)
    obtain ⟨x,y,z,x0,xy,yz,es⟩ := sort_three i j l
    have rep := ep.trans es
    have NN : (N:ℤ)=(P:ℤ)^2*(x^2+y^2+z^2) := by dsimp [N];rw [rep]
    have Px0 : 0≤(P:ℤ)*x := mul_nonneg (by positivity) x0
    have minx : m≤(P:ℤ)*x := by
      have h := least ((P:ℤ)*x) (P*y) (P*z) (by rw [NN];ring)
      simpa only [abs_of_nonneg Px0] using h
    let X : V := ((P:ℤ)*x,(P:ℤ)*y,(P:ℤ)*z)
    have ord : m ≤ X.1 ∧ X.1 ≤ X.2.1 ∧ X.2.1 ≤ X.2.2 :=
      ⟨minx,mul_le_mul_of_nonneg_left xy (by positivity),mul_le_mul_of_nonneg_left yz (by positivity)⟩
    have ener : norm2 X = (N:ℤ) := by rw [NN]; dsimp [norm2,dot,X];ring
    change 507*(a N).toNat^2 ≤ 25*N
    rw [a,dif_pos (show ∃ x : ℕ, ∃ y z : ℤ, (N:ℤ)=(x:ℤ)^2+y^2+z^2 from ⟨k,v,w,e⟩),Int.toNat_natCast]
    by_contra! hb
    have bad : 25*norm2 X < 507*m^2 := by rw [ener]; dsimp [m];exact_mod_cast hb
    have hm : 0 < m := by
      by_contra! h
      have zero : m=0 := by omega
      rw [zero,ener] at bad
      have hn : (0:ℤ) ≤ N := by positivity
      nlinarith
    obtain ⟨A,iso,tiny⟩ := cover m X hm ord bad
    let Y := image A (x,y,z)
    have energy := iso (x,y,z)
    change norm2 Y = _ at energy
    have repr : (N:ℤ)=Y.1^2+Y.2.1^2+Y.2.2^2 := by
      rw [NN]; simpa [norm2,dot,pow_two] using energy.symm
    have low := least Y.1 Y.2.1 Y.2.2 repr
    have scale : dot A.1 X = (P:ℤ)*Y.1 := by dsimp [dot,image,X,Y];ring
    rw [scale,abs_mul,abs_of_pos (show (0:ℤ)<P by exact_mod_cast hp)] at tiny
    exact tiny.not_ge (mul_le_mul_of_nonneg_left low (by positivity))
  · change 507*(a N).toNat^2 ≤ 25*N
    rw [a,dif_neg ex]; simp

end OMA.ThreeSquareSharp
