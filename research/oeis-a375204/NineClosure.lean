import OMAReductions.R_oeis_a375204_R2_H1_R1

namespace OMA.ThreeSquareReflect

private theorem square_mod_three (x : ℤ) :
    x^2%3 = if x%3=0 then 0 else 1 := by
  rw [sq,Int.mul_emod]
  have mod3 : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases mod3 with hv|hv|hv <;> simp [hv]

private theorem sign_one (x : ℤ) (hx : x%3≠0) : ∃ a : ℤ, a%3=1 ∧ a^2=x^2 := by
  by_cases h : x%3=1
  · exact ⟨x,h,rfl⟩
  · exact ⟨-x,by omega,by ring⟩

theorem descend_three (n a b c : ℤ) (e : 9*n=a^2+b^2+c^2) :
    ∃ x y z : ℤ, n=x^2+y^2+z^2 := by
  have en : (a^2+b^2+c^2)%3=0 := by rw [←e];omega
  rw [Int.add_emod (a^2+b^2) (c^2),Int.add_emod (a^2) (b^2),
    square_mod_three a,square_mod_three b,square_mod_three c] at en
  have cm : (a%3=0 ∧ b%3=0 ∧ c%3=0) ∨ (a%3≠0 ∧ b%3≠0 ∧ c%3≠0) := by
    split_ifs at en <;> simp_all
  have shrink (u v w : ℤ) (hu : u%3=0) (hv : v%3=0) (hw : w%3=0)
      (eqn : 9*n=u^2+v^2+w^2) : ∃ x y z : ℤ, n=x^2+y^2+z^2 := by
    refine ⟨u/3,v/3,w/3,?_⟩
    have qu : 3*(u/3)=u := by omega
    have qv : 3*(v/3)=v := by omega
    have qw : 3*(w/3)=w := by omega
    nlinarith only [eqn,congrArg (fun k : ℤ => k^2) qu,
      congrArg (fun k : ℤ => k^2) qv,congrArg (fun k : ℤ => k^2) qw]
  rcases cm with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
  · exact shrink a b c ha hb hc e
  obtain ⟨x,hx,ax⟩ := sign_one a ha
  obtain ⟨y,hy,by'⟩ := sign_one b hb
  obtain ⟨z,hz,cz⟩ := sign_one c hc
  rw [←ax,←by',←cz] at e
  let u := x/3; let v := y/3; let w := z/3
  have rx : 3*u+1=x := by dsimp [u];omega
  have ry : 3*v+1=y := by dsimp [v];omega
  have rz : 3*w+1=z := by dsimp [w];omega
  have expand : 9*n=9*(u^2+v^2+w^2)+6*(u+v+w)+3 := by rw [e,←rx,←ry,←rz];ring
  let t := 1+u+v+w
  have divt : t%3=2 := by dsimp [t];omega
  have et : 3*t=x+y+z := by dsimp [t];omega
  refine shrink (x-2*t) (y-2*t) (z-2*t) (by omega) (by omega) (by omega) ?_
  nlinarith only [e,congrArg (fun k : ℤ => k*t) et]

open OMA.S_oeis_a375204 OMA.R_oeis_a375204_R2_H1_R1

theorem nine_coordinate (n : ℕ) : (a (9*n)).toNat ≤ 3*(a n).toNat := by
  classical
  by_cases ex : ∃ x : ℕ, ∃ y z : ℤ, ((9*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2
  · obtain ⟨i,j,k,ijk⟩ := ex
    obtain ⟨x,y,z,xyz⟩ := descend_three n i j k (by exact_mod_cast ijk)
    have repr : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨x.natAbs,y,z,by simpa [Int.natCast_natAbs] using xyz⟩
    have amin : a n= Nat.find repr := by simp only [a,dif_pos repr]
    obtain ⟨v,w,e⟩ := Nat.find_spec repr
    have big : ((9*n:ℕ):ℤ)=((3*Nat.find repr:ℕ):ℤ)^2+(3*v)^2+(3*w)^2 := by
      push_cast
      nlinarith only [e]
    have ex' : ∃ x : ℕ, ∃ y z : ℤ, ((9*n:ℕ):ℤ) = (x:ℤ)^2+y^2+z^2 :=
      ⟨_,_,_,big⟩
    have cap : Nat.find ex' ≤ 3*Nat.find repr := Nat.find_min' ex' ⟨_,_,big⟩
    rw [amin,show a (9*n) = _ from dif_pos ex']
    simpa only [Int.toNat_natCast] using cap
  · rw [a,dif_neg ex];simp

theorem nine_propagation (n : ℕ) (hh : 6*(a n).toNat^2 ≤ n) :
    6*(a (9*n)).toNat^2 ≤ 9*n := by
  have cmp := Nat.pow_le_pow_left (nine_coordinate n) 2
  nlinarith only [cmp,hh]

theorem nine_powers (n j : ℕ) (good : n%3=2 ∨ (n%5≠2 ∧ n%5≠3)) :
    6*(a (9^j*n)).toNat^2 ≤ 9^j*n := by
  induction j with
  | zero => simpa using congruence_bound n good
  | succ j ih =>
    have eqn : 9^(j+1)*n=9*(9^j*n) := by ring
    rw [eqn]
    exact nine_propagation _ ih

#print axioms nine_coordinate
#print axioms nine_propagation
#print axioms nine_powers
end OMA.ThreeSquareReflect
