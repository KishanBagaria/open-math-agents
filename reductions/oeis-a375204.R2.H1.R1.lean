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

private theorem seven_mod_eight (n : ℕ) (h : n%8=7) : (a n).toNat=0 := by
  classical
  have no8 : ∀ x y z : ZMod 8, x^2+y^2+z^2≠7 := by decide
  have no : ¬∃ x : ℕ, ∃ y z : ℤ, (n:ℤ)=(x:ℤ)^2+y^2+z^2 := by
    rintro ⟨x,y,z,eq⟩
    have eq' := congrArg (Int.cast (R:=ZMod 8)) eq
    have k : (n:ZMod 8)=7 := by
      have h7 : n≡7 [MOD 8] := h
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h7
    push_cast at eq'
    exact no8 _ _ _ (eq'.symm.trans k)
  rw [a,dif_neg no];rfl

private theorem witnessed (n x y z : ℕ) (s : n=x^2+y^2+z^2) (good : 6*x^2≤n) :
    6*(a n).toNat^2≤n := by
  classical
  have e : (n:ℤ)=(x:ℤ)^2+(y:ℤ)^2+(z:ℤ)^2 := by exact_mod_cast s
  have ex : ∃ x' : ℕ, ∃ v w : ℤ, (n:ℤ)=(x':ℤ)^2+v^2+w^2 := ⟨_,_,_,e⟩
  have b := Nat.find_min' ex (show ∃ v w : ℤ, (n:ℤ)=(x:ℤ)^2+v^2+w^2 from ⟨_,_,e⟩)
  rw [a,dif_pos ex]
  simpa only [Int.toNat_natCast] using (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2)).trans good

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_nine (k : ℕ) (lo : 84≤k) (hi : k≤753) (div4 : ¬4∣k)
    (five : k%5=2 ∨ k%5=3) : 6*(a (9*k)).toNat^2≤9*k := by
  by_cases seven : k%8=7
  · rw [seven_mod_eight _ (by omega)];simp
  let ws : Array (ℕ × ℕ × ℕ) := #[(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,7,28),(0,0,0),(0,0,0),(0,0,0),(0,12,27),(0,21,21),(0,0,0),(0,0,0),(0,0,0),(2,17,25),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,24),(0,0,0),(0,0,0),(0,0,0),(0,18,27),(1,10,31),(0,0,0),(0,0,0),(0,0,0),(0,3,33),(3,3,33),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,13,32),(0,0,0),(0,0,0),(0,0,0),(0,12,33),(1,4,35),(0,0,0),(0,0,0),(0,0,0),(1,11,34),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,36),(0,0,0),(0,0,0),(0,0,0),(0,18,33),(1,14,35),(0,0,0),(0,0,0),(0,0,0),(0,27,27),(1,25,29),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,39),(0,0,0),(0,0,0),(0,0,0),(5,28,28),(0,9,39),(0,0,0),(0,0,0),(0,0,0),(1,26,31),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,36),(0,0,0),(0,0,0),(0,0,0),(0,3,42),(1,10,41),(0,0,0),(0,0,0),(0,0,0),(0,27,33),(3,27,33),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,8,43),(0,0,0),(0,0,0),(0,0,0),(1,4,44),(0,21,39),(0,0,0),(0,0,0),(0,0,0),(1,29,34),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,39),(0,0,0),(0,0,0),(0,0,0),(1,4,46),(1,5,46),(0,0,0),(0,0,0),(0,0,0),(0,33,33),(1,31,35),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,26,40),(0,0,0),(0,0,0),(0,0,0),(0,3,48),(3,3,48),(0,0,0),(0,0,0),(0,0,0),(1,26,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,12,48),(0,0,0),(0,0,0),(0,0,0),(0,27,42),(1,1,50),(0,0,0),(0,0,0),(0,0,0),(3,15,48),(5,11,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,51),(0,0,0),(0,0,0),(0,0,0),(2,13,50),(0,9,51),(0,0,0),(0,0,0),(0,0,0),(5,22,47),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,19,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,39),(0,0,0),(0,0,0),(0,0,0),(0,33,42),(1,19,50),(0,0,0),(0,0,0),(0,0,0),(1,31,44),(1,35,41),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,54),(0,0,0),(0,0,0),(0,0,0),(0,27,48),(0,21,51),(0,0,0),(0,0,0),(0,0,0),(1,26,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,33,45),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,51),(0,0,0),(0,0,0),(0,0,0),(2,20,53),(1,14,55),(0,0,0),(0,0,0),(0,0,0),(0,3,57),(3,3,57),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,21,54),(0,0,0),(0,0,0),(0,0,0),(0,12,57),(3,12,57),(0,0,0),(0,0,0),(0,0,0),(2,25,53),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,1,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,20,56),(0,0,0),(0,0,0),(0,0,0),(0,18,57),(1,10,59),(0,0,0),(0,0,0),(0,0,0),(1,41,44),(1,35,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,40,46),(0,0,0),(0,0,0),(0,0,0),(3,12,60),(1,25,56),(0,0,0),(0,0,0),(0,0,0),(1,41,46),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,11,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,51),(0,0,0),(0,0,0),(0,0,0),(2,35,52),(5,14,61),(0,0,0),(0,0,0),(0,0,0),(0,3,63),(1,31,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,37,52),(0,0,0),(0,0,0),(0,0,0),(0,12,63),(0,39,51),(0,0,0),(0,0,0),(0,0,0),(1,26,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,15,63),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,38,53),(0,0,0),(0,0,0),(0,0,0),(0,18,63),(3,18,63),(0,0,0),(0,0,0),(0,0,0),(0,33,57),(1,11,65),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,9,66),(0,0,0),(0,0,0),(0,0,0),(2,25,62),(1,16,65),(0,0,0),(0,0,0),(0,0,0),(1,46,49),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,29,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,46,50),(0,0,0),(0,0,0),(0,0,0),(2,5,68),(2,13,67),(0,0,0),(0,0,0),(0,0,0),(0,27,63),(1,35,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,69),(0,0,0),(0,0,0),(0,0,0),(4,41,56),(0,9,69),(0,0,0),(0,0,0),(0,0,0),(1,34,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(7,43,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,22,67),(0,0,0),(0,0,0),(0,0,0),(0,42,57),(1,11,70),(0,0,0),(0,0,0),(0,0,0),(0,33,63),(1,5,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,16,70),(0,0,0),(0,0,0),(0,0,0),(0,3,72),(0,21,69),(0,0,0),(0,0,0),(0,0,0),(1,14,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,45,57),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,24,69),(0,0,0),(0,0,0),(0,0,0),(3,42,60),(1,34,65),(0,0,0),(0,0,0),(0,0,0),(1,44,59),(1,49,55),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,51,54),(0,0,0),(0,0,0),(0,0,0),(0,48,57),(3,48,57),(0,0,0),(0,0,0),(0,0,0),(1,11,74),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,3,75),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,40,64),(0,0,0),(0,0,0),(0,0,0),(0,42,63),(1,29,70),(0,0,0),(0,0,0),(0,0,0),(1,1,76),(9,9,75),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,39,66),(0,0,0),(0,0,0),(0,0,0),(0,27,72),(3,27,72),(0,0,0),(0,0,0),(0,0,0),(2,5,77),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,31,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,36,69),(0,0,0),(0,0,0),(0,0,0),(0,3,78),(1,25,74),(0,0,0),(0,0,0),(0,0,0),(1,19,76),(5,49,61),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(3,12,78),(0,0,0),(0,0,0),(0,0,0),(0,33,72),(0,39,69),(0,0,0),(0,0,0),(0,0,0),(1,29,74),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,11,79),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,4,80),(0,0,0),(0,0,0),(0,0,0),(1,26,76),(2,23,77),(0,0,0),(0,0,0),(0,0,0),(0,57,57),(1,55,59),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,6,81),(0,0,0),(0,0,0),(0,0,0),(1,34,74),(0,9,81),(0,0,0),(0,0,0),(0,0,0),(5,53,62),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(1,41,71),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(0,0,0),(2,7,82)]
  have check : ∀ t : Fin 754, 84≤t.val → ¬4∣t.val → (t.val%5=2 ∨ t.val%5=3) → t.val%8≠7 →
      let v := ws[t.val]?.getD (0,0,0)
      9*t.val=v.1^2+v.2.1^2+v.2.2^2 ∧ 6*v.1^2≤9*t.val := by decide
  have h := check ⟨k,by omega⟩ lo div4 five seven
  exact witnessed _ _ _ _ h.1 h.2


set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem residue_seven (a b c : ZMod 7)
    (h : a^2+b^2+c^2=3 ∨ a^2+b^2+c^2=5 ∨ a^2+b^2+c^2=6) :
    (a=b ∧ b=c) ∨
    6*a-3*b-2*c=0 ∨ 6*a-3*c-2*b=0 ∨ 6*b-3*a-2*c=0 ∨
    6*b-3*c-2*a=0 ∨ 6*c-3*a-2*b=0 ∨ 6*c-3*b-2*a=0 := by
  revert h a b c
  decide

theorem window {n m : ℤ} (hm : 0≤m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    {a b c : ℤ} (ha : 0≤a) (e : n=a^2+b^2+c^2) : m≤a ∧ a<2*m := by
  have ma : m≤a := by simpa [abs_of_nonneg ha] using least a b c e
  have mb : m≤|b| := least b a c (by linarith only [e])
  have mc : m≤|c| := least c a b (by linarith only [e])
  refine ⟨ma,?_⟩
  by_contra! hi
  have bb := mul_nonneg (show 0≤|b|-m by omega) (show 0≤|b|+m by omega)
  have cc := mul_nonneg (show 0≤|c|-m by omega) (show 0≤|c|+m by omega)
  have b2 : m^2≤b^2 := by nlinarith only [bb,sq_abs b]
  have c2 : m^2≤c^2 := by nlinarith only [cc,sq_abs c]
  nlinarith only [b2,c2,e,bad,mul_nonneg (show 0≤a-2*m by omega) (show 0≤a+2*m by omega)]

private theorem block {n m a b c : ℤ}
    (ma : m≤a ∧ a<2*m) (mb : m≤b ∧ b<2*m) (mc : m≤c ∧ c<2*m)
    (e : n=a^2+b^2+c^2) (dv : (6*a-3*b-2*c)%7=0)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|) : False := by
  let x := (6*a-3*b-2*c)/7
  let y := (-2*a-6*b+3*c)/7
  let z := (3*a+2*b+6*c)/7
  have hx : 7*x=6*a-3*b-2*c := by dsimp [x];omega
  have hy : 7*y= -2*a-6*b+3*c := by dsimp [y];omega
  have hz : 7*z=3*a+2*b+6*c := by dsimp [z];omega
  have eqn : n=x^2+y^2+z^2 := by
    nlinarith only [e,congrArg (fun k : ℤ => k^2) hx,congrArg (fun k : ℤ => k^2) hy,congrArg (fun k : ℤ => k^2) hz]
  have bound := least x y z eqn
  rw [le_abs] at bound
  rcases bound with pos|neg <;> omega

theorem diagonal_residue {n m : ℤ} (hm : 0≤m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6)
    {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (e : n=a^2+b^2+c^2) : a%7=b%7 ∧ b%7=c%7 := by
  have ma := window hm bad least ha e
  have mb := window hm bad least hb (by linarith only [e] : n=b^2+a^2+c^2)
  have mc := window hm bad least hc (by linarith only [e] : n=c^2+a^2+b^2)
  have red (r : ℤ) (hr : 0≤r) (hu : r<7) (rem : n%7=r) :
      (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=(r:ZMod 7) := by
    have eq : (n:ZMod 7)=(r:ZMod 7) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by change n%7=r%7;rw [rem,Int.emod_eq_of_lt hr hu])
    rw [e] at eq
    simpa using eq
  have local_res : (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=3 ∨
      (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=5 ∨ (a:ZMod 7)^2+(b:ZMod 7)^2+(c:ZMod 7)^2=6 := by
    rcases res with h|h|h
    · exact Or.inl (by simpa using red 3 (by decide) (by decide) h)
    · exact Or.inr (Or.inl (by simpa using red 5 (by decide) (by decide) h))
    · exact Or.inr (Or.inr (by simpa using red 6 (by decide) (by decide) h))
  have lift (v w u : ℤ) (h : 6*(v:ZMod 7)-3*(w:ZMod 7)-2*(u:ZMod 7)=0) :
      (6*v-3*w-2*u)%7=0 := by
    have eq : ((6*v-3*w-2*u:ℤ):ZMod 7)=((0:ℤ):ZMod 7) := by simpa using h
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp eq
  rcases residue_seven _ _ _ local_res with ⟨x,y⟩|t|t|t|t|t|t
  · exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp x,(ZMod.intCast_eq_intCast_iff _ _ _).mp y⟩
  · exact (block ma mb mc e (lift _ _ _ t) least).elim
  · exact (block ma mc mb (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mb ma mc (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mb mc ma (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mc ma mb (by linarith only [e]) (lift _ _ _ t) least).elim
  · exact (block mc mb ma (by linarith only [e]) (lift _ _ _ t) least).elim

private theorem turn_pos {n m a b c : ℤ} (e : n=a^2+b^2+c^2)
    (ma : m≤a ∧ a<2*m) (mb : m≤b ∧ b<2*m) (mc : m≤c ∧ c<2*m)
    (ab : a%7=b%7) (bc : b%7=c%7) :
    ∃ u v w : ℤ, 7*u=6*a+3*b-2*c ∧ 7*v= -2*a+6*b+3*c ∧ 7*w=3*a-2*b+6*c ∧
      0≤u ∧ 0≤v ∧ 0≤w ∧ n=u^2+v^2+w^2 := by
  let u := (6*a+3*b-2*c)/7
  let v := (-2*a+6*b+3*c)/7
  let w := (3*a-2*b+6*c)/7
  have hu : 7*u=6*a+3*b-2*c := by dsimp [u];omega
  have hv : 7*v= -2*a+6*b+3*c := by dsimp [v];omega
  have hw : 7*w=3*a-2*b+6*c := by dsimp [w];omega
  refine ⟨u,v,w,hu,hv,hw,by omega,by omega,by omega,?_⟩
  nlinarith only [e,congrArg (fun k : ℤ => k^2) hu,
    congrArg (fun k : ℤ => k^2) hv,congrArg (fun k : ℤ => k^2) hw]

theorem all_differences {n m : ℤ} (hm : 0≤m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6) (j : ℕ) :
    ∀ a b c : ℤ, 0≤a → 0≤b → 0≤c → n=a^2+b^2+c^2 → (7:ℤ)^j ∣ a-b := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro a b c ha hb hc e
    have ma := window hm bad least ha e
    have mb := window hm bad least hb (by linarith only [e] : n=b^2+a^2+c^2)
    have mc := window hm bad least hc (by linarith only [e] : n=c^2+a^2+b^2)
    obtain ⟨ab,bc⟩ := diagonal_residue hm bad least res ha hb hc e
    obtain ⟨u,v,w,eu,ev,ew,up,vp,wp,en⟩ := turn_pos e ma mb mc ab bc
    obtain ⟨U,V,W,eU,eV,eW,Up,Vp,Wp,eN⟩ :=
      turn_pos (by linarith only [e] : n=a^2+c^2+b^2) ma mc mb (ab.trans bc) bc.symm
    obtain ⟨A,hA⟩ := ih u v w up vp wp en
    obtain ⟨B,hB⟩ := ih U W V Up Wp Vp (by linarith only [eN])
    obtain ⟨C,hC⟩ := ih a b c ha hb hc e
    have eqn : 7*((u-v)+(U-W))=11*(a-b) := by omega
    rw [hA,hB,hC] at eqn
    have mult : (7:ℤ)^j*(7*(A+B)-11*C)=0 := by nlinarith only [eqn]
    have h : 7*(A+B)-11*C=0 := (mul_eq_zero.mp mult).resolve_left (pow_ne_zero _ (by decide))
    refine ⟨C/7,?_⟩
    have d : C=7*(C/7) := by omega
    calc a-b = (7:ℤ)^j*C := hC
         _ = 7^(j+1)*(C/7) := by rw [pow_succ,mul_assoc,←d]

theorem diagonal {n m : ℤ} (hm : 0≤m) (bad : n<6*m^2)
    (least : ∀ x y z : ℤ, n=x^2+y^2+z^2 → m≤|x|)
    (res : n%7=3 ∨ n%7=5 ∨ n%7=6)
    {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (e : n=a^2+b^2+c^2) :
    a=b ∧ b=c := by
  have same (u v w : ℤ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (eqn : n=u^2+v^2+w^2) : u=v := by
    by_contra ne
    let z := (u-v).natAbs
    have div := all_differences hm bad least res z u v w hu hv hw eqn
    have dvd : (7:ℕ)^z ∣ z := by
      simpa [z] using Int.natAbs_dvd_natAbs.mpr div
    have pos : 0<z := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne)
    have cap := Nat.le_of_dvd pos dvd
    exact ((show z<2^z from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤7) z)).not_ge cap
  exact ⟨same a b c ha hb hc e,same b c a hb hc ha (by linarith only [e])⟩

private theorem norm_with_cross (p : ℕ) (hp : p.Prime) :
    ∃ a b c d : ℕ, 0<a ∧ 0<c ∧ a^2+b^2+c^2+d^2=p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have nonsq (n : ℕ) : n^2≠p := by
    intro eq
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨n,by simpa only [pow_two] using eq.symm⟩
  by_cases ab : 0<a ∧ 0<b
  · exact ⟨a,c,b,d,ab.1,ab.2,by omega⟩
  by_cases ac : 0<a ∧ 0<c
  · exact ⟨a,b,c,d,ac.1,ac.2,h⟩
  by_cases ad : 0<a ∧ 0<d
  · exact ⟨a,b,d,c,ad.1,ad.2,by omega⟩
  by_cases bc : 0<b ∧ 0<c
  · exact ⟨b,a,c,d,bc.1,bc.2,by omega⟩
  by_cases bd : 0<b ∧ 0<d
  · exact ⟨b,a,d,c,bd.1,bd.2,by omega⟩
  by_cases cd : 0<c ∧ 0<d
  · exact ⟨c,a,d,b,cd.1,cd.2,by omega⟩
  exfalso
  rcases Nat.eq_zero_or_pos a with ha|ha
  · rcases Nat.eq_zero_or_pos b with hb|hb
    · rcases Nat.eq_zero_or_pos c with hc|hc
      · exact nonsq d (by simpa [ha,hb,hc] using h)
      · have hd : d=0 := by omega
        exact nonsq c (by simpa [ha,hb,hd] using h)
    · have hc : c=0 := by omega
      have hd : d=0 := by omega
      exact nonsq b (by simpa [ha,hc,hd] using h)
  · have hb : b=0 := by omega
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    exact nonsq a (by simpa [hb,hc,hd] using h)

private theorem rotation (a b c d : ℤ) (e : ℤ) (esq : e^2=1) :
    3*(a^2+b^2+c^2+d^2)^2 =
    (a^2+b^2-c^2-d^2+2*(b*c-a*d)+e*(2*(b*d+a*c)))^2+
    (2*(b*c+a*d)+(a^2-b^2+c^2-d^2)+e*(2*(c*d-a*b)))^2+
    (2*(b*d-a*c)+2*(c*d+a*b)+e*(a^2-b^2-c^2+d^2))^2 := by
  have cases : e=1 ∨ e= -1 := by
    have zero : (e-1)*(e+1)=0 := by nlinarith
    rcases mul_eq_zero.mp zero with h|h <;> omega
  rcases cases with rfl|rfl <;> ring

theorem non_diagonal_prime (p : ℕ) (hp : p.Prime) (odd : 2<p) :
    ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs ≠ p := by
  obtain ⟨a,b,c,d,ha,hc,hn⟩ := norm_with_cross p hp
  have nZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast hn
  let v : ℤ := (a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2+2*((b:ℤ)*c-(a:ℤ)*d)
  let w : ℤ := 2*((b:ℤ)*d+(a:ℤ)*c)
  have pos : 0<w := by
    dsimp [w]
    have ap : (0:ℤ)<a := by exact_mod_cast ha
    have cp : (0:ℤ)<c := by exact_mod_cast hc
    nlinarith [Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg d), mul_pos ap cp]
  have le : w≤p := by dsimp [w];nlinarith [sq_nonneg ((a:ℤ)-c), sq_nonneg ((b:ℤ)-d)]
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have ko : (p:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
  have lt : w<p := by dsimp [w] at le ⊢;omega
  have abs_cases (x : ℤ) (e : x.natAbs=p) : x=p ∨ x= -(p:ℤ) :=
    Int.natAbs_eq_natAbs_iff.mp (show x.natAbs=(p:ℤ).natAbs from e)
  have produce (e : ℤ) (esq : e^2=1) (neq : (v+e*w).natAbs≠p) :
      ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs≠p := by
    obtain id := rotation a b c d e esq
    rw [nZ] at id
    exact ⟨v+e*w,_,_,id,neq⟩
  by_cases eq : (v+w).natAbs=p
  · apply produce (-1) (by decide)
    intro bad
    have hp1 := abs_cases _ eq
    have hm1 := abs_cases _ bad
    omega
  · exact produce 1 (by decide) (by simpa using eq)

theorem short_of_prime_rotation
    (prime_rotation : ∀ p : ℕ, p.Prime → 2<p → ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ x.natAbs≠p)
    (n : ℕ) (lo : 3<n) (nod : ¬4∣n) (hr : n%7=3 ∨ n%7=5 ∨ n%7=6) : 6*(a n).toNat^2≤n := by
  classical
  unfold a
  split
  next h =>
    let m := Nat.find h
    change 6*m^2≤n
    obtain ⟨y,z,e⟩ := Nat.find_spec h
    have minimal (v w t : ℤ) (eqn : (n:ℤ)=v^2+w^2+t^2) : (m:ℤ)≤|v| := by
      have ev : (n:ℤ)=(v.natAbs:ℤ)^2+w^2+t^2 := by simpa [Int.natCast_natAbs] using eqn
      have small : m ≤ v.natAbs := Nat.find_min' h ⟨w,t,ev⟩
      simpa [Int.natCast_natAbs] using (show (m:ℤ)≤(v.natAbs:ℤ) by exact_mod_cast small)
    by_contra! neg
    have bad : (n:ℤ)<6*(m:ℤ)^2 := by exact_mod_cast neg
    have res : (n:ℤ)%7=3 ∨ (n:ℤ)%7=5 ∨ (n:ℤ)%7=6 := by exact_mod_cast hr
    have ei : (n:ℤ)=(m:ℤ)^2+|y|^2+|z|^2 := by simpa [m] using e
    obtain ⟨ay,az⟩ := diagonal (by positivity : 0≤(m:ℤ)) bad minimal res (by positivity) (abs_nonneg y) (abs_nonneg z) ei
    rw [←az,←ay] at ei
    have ni : n=3*m^2 := by exact_mod_cast (show (n:ℤ)=3*(m:ℤ)^2 by linarith only [ei])
    have mlo : 1<m := by by_contra! small;interval_cases m <;> simp_all
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    change m=p*k at hk
    have pbig : 2<p := by
      have := hp.two_le
      by_contra! small
      have two : p=2 := by omega
      apply nod
      refine ⟨3*k^2,?_⟩
      rw [ni,hk,two];ring
    have kp : 0<k := by
      by_contra! t
      have kz : k=0 := by omega
      rw [kz,Nat.mul_zero] at hk
      omega
    obtain ⟨u,v,w,eu,une⟩ := prime_rotation p hp pbig
    have eqn : (n:ℤ)=|(k:ℤ)*u|^2+|(k:ℤ)*v|^2+|(k:ℤ)*w|^2 := by
      simp only [sq_abs]
      rw [ni,hk]
      push_cast
      nlinarith only [congrArg (fun s : ℤ => (k:ℤ)^2*s) eu]
    obtain ⟨uv,vw⟩ := diagonal (by positivity : 0≤(m:ℤ)) bad minimal res
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) eqn
    have ki : (0:ℤ)<k := by exact_mod_cast kp
    simp only [abs_mul,abs_of_pos ki] at uv vw
    have uv' : |u|=|v| := mul_left_cancel₀ (ne_of_gt ki) uv
    have vw' : |v|=|w| := mul_left_cancel₀ (ne_of_gt ki) vw
    have eu' : 3*(p:ℤ)^2=|u|^2+|v|^2+|w|^2 := by simpa using eu
    rw [←vw',←uv'] at eu'
    apply une
    have val : (u.natAbs:ℤ)=(p:ℤ) := by
      rw [Int.natCast_natAbs]
      nlinarith only [eu',abs_nonneg u,(show (0:ℤ)<p by exact_mod_cast (by omega : 0<p))]
    exact_mod_cast val
  next _ => simp

theorem seven_short (n : ℕ) (lo : 3<n) (nod : ¬4∣n)
    (hr : n%7=3 ∨ n%7=5 ∨ n%7=6) : 6*(a n).toNat^2≤n :=
  short_of_prime_rotation non_diagonal_prime n lo nod hr

/-- Primitive remaining multiples of three, after descent through the square nine. -/
def H1 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → ¬9∣n → (n%15=3 ∨ n%15=12) → (n%7≠3 ∧ n%7≠5 ∧ n%7≠6) → (∃ b : ℤ, (n:ℤ) ≡ b*b [ZMOD 23]) → 6*(a n).toNat^2≤n

/-- The remaining indices congruent to one modulo three have a nonsquare residue modulo five. -/
def H2 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → (n%15=7 ∨ n%15=13) → (n%7≠3 ∧ n%7≠5 ∧ n%7≠6) → (∃ b : ℤ, (n:ℤ) ≡ b*b [ZMOD 23]) → 6*(a n).toNat^2≤n

/-- Exact exceptions in all eleven nonsquare residue classes modulo 23. -/
def H3 : Prop := ∀ n : ℕ, (∀ b : ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]) →
    (n<6*(a n).toNat^2 ↔ ∃ j : ℕ, n=22*4^j ∨ n=43*4^j)

theorem nonsquare_short (classified : H3) (n : ℕ) (big : 753<n) (h4 : ¬4∣n)
    (non : ∀ b : ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]) : 6*(a n).toNat^2≤n := by
  by_contra! bad
  obtain ⟨j,eq⟩ := (classified n non).mp bad
  cases j with
  | zero => simp at eq; omega
  | succ j =>
    apply h4
    rcases eq with rfl|rfl
    · exact ⟨22*4^j, by ring⟩
    · exact ⟨43*4^j, by ring⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a375204_R2.H1 := by
  intro base one classified n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h4
    by_cases non : ∀ b : ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]
    · exact nonsquare_short classified n hn h4 non
    push Not at non
    by_cases r7 : n%7=3 ∨ n%7=5 ∨ n%7=6
    · exact seven_short n (by omega) h4 r7
    by_cases g : n%3=2 ∨ n%5≠2 ∧ n%5≠3
    · exact congruence_bound n g
    by_cases res : n%15=3 ∨ n%15=12
    · by_cases d : 9∣n
      · obtain ⟨k,rfl⟩ := d
        by_cases hk : 753<k
        · exact nine_propagation _ (ih k (by omega) hk (by omega))
        · exact finite_nine k (by omega) (by omega) (by omega) (by omega)
      · exact base n hn h4 d res (by omega) non
    · exact one n hn h4 (by omega) (by omega) non


end OMA.R_oeis_a375204_R2_H1_R1
