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


/-- Primitive remaining multiples of three, after descent through the square nine. -/
def H1 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → ¬9∣n → (n%15=3 ∨ n%15=12) → 6*(a n).toNat^2≤n

/-- The remaining indices congruent to one modulo three have a nonsquare residue modulo five. -/
def H2 : Prop := ∀ n : ℕ, 753 < n → ¬4∣n → (n%15=7 ∨ n%15=13) → 6*(a n).toNat^2≤n

theorem main : H1 → H2 → OMA.R_oeis_a375204_R2.H1 := by
  intro base one n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn h4
    by_cases g : n%3=2 ∨ n%5≠2 ∧ n%5≠3
    · exact congruence_bound n g
    by_cases res : n%15=3 ∨ n%15=12
    · by_cases d : 9∣n
      · obtain ⟨k,rfl⟩ := d
        by_cases hk : 753<k
        · exact nine_propagation _ (ih k (by omega) hk (by omega))
        · exact finite_nine k (by omega) (by omega) (by omega) (by omega)
      · exact base n hn h4 d res
    · exact one n hn h4 (by omega)


end OMA.R_oeis_a375204_R2_H1_R1
