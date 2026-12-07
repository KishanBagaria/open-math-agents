import OMAReductions.R_oeis_a375204_R2_H1_R1
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic

/-! The modulo-23 classification for A375204, by @KishanBagaria.
The dyadic scaling argument is from @Air-crypto’s parent reduction.
The finite certificate is checked with exact integer arithmetic in Lean. -/

namespace OMA.QuaternionAxes

-- Reuse the four-square reordering argument from the companion PrimeRotation.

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


private theorem rotate (a b c d i j l : ℤ) :
    (a^2+b^2+c^2+d^2)^2*(i^2+j^2+l^2) =
    (i*(a^2+b^2-c^2-d^2)+j*(2*(b*c-a*d))+l*(2*(b*d+a*c)))^2+
    (i*(2*(b*c+a*d))+j*(a^2-b^2+c^2-d^2)+l*(2*(c*d-a*b)))^2+
    (i*(2*(b*d-a*c))+j*(2*(c*d+a*b))+l*(a^2-b^2-c^2+d^2))^2 := by ring

/-- At an odd prime a sum-of-three-squares representation with a unit coordinate
can be witnessed after multiplication by p² with a coordinate still prime to p. -/
theorem primitive_lift (p : ℕ) (hp : p.Prime) (po : 2<p)
    (i j l : ℤ) (unit : ¬(p:ℤ)∣l) :
    ∃ x y z : ℤ, (p:ℤ)^2*(i^2+j^2+l^2)=x^2+y^2+z^2 ∧ ¬(p:ℤ)∣x := by
  obtain ⟨a,b,c,d,ha,hc,hn⟩ := norm_with_cross p hp
  have nZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast hn
  let v : ℤ := i*((a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2)+j*(2*((b:ℤ)*c-(a:ℤ)*d))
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

  have coeff : ¬ (p:ℤ) ∣ w := by
    intro hd
    exact (not_lt_of_ge (Int.le_of_dvd pos hd)) lt
  have two : ¬(p:ℤ)∣2 := by
    intro hd
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    omega
  have hpp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have some : (¬(p:ℤ)∣v+l*w) ∨ (¬(p:ℤ)∣v+(-l)*w) := by
    by_contra! bad
    have dvd := dvd_sub bad.1 bad.2
    have alg : v+l*w-(v+(-l)*w)=2*(l*w) := by ring
    rw [alg] at dvd
    rcases hpp.dvd_or_dvd dvd with t|t
    · exact two t
    · exact (hpp.dvd_or_dvd t).elim unit coeff
  rcases some with h|h
  · obtain eq := rotate a b c d i j l
    rw [nZ] at eq
    exact ⟨_,_,_,eq,h⟩
  · obtain eq := rotate a b c d i j (-l)
    rw [nZ,neg_sq] at eq
    exact ⟨_,_,_,eq,h⟩

theorem axes_disjoint (s t : ℕ) (hs : 0<s) (ht : 0<t) : 22*s^2 ≠ 43*t^2 := by
  intro eq
  have v := congrArg (fun n : ℕ => n.factorization 11) eq
  have v22 : (22:ℕ).factorization 11=1 := by
    rw [show 22=2*11 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(11:ℕ)∣2),
      (show Nat.Prime 11 by decide).factorization,Finsupp.single_eq_same,zero_add]
  have v43 : (43:ℕ).factorization 11=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp only [Nat.factorization_mul (by decide : (22:ℕ)≠0) (pow_ne_zero _ hs.ne'),
    Nat.factorization_mul (by decide : (43:ℕ)≠0) (pow_ne_zero _ ht.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,v22,v43] at v
  omega


theorem scaled_lift (p k : ℕ) (hp : p.Prime) (po : 2<p) (kp : 0<k)
    (i j l : ℤ) (unit : ¬(p:ℤ)∣l) :
    ∃ x y z : ℤ, ((p*k:ℕ):ℤ)^2*(i^2+j^2+l^2)=x^2+y^2+z^2 ∧ ¬((p*k:ℕ):ℤ)∣x := by
  obtain ⟨a,b,c,norm,nd⟩ := primitive_lift p hp po i j l unit
  have kpos : (0:ℤ)<k := by exact_mod_cast kp
  refine ⟨k*a,k*b,k*c,?_,?_⟩
  · push_cast
    linear_combination (k:ℤ)^2*norm
  · rintro ⟨r,hr⟩
    apply nd
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ (ne_of_gt kpos)
    push_cast at hr
    calc (k:ℤ)*a=((p:ℤ)*k)*r := hr
         _ = k*((p:ℤ)*r) := by ring

/-- A representation of either proposed exceptional norm at a scale with an odd
prime factor has another representation with some coordinate not divisible by the scale. -/
theorem outside_axes (m : ℕ) (p : ℕ) (hp : p.Prime) (po : 2<p) (pm : p∣m) (mp : 0<m)
    (d : ℕ) (hd : d=22 ∨ d=43) : ∃ x y z : ℤ, (d:ℤ)*(m:ℤ)^2=x^2+y^2+z^2 ∧ ¬(m:ℤ)∣x := by
  obtain ⟨k,rfl⟩ := pm
  have kp : 0<k := Nat.pos_of_mul_pos_left mp
  have two : ¬ (p:ℤ)∣2 := by intro h;have := Int.le_of_dvd (by decide : (0:ℤ)<2) h;omega
  obtain rfl|rfl := hd
  · obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 3 2 two
    exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩
  · by_cases three : (p:ℤ)∣3
    · have pe : p=3 := by have := Int.le_of_dvd (by decide : (0:ℤ)<3) three;omega
      have five : ¬ (p:ℤ)∣5 := by rw [pe];decide
      obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 3 5 five
      exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩
    · obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 5 3 three
      exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩

end OMA.QuaternionAxes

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

end OMA.ThreeSquareAxisBases

namespace OMA.Axis23
structure V where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq, Repr
theorem V.ext {u v : V} (hx : u.x=v.x) (hy : u.y=v.y) (hz : u.z=v.z) : u=v := by
  cases u;cases v;simp_all
namespace V
def add (u v : V) : V := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def scale (s : ℤ) (u : V) : V := ⟨s*u.x,s*u.y,s*u.z⟩
def dot (u v : V) : ℤ := u.x*v.x+u.y*v.y+u.z*v.z
def norm (u : V) : ℤ := u.dot u
end V
structure M where
  a : V
  b : V
  c : V
deriving DecidableEq, Repr
namespace M
def act (m : M) (u : V) : V := ⟨m.a.dot u,m.b.dot u,m.c.dot u⟩
def tr (m : M) : M := ⟨⟨m.a.x,m.b.x,m.c.x⟩,⟨m.a.y,m.b.y,m.c.y⟩,⟨m.a.z,m.b.z,m.c.z⟩⟩
def orth (m : M) : Bool :=
  let t:=m.tr
  t.a.norm==529 && t.b.norm==529 && t.c.norm==529 && t.a.dot t.b==0 &&
    t.a.dot t.c==0 && t.b.dot t.c==0
end M
structure Axis where
  v : V
  s : V
  rot : M
  trace : ℤ
deriving DecidableEq, Repr

def axes : List Axis := [
  ⟨⟨-2,-3,-3⟩,⟨1,0,-1⟩,⟨⟨-13,18,6⟩,⟨6,-3,22⟩,⟨18,14,-3⟩⟩,-42⟩,
  ⟨⟨-2,-3,3⟩,⟨1,0,1⟩,⟨⟨-13,18,-6⟩,⟨6,-3,-22⟩,⟨-18,-14,-3⟩⟩,-42⟩,
  ⟨⟨-2,3,-3⟩,⟨1,0,-1⟩,⟨⟨-13,-18,6⟩,⟨-6,-3,-22⟩,⟨18,-14,-3⟩⟩,-42⟩,
  ⟨⟨-2,3,3⟩,⟨1,0,1⟩,⟨⟨-13,-18,-6⟩,⟨-6,-3,22⟩,⟨-18,14,-3⟩⟩,-42⟩,
  ⟨⟨2,-3,-3⟩,⟨-1,0,-1⟩,⟨⟨-13,-18,-6⟩,⟨-6,-3,22⟩,⟨-18,14,-3⟩⟩,-42⟩,
  ⟨⟨2,-3,3⟩,⟨-1,0,1⟩,⟨⟨-13,-18,6⟩,⟨-6,-3,-22⟩,⟨18,-14,-3⟩⟩,-42⟩,
  ⟨⟨2,3,-3⟩,⟨-1,0,-1⟩,⟨⟨-13,18,-6⟩,⟨6,-3,-22⟩,⟨-18,-14,-3⟩⟩,-42⟩,
  ⟨⟨2,3,3⟩,⟨-1,0,1⟩,⟨⟨-13,18,6⟩,⟨6,-3,22⟩,⟨18,14,-3⟩⟩,-42⟩,
  ⟨⟨-3,-2,-3⟩,⟨0,1,-1⟩,⟨⟨-3,6,22⟩,⟨18,-13,6⟩,⟨14,18,-3⟩⟩,-42⟩,
  ⟨⟨-3,-2,3⟩,⟨0,1,1⟩,⟨⟨-3,6,-22⟩,⟨18,-13,-6⟩,⟨-14,-18,-3⟩⟩,-42⟩,
  ⟨⟨-3,2,-3⟩,⟨0,-1,-1⟩,⟨⟨-3,-6,22⟩,⟨-18,-13,-6⟩,⟨14,-18,-3⟩⟩,-42⟩,
  ⟨⟨-3,2,3⟩,⟨0,-1,1⟩,⟨⟨-3,-6,-22⟩,⟨-18,-13,6⟩,⟨-14,18,-3⟩⟩,-42⟩,
  ⟨⟨3,-2,-3⟩,⟨0,1,-1⟩,⟨⟨-3,-6,-22⟩,⟨-18,-13,6⟩,⟨-14,18,-3⟩⟩,-42⟩,
  ⟨⟨3,-2,3⟩,⟨0,1,1⟩,⟨⟨-3,-6,22⟩,⟨-18,-13,-6⟩,⟨14,-18,-3⟩⟩,-42⟩,
  ⟨⟨3,2,-3⟩,⟨0,-1,-1⟩,⟨⟨-3,6,-22⟩,⟨18,-13,-6⟩,⟨-14,-18,-3⟩⟩,-42⟩,
  ⟨⟨3,2,3⟩,⟨0,-1,1⟩,⟨⟨-3,6,22⟩,⟨18,-13,6⟩,⟨14,18,-3⟩⟩,-42⟩,
  ⟨⟨-3,-3,-2⟩,⟨0,-1,1⟩,⟨⟨-3,22,6⟩,⟨14,-3,18⟩,⟨18,6,-13⟩⟩,-42⟩,
  ⟨⟨-3,-3,2⟩,⟨0,-1,-1⟩,⟨⟨-3,22,-6⟩,⟨14,-3,-18⟩,⟨-18,-6,-13⟩⟩,-42⟩,
  ⟨⟨-3,3,-2⟩,⟨0,1,1⟩,⟨⟨-3,-22,6⟩,⟨-14,-3,-18⟩,⟨18,-6,-13⟩⟩,-42⟩,
  ⟨⟨-3,3,2⟩,⟨0,1,-1⟩,⟨⟨-3,-22,-6⟩,⟨-14,-3,18⟩,⟨-18,6,-13⟩⟩,-42⟩,
  ⟨⟨3,-3,-2⟩,⟨0,-1,1⟩,⟨⟨-3,-22,-6⟩,⟨-14,-3,18⟩,⟨-18,6,-13⟩⟩,-42⟩,
  ⟨⟨3,-3,2⟩,⟨0,-1,-1⟩,⟨⟨-3,-22,6⟩,⟨-14,-3,-18⟩,⟨18,-6,-13⟩⟩,-42⟩,
  ⟨⟨3,3,-2⟩,⟨0,1,1⟩,⟨⟨-3,22,-6⟩,⟨14,-3,-18⟩,⟨-18,-6,-13⟩⟩,-42⟩,
  ⟨⟨3,3,2⟩,⟨0,1,-1⟩,⟨⟨-3,22,6⟩,⟨14,-3,18⟩,⟨18,6,-13⟩⟩,-42⟩,
  ⟨⟨-3,-3,-5⟩,⟨0,-2,1⟩,⟨⟨6,22,-3⟩,⟨-13,6,18⟩,⟨18,-3,14⟩⟩,3⟩,
  ⟨⟨-3,-3,5⟩,⟨0,-2,-1⟩,⟨⟨6,22,3⟩,⟨-13,6,-18⟩,⟨-18,3,14⟩⟩,3⟩,
  ⟨⟨-3,3,-5⟩,⟨0,2,1⟩,⟨⟨6,-22,-3⟩,⟨13,6,-18⟩,⟨18,3,14⟩⟩,3⟩,
  ⟨⟨-3,3,5⟩,⟨0,2,-1⟩,⟨⟨6,-22,3⟩,⟨13,6,18⟩,⟨-18,-3,14⟩⟩,3⟩,
  ⟨⟨3,-3,-5⟩,⟨0,-2,1⟩,⟨⟨6,-22,3⟩,⟨13,6,18⟩,⟨-18,-3,14⟩⟩,3⟩,
  ⟨⟨3,-3,5⟩,⟨0,-2,-1⟩,⟨⟨6,-22,-3⟩,⟨13,6,-18⟩,⟨18,3,14⟩⟩,3⟩,
  ⟨⟨3,3,-5⟩,⟨0,2,1⟩,⟨⟨6,22,3⟩,⟨-13,6,-18⟩,⟨-18,3,14⟩⟩,3⟩,
  ⟨⟨3,3,5⟩,⟨0,2,-1⟩,⟨⟨6,22,-3⟩,⟨-13,6,18⟩,⟨18,-3,14⟩⟩,3⟩,
  ⟨⟨-3,-5,-3⟩,⟨0,1,-2⟩,⟨⟨6,-3,22⟩,⟨18,14,-3⟩,⟨-13,18,6⟩⟩,3⟩,
  ⟨⟨-3,-5,3⟩,⟨0,1,2⟩,⟨⟨6,-3,-22⟩,⟨18,14,3⟩,⟨13,-18,6⟩⟩,3⟩,
  ⟨⟨-3,5,-3⟩,⟨0,-1,-2⟩,⟨⟨6,3,22⟩,⟨-18,14,3⟩,⟨-13,-18,6⟩⟩,3⟩,
  ⟨⟨-3,5,3⟩,⟨0,-1,2⟩,⟨⟨6,3,-22⟩,⟨-18,14,-3⟩,⟨13,18,6⟩⟩,3⟩,
  ⟨⟨3,-5,-3⟩,⟨0,1,-2⟩,⟨⟨6,3,-22⟩,⟨-18,14,-3⟩,⟨13,18,6⟩⟩,3⟩,
  ⟨⟨3,-5,3⟩,⟨0,1,2⟩,⟨⟨6,3,22⟩,⟨-18,14,3⟩,⟨-13,-18,6⟩⟩,3⟩,
  ⟨⟨3,5,-3⟩,⟨0,-1,-2⟩,⟨⟨6,-3,-22⟩,⟨18,14,3⟩,⟨13,-18,6⟩⟩,3⟩,
  ⟨⟨3,5,3⟩,⟨0,-1,2⟩,⟨⟨6,-3,22⟩,⟨18,14,-3⟩,⟨-13,18,6⟩⟩,3⟩,
  ⟨⟨-5,-3,-3⟩,⟨1,0,-2⟩,⟨⟨14,18,-3⟩,⟨-3,6,22⟩,⟨18,-13,6⟩⟩,3⟩,
  ⟨⟨-5,-3,3⟩,⟨1,0,2⟩,⟨⟨14,18,3⟩,⟨-3,6,-22⟩,⟨-18,13,6⟩⟩,3⟩,
  ⟨⟨-5,3,-3⟩,⟨1,0,-2⟩,⟨⟨14,-18,-3⟩,⟨3,6,-22⟩,⟨18,13,6⟩⟩,3⟩,
  ⟨⟨-5,3,3⟩,⟨1,0,2⟩,⟨⟨14,-18,3⟩,⟨3,6,22⟩,⟨-18,-13,6⟩⟩,3⟩,
  ⟨⟨5,-3,-3⟩,⟨-1,0,-2⟩,⟨⟨14,-18,3⟩,⟨3,6,22⟩,⟨-18,-13,6⟩⟩,3⟩,
  ⟨⟨5,-3,3⟩,⟨-1,0,2⟩,⟨⟨14,-18,-3⟩,⟨3,6,-22⟩,⟨18,13,6⟩⟩,3⟩,
  ⟨⟨5,3,-3⟩,⟨-1,0,-2⟩,⟨⟨14,18,3⟩,⟨-3,6,-22⟩,⟨-18,13,6⟩⟩,3⟩,
  ⟨⟨5,3,3⟩,⟨-1,0,2⟩,⟨⟨14,18,-3⟩,⟨-3,6,22⟩,⟨18,-13,6⟩⟩,3⟩]

-- The residual rows encode x - (s·x)v, with s·v = 1.
def residual (A : Axis) : M :=
  ⟨⟨1-A.v.x*A.s.x,-A.v.x*A.s.y,-A.v.x*A.s.z⟩,
   ⟨-A.v.y*A.s.x,1-A.v.y*A.s.y,-A.v.y*A.s.z⟩,
   ⟨-A.v.z*A.s.x,-A.v.z*A.s.y,1-A.v.z*A.s.z⟩⟩

def goodRow (A : Axis) (u : V) : Bool :=
  (A.rot.act u).add (A.rot.tr.act u) == u.scale A.trace

def Line (v x : V) : Prop :=
  ∃ k : ℤ, IsUnit (k : ZMod 529) ∧ ∃ b : V, x = (v.scale k).add (b.scale 529)

def Geometry (n : ℤ) : Prop := ∀ x : V, x.norm = n → ∃ A ∈ axes, Line A.v x

private theorem data (A : Axis) (h : A ∈ axes) :
    A.rot.orth = true ∧ A.rot.tr.orth = true ∧
    A.rot.act A.v = A.v.scale 23 ∧ A.rot.tr.act A.v = A.v.scale 23 ∧
    (A.trace = -42 ∨ A.trace = 3) ∧ goodRow A (residual A).a = true ∧
    goodRow A (residual A).b = true ∧ goodRow A (residual A).c = true ∧
    (A.v.norm=22 ∨ A.v.norm=43) := by
  have f : axes.all (fun A => A.rot.orth && A.rot.tr.orth &&
    (A.rot.act A.v == A.v.scale 23) && (A.rot.tr.act A.v == A.v.scale 23) &&
    ((A.trace == -42) || (A.trace == 3)) && goodRow A (residual A).a &&
    goodRow A (residual A).b && goodRow A (residual A).c &&
    ((A.v.norm==22) || (A.v.norm==43))) = true := by decide
  simpa [and_assoc] using List.all_eq_true.mp f A h

private theorem gram_table (A B : Axis) (ha : A∈axes) (hb : B∈axes)
    (z : ((A.v.dot B.v)^2 - A.v.norm*B.v.norm)%529=0) :
    B.v=A.v ∨ B.v=A.v.scale (-1) := by
  have f : axes.all (fun A => axes.all (fun B =>
    (((A.v.dot B.v)^2-A.v.norm*B.v.norm)%529 != 0) ||
    ((B.v==A.v) || (B.v==A.v.scale (-1))))) = true := by decide
  have r := List.all_eq_true.mp (List.all_eq_true.mp f A ha) B hb
  simpa [z] using r

private theorem norm_act (m : M) (h : m.orth=true) (x : V) :
    (m.act x).norm=529*x.norm := by
  simp only [M.orth,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩
  unfold M.act V.norm V.dot at *
  dsimp [M.tr] at *
  linear_combination x.x^2*h1+x.y^2*h2+x.z^2*h3+2*x.x*x.y*h4+2*x.x*x.z*h5+2*x.y*x.z*h6

private theorem dot_act (u : V) (m : M) (x : V) : u.dot (m.act x)=(m.tr.act u).dot x := by
  dsimp [V.dot,M.tr,M.act];ring

private theorem dot_add (u v w : V) : (u.add v).dot w=u.dot w+v.dot w := by
  dsimp [V.dot,V.add];ring

private theorem dot_smul (s : ℤ) (u w : V) : (u.scale s).dot w=s*u.dot w := by
  dsimp [V.dot,V.scale];ring

private theorem norm_smul (s : ℤ) (u : V) : (u.scale s).norm=s^2*u.norm := by
  dsimp [V.dot,V.scale,V.norm];ring

private theorem act_add (m : M) (u v : V) : m.act (u.add v)=(m.act u).add (m.act v) := by
  apply V.ext <;> dsimp [V.add,M.act,V.dot] <;> ring

private theorem act_smul (m : M) (s : ℤ) (u : V) : m.act (u.scale s)=(m.act u).scale s := by
  apply V.ext <;> dsimp [V.scale,M.act,V.dot] <;> ring

private theorem turn (v : V) (m : M) (mv : m.act v=v.scale 23) (x : V) (hx : Line v x) :
    ∃ y : V, m.act x=y.scale 23 := by
  obtain ⟨k,_,b,rfl⟩ := hx
  refine ⟨(v.scale k).add ((m.act b).scale 23),?_⟩
  rw [act_add,act_smul,act_smul,mv]
  apply V.ext <;> dsimp [V.scale,V.add] <;> ring

private theorem cast_dot (v b w : V) (k : ℤ) :
    ((((v.scale k).add (b.scale 529)).dot w : ℤ) : ZMod 529)=(k:ZMod 529)*(v.dot w:ℤ) := by
  rw [dot_add,dot_smul,dot_smul]
  push_cast
  simp only [show (529 : ZMod 529)=0 by decide,zero_mul,add_zero]
private theorem cast_norm (v b : V) (k : ℤ) :
    ((((v.scale k).add (b.scale 529)).norm : ℤ) : ZMod 529)=(k:ZMod 529)^2*(v.norm:ℤ) := by
  dsimp [V.norm,V.dot,V.scale,V.add]
  push_cast
  simp only [show (529 : ZMod 529)=0 by decide,zero_mul,add_zero]
  ring

private theorem keep_line (A B : Axis) (ha : A∈axes) (hb : B∈axes) (x y : V)
    (hx : Line A.v x) (hy : Line B.v y)
    (norm : x.norm=y.norm) (dot : x.dot A.v=y.dot A.v) :
    Line A.v y := by
  obtain ⟨k,_,b,rfl⟩ := hx
  obtain ⟨l,unit,d,rfl⟩ := hy
  have hd := congrArg (Int.cast (R:=ZMod 529)) dot
  have hn := congrArg (Int.cast (R:=ZMod 529)) norm
  rw [cast_dot,cast_dot] at hd
  rw [cast_norm,cast_norm] at hn
  have symm : B.v.dot A.v=A.v.dot B.v := by dsimp [V.dot];ring
  rw [symm] at hd
  change (k:ZMod 529)*(A.v.norm:ℤ) = _ at hd
  have zero : (l:ZMod 529)^2*((A.v.dot B.v : ℤ)^2-(A.v.norm:ℤ)*(B.v.norm:ℤ)) = 0 := by
    calc
      _ = ((l:ZMod 529)*(A.v.dot B.v:ℤ))^2-(A.v.norm:ℤ)*((l:ZMod 529)^2*(B.v.norm:ℤ)) := by ring
      _ = _ := by rw [←hd,←hn];ring
  have hcast : (((A.v.dot B.v)^2-A.v.norm*B.v.norm:ℤ):ZMod 529)=0 := by
    apply (unit.pow 2).mul_right_injective
    push_cast
    simpa using zero
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  rcases gram_table A B ha hb (Int.emod_eq_zero_of_dvd div) with same|neg
  · exact ⟨l,unit,d,by rw [same]⟩
  · refine ⟨-l,by simpa using unit.neg,d,?_⟩
    rw [neg]
    apply V.ext <;> dsimp [V.add,V.scale] <;> ring

private theorem turn_pair {n : ℤ} (g : Geometry n) (A : Axis) (ha : A∈axes)
    (x : V) (hn : x.norm=n) (hx : Line A.v x) :
    ∃ y z : V, A.rot.act x=y.scale 23 ∧ A.rot.tr.act x=z.scale 23 ∧
      y.norm=n ∧ z.norm=n ∧ Line A.v y ∧ Line A.v z := by
  obtain ⟨o,ot,e,et,_⟩ := data A ha
  obtain ⟨y,yh⟩ := turn _ _ e _ hx
  obtain ⟨z,zh⟩ := turn _ _ et _ hx
  have yn := norm_act _ o x
  have zn := norm_act _ ot x
  rw [yh,norm_smul,hn] at yn
  rw [zh,norm_smul,hn] at zn
  have ey : y.norm=n := by omega
  have ez : z.norm=n := by omega
  obtain ⟨B,hB,By⟩ := g y ey
  obtain ⟨C,hC,Cz⟩ := g z ez
  have Y := dot_act A.v A.rot x
  have Z := dot_act A.v A.rot.tr x
  rw [yh,et,dot_smul] at Y
  rw [zh,show A.rot.tr.tr=A.rot by rfl,e,dot_smul] at Z
  have dd (q : V) : A.v.dot (q.scale 23)=23*q.dot A.v := by dsimp [V.dot,V.scale];ring
  have dx : A.v.dot x=x.dot A.v := by dsimp [V.dot];ring
  rw [dd,dx] at Y Z
  exact ⟨y,z,yh,zh,ey,ez,keep_line A B ha hB x y hx By (hn.trans ey.symm) (by omega),
      keep_line A C ha hC x z hx Cz (hn.trans ez.symm) (by omega)⟩

private theorem row_div {n : ℤ} (g : Geometry n) (A : Axis) (ha : A∈axes)
    (u : V) (hu : goodRow A u=true) (j : ℕ) :
    ∀ x : V, x.norm=n → Line A.v x → (23:ℤ)^j ∣ u.dot x := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro x hxn hx
    obtain ⟨y,z,ey,ez,ny,nz,hy,hz⟩ := turn_pair g A ha x hxn hx
    have trace := (data A ha).2.2.2.2.1
    have row : (A.rot.act u).add (A.rot.tr.act u)=u.scale A.trace := by simpa [goodRow] using hu
    have ds (q : V) : u.dot (q.scale 23)=23*u.dot q := by dsimp [V.dot,V.scale];ring
    have eqn : 23*(u.dot y+u.dot z)=A.trace*u.dot x := by
      calc
        _ = u.dot (A.rot.tr.act x)+u.dot (A.rot.act x) := by rw [ey,ez,ds,ds];ring
        _ = ((A.rot.act u).add (A.rot.tr.act u)).dot x := by rw [dot_add,dot_act,dot_act];rfl
        _ = _ := by rw [row,dot_smul]
    obtain ⟨a,ah⟩ := ih y ny hy
    obtain ⟨b,bh⟩ := ih z nz hz
    obtain ⟨c,ch⟩ := ih x hxn hx
    rw [ah,bh,ch] at eqn
    have mult : (23:ℤ)^j*(23*(a+b)-A.trace*c)=0 := by linear_combination eqn
    have rr := (mul_eq_zero.mp mult).resolve_left (pow_ne_zero _ (by decide))
    have step : c=23*(c/23) := by rcases trace with hh|hh <;> rw [hh] at rr <;> omega
    exact ⟨c/23,by rw [ch,pow_succ,mul_assoc,←step]⟩

private theorem row_zero {n : ℤ} (g : Geometry n) (A : Axis) (ha : A∈axes)
    (u : V) (hu : goodRow A u=true) (x : V) (hn : x.norm=n) (hx : Line A.v x) :
    u.dot x=0 := by
  by_contra ne
  let k := (u.dot x).natAbs
  have dvd : (23:ℕ)^k∣k := by simpa [k] using Int.natAbs_dvd_natAbs.mpr (row_div g A ha u hu k x hn hx)
  have cap := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dvd
  exact ((show k<2^k from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2≤23) k)).not_ge cap

/-- Starting with any integral representation on one of the two modular axis types,
the rigidity step forces it onto the same signed axis over the integers. -/
theorem rigid {n : ℤ} (g : Geometry n) (A : Axis) (ha : A∈axes)
    (x : V) (hn : x.norm=n) (hx : Line A.v x) : x = A.v.scale (A.s.dot x) := by
  obtain ⟨_,_,_,_,_,ra,rb,rc,_⟩ := data A ha
  have h1 := row_zero g A ha _ ra x hn hx
  have h2 := row_zero g A ha _ rb x hn hx
  have h3 := row_zero g A ha _ rc x hn hx
  dsimp [residual,V.dot] at h1 h2 h3
  apply V.ext <;> dsimp [V.scale,V.dot] <;> linarith only [h1,h2,h3]

theorem axial {n : ℤ} (g : Geometry n) (x : V) (hn : x.norm=n) :
    ∃ t : ℕ, (n=22*(t:ℤ)^2 ∨ n=43*(t:ℤ)^2) ∧ (t:ℤ)∣x.x := by
  obtain ⟨A,ha,hx⟩ := g x hn
  have hr := rigid g A ha x hn hx
  let s := A.s.dot x
  have ns : n=s^2*A.v.norm := by rw [←hn];exact (congrArg V.norm hr).trans (norm_smul _ _)
  have ht : (s.natAbs:ℤ)^2=s^2 := by rw [Int.natCast_natAbs,sq_abs]
  refine ⟨s.natAbs,?_,?_⟩
  · obtain r|r := (data A ha).2.2.2.2.2.2.2.2
    · left;rw [ht];rw [r] at ns;linarith only [ns]
    · right;rw [ht];rw [r] at ns;linarith only [ns]
  · have eq := congrArg V.x hr
    change x.x=s*A.v.x at eq
    rw [eq,Int.natCast_natAbs]
    by_cases hs : 0≤s
    · rw [abs_of_nonneg hs];exact dvd_mul_right _ _
    · rw [abs_of_neg (by omega : s<0),neg_dvd];exact dvd_mul_right _ _
end OMA.Axis23

namespace OMA.Axis23

def OrderedGeometry (n : ℕ) : Prop := ∀ x y z : ℕ, x≤y → y≤z → x^2+y^2+z^2=n →
  ∃ u : Fin 529, u.val%23≠0 ∧
  ((x%529,y%529,z%529)=((2*u.val)%529,(3*u.val)%529,(3*u.val)%529) ∨
   (x%529,y%529,z%529)=((3*u.val)%529,(3*u.val)%529,(5*u.val)%529))

private def On (x : V) : Prop := ∃ A∈axes, Line A.v x
private inductive Move | ab | bc | negA | negB | negC
private def move (i : Move) (v : V) : V := match i with
  | .ab => ⟨v.y,v.x,v.z⟩
  | .bc => ⟨v.x,v.z,v.y⟩
  | .negA => ⟨-v.x,v.y,v.z⟩
  | .negB => ⟨v.x,-v.y,v.z⟩
  | .negC => ⟨v.x,v.y,-v.z⟩

private theorem move_on (i : Move) {x : V} (hx : On x) : On (move i x) := by
  have tbl : axes.all (fun A => axes.any (fun B => B.v==move i A.v))=true := by cases i <;> decide
  obtain ⟨A,hA,k,unit,b,rfl⟩ := hx
  obtain ⟨B,hB,eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp tbl A hA)
  refine ⟨B,hB,k,unit,move i b,?_⟩
  rw [beq_iff_eq.mp eq]
  cases i <;> apply V.ext <;> dsimp [V.scale,V.add,move] <;> ring

private theorem ordered_on {n x y z : ℕ} (g : OrderedGeometry n) (xy : x≤y) (yz : y≤z)
    (e : x^2+y^2+z^2=n) : On ⟨x,y,z⟩ := by
  obtain ⟨u,hp,rs⟩ := g x y z xy yz e
  have unit : IsUnit ((u.val:ℤ):ZMod 529) := by
    push_cast
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=23) (d:=2) (by decide) (by decide)).mpr
    exact fun h => hp (Nat.mod_eq_zero_of_dvd h)
  have source (d e f : ℕ) (ha : axes.any (fun A => A.v==⟨d,e,f⟩)=true)
      (rs : (x%529,y%529,z%529)=((d*u.val)%529,(e*u.val)%529,(f*u.val)%529)) :
      On ⟨x,y,z⟩ := by
    obtain ⟨A,hA,eq⟩ := List.any_eq_true.mp ha
    have val := beq_iff_eq.mp eq
    simp only [Prod.mk.injEq] at rs
    have div (a b : ℕ) (h : a%529=(b*u.val)%529) :
        (a:ℤ)=(u.val:ℤ)*b+529*((a-(u.val:ℤ)*b)/529) := by
      have hh : (a:ℤ)%529=((b:ℤ)*u.val)%529 := by exact_mod_cast h
      rw [mul_comm (b:ℤ)] at hh
      omega
    refine ⟨A,hA,u.val,unit,⟨(x-(u.val:ℤ)*d)/529,(y-(u.val:ℤ)*e)/529,(z-(u.val:ℤ)*f)/529⟩,?_⟩
    rw [val]
    apply V.ext
    · exact div x d rs.1
    · exact div y e rs.2.1
    · exact div z f rs.2.2
  rcases rs with rs|rs
  · exact source 2 3 3 (by decide) rs
  · exact source 3 3 5 (by decide) rs

private theorem unsorted_on {n x y z : ℕ} (g : OrderedGeometry n)
    (e : x^2+y^2+z^2=n) : On ⟨x,y,z⟩ := by
  by_cases xy : x≤y
  · by_cases yz : y≤z
    · exact ordered_on g xy yz e
    · by_cases xz : x≤z
      · exact move_on .bc (ordered_on g xz (by omega : z≤y) (by omega))
      · exact move_on .bc (move_on .ab (ordered_on g (by omega : z≤x) xy (by omega)))
  · by_cases xz : x≤z
    · exact move_on .ab (ordered_on g (by omega : y≤x) xz (by omega))
    · by_cases yz : y≤z
      · exact move_on .ab (move_on .bc (ordered_on g yz (by omega : z≤x) (by omega)))
      · exact move_on .ab (move_on .bc (move_on .ab (ordered_on g (by omega : z≤y) (by omega : y≤x) (by omega))))

/-- The global congruence premise follows from the two ordered, unsigned projective axes. -/
theorem geometry_of_ordered (n : ℕ) (g : OrderedGeometry n) : Geometry n := by
  rintro ⟨x,y,z⟩ h
  have nh : x.natAbs^2+y.natAbs^2+z.natAbs^2=n := by
    have eq : ((x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+(z.natAbs:ℤ)^2)=(n:ℤ) := by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs,sq_abs]
      dsimp [V.norm,V.dot] at h
      linarith only [h]
    exact_mod_cast eq
  have start : On ⟨|x|,|y|,|z|⟩ := by
    simpa only [Int.natCast_natAbs] using unsorted_on g nh
  have stepX : On ⟨x,|y|,|z|⟩ := by
    rcases le_or_gt 0 x with hx|hx
    · simpa only [abs_of_nonneg hx] using start
    · simpa only [move,abs_of_neg hx,neg_neg] using move_on .negA start
  have stepY : On ⟨x,y,|z|⟩ := by
    rcases le_or_gt 0 y with hy|hy
    · simpa only [abs_of_nonneg hy] using stepX
    · simpa only [move,abs_of_neg hy,neg_neg] using move_on .negB stepX
  change On ⟨x,y,z⟩
  rcases le_or_gt 0 z with hz|hz
  · simpa only [abs_of_nonneg hz] using stepY
  · simpa only [move,abs_of_neg hz,neg_neg] using move_on .negC stepY

end OMA.Axis23

namespace OMA.Axis23
open OMA.S_oeis_a375204

private theorem same_scale (n s t : ℕ) (ns : 0<n)
    (a : n=22*s^2 ∨ n=43*s^2) (b : n=22*t^2 ∨ n=43*t^2) : s=t := by
  have sp : 0<s := by cases s <;> simp_all
  have tp : 0<t := by cases t <;> simp_all
  rcases a with a|a <;> rcases b with b|b
  · have eq : s^2=t^2 := by omega
    exact (Nat.pow_left_inj (by decide : 2≠0)).mp eq
  · exact (OMA.QuaternionAxes.axes_disjoint s t sp tp (a.symm.trans b)).elim
  · exact (OMA.QuaternionAxes.axes_disjoint t s tp sp (b.symm.trans a)).elim
  · have eq : s^2=t^2 := by omega
    exact (Nat.pow_left_inj (by decide : 2≠0)).mp eq

private theorem nat_axial (n : ℕ) (g : Geometry n) (x y z : ℤ)
    (eq : (n:ℤ)=x^2+y^2+z^2) : ∃ t : ℕ, (n=22*t^2 ∨ n=43*t^2) ∧ (t:ℤ)∣x := by
  have e : (⟨x,y,z⟩ : V).norm=n := by dsimp [V.norm,V.dot];linarith only [eq]
  obtain ⟨t,h,hd⟩ := axial g _ e
  exact ⟨t,by exact_mod_cast h,hd⟩

/-- All subsequent steps after the finite geometry input, for the original OEIS height. -/
theorem classify_of_geometry (n : ℕ) (np : 0<n)
    (geometry : n<6*(a n).toNat^2 → Geometry n) :
    n<6*(a n).toNat^2 ↔ ∃ j : ℕ, n=22*4^j ∨ n=43*4^j := by
  constructor
  · intro bad
    have g := geometry bad
    have represented : ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ)=(x:ℤ)^2+y^2+z^2 := by
      classical
      by_contra no
      simp [a,no] at bad
    obtain ⟨x,y,z,eq⟩ := represented
    obtain ⟨s,h,_⟩ := nat_axial n g x y z eq
    have sp : 0<s := by cases s <;> simp_all
    rcases s.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨j,sj⟩|⟨p,hp,dv,odd⟩
    · refine ⟨j,?_⟩
      have id : s^2=4^j := by rw [sj,←pow_mul,Nat.mul_comm j 2,pow_mul];rfl
      simpa [id] using h
    · obtain ⟨u,hu⟩ := odd
      have lt : 2<p := by have := hp.two_le;omega
      obtain ⟨d,hd,nd⟩ : ∃ d : ℕ, (d=22 ∨ d=43) ∧ n=d*s^2 := by
        rcases h with r|r
        · exact ⟨22,Or.inl rfl,r⟩
        · exact ⟨43,Or.inr rfl,r⟩
      obtain ⟨X,Y,Z,norm,notd⟩ := OMA.QuaternionAxes.outside_axes s p hp lt dv sp d hd
      have nZ : (n:ℤ)=(d:ℤ)*(s:ℤ)^2 := by exact_mod_cast nd
      obtain ⟨t,nt,td⟩ := nat_axial n g X Y Z (nZ.trans norm)
      exact (notd (same_scale n s t np h nt ▸ td)).elim
  · rintro ⟨j,eq|eq⟩
    · subst n;exact (OMA.ThreeSquareAxisBases.axes_are_exceptions j).1
    · subst n;exact (OMA.ThreeSquareAxisBases.axes_are_exceptions j).2

end OMA.Axis23

namespace OMA.Axis23Cert

abbrev V := ℤ × ℤ × ℤ
abbrev M := V × V × V

def dot (r v : V) : ℤ := r.1*v.1+r.2.1*v.2.1+r.2.2*v.2.2

def norm2 (v : V) : ℤ := dot v v

def image (A : M) (v : V) : V := (dot A.1 v, dot A.2.1 v, dot A.2.2 v)

def isometry (d : ℤ) (A : M) : Prop := ∀ w, norm2 (image A w)=d^2*norm2 w

def rotationSafe (m : ℤ) (X : V) : Prop :=
  ∀ (d : ℤ) (A : M), 0<d → isometry d A →
    d ∣ dot A.1 X → d ∣ dot A.2.1 X → d ∣ dot A.2.2 X → d*m ≤ |dot A.1 X|

abbrev Row := V × ℤ

def Holds (m : ℤ) (X : V) (r : Row) : Prop := r.2*m ≤ dot r.1 X

def negVec (v : V) : V := (-v.1,-v.2.1,-v.2.2)

def flip (r : Row) : Row := (negVec r.1,r.2)

def rowAdd (a b : Row) : Row :=
  ((a.1.1+b.1.1,a.1.2.1+b.1.2.1,a.1.2.2+b.1.2.2),a.2+b.2)

def rowScale (c : ℕ) (a : Row) : Row :=
  (((c:ℤ)*a.1.1,c*a.1.2.1,c*a.1.2.2),c*a.2)

theorem split_holds {m : ℤ} {X : V} {r : Row} (h : r.2*m≤|dot r.1 X|) :
    Holds m X (flip r) ∨ Holds m X r := by
  have f : dot (flip r).1 X = -dot r.1 X := by simp [dot,flip,negVec];ring
  by_cases t : 0≤dot r.1 X
  · exact Or.inr (by simpa [Holds,abs_of_nonneg t] using h)
  · left
    change r.2*m ≤ dot (flip r).1 X
    rw [f]
    simpa [abs_of_nonpos (by omega : dot r.1 X≤0)] using h

theorem holds_add {m : ℤ} {X : V} {a b : Row} (ha : Holds m X a) (hb : Holds m X b) :
    Holds m X (rowAdd a b) := by
  simp only [Holds,rowAdd,dot] at *
  linarith only [ha,hb]

theorem holds_scale {m : ℤ} {X : V} {a : Row} (c : ℕ) (ha : Holds m X a) :
    Holds m X (rowScale c a) := by
  have hp := Int.mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg c)
  simp only [Holds,rowScale,dot] at *
  linarith only [hp]

theorem cauchy (r x : V) : (dot r x)^2 ≤ norm2 r*norm2 x := by
  unfold norm2 dot
  nlinarith only [sq_nonneg (r.1*x.2.1-r.2.1*x.1),sq_nonneg (r.1*x.2.2-r.2.2*x.1),
    sq_nonneg (r.2.1*x.2.2-r.2.2*x.2.1)]

def excludes (r : Row) : Bool := decide (0<r.2 ∧ 6*norm2 r.1≤r.2^2)

theorem excluded {m : ℤ} {X : V} (hm : 0<m) (inside : norm2 X<6*m^2)
    {r : Row} (e : excludes r=true) (h : Holds m X r) : False := by
  have ok : 0<r.2 ∧ 6*norm2 r.1≤r.2^2 := of_decide_eq_true e
  have pos := Int.mul_pos ok.1 hm
  change r.2*m≤dot r.1 X at h
  have squares : (r.2*m)^2≤(dot r.1 X)^2 := by
    apply (sq_le_sq₀ pos.le (pos.le.trans h)).mpr h
  have cs := cauchy r.1 X
  have nn : 0≤norm2 r.1 := by unfold norm2 dot; nlinarith only [sq_nonneg r.1.1,sq_nonneg r.1.2.1,sq_nonneg r.1.2.2]
  by_cases nz : norm2 r.1=0
  · rw [nz,zero_mul] at cs
    nlinarith only [cs,squares,sq_pos_of_pos pos]
  have upper := Int.mul_lt_mul_of_pos_left inside (by omega : 0<norm2 r.1)
  have lim := Int.mul_le_mul_of_nonneg_right ok.2 (sq_nonneg m)
  nlinarith only [cs,upper,lim,squares]

end OMA.Axis23Cert

namespace OMA.Axis23Cert

def normal (D : ℤ) (X r : V) : Prop := ∃ u : ℤ,
  D ∣ X.1-u*r.1 ∧ D ∣ X.2.1-u*r.2.1 ∧ D ∣ X.2.2-u*r.2.2

def col1 (A : M) : V := (A.1.1,A.2.1.1,A.2.2.1)
def col2 (A : M) : V := (A.1.2.1,A.2.1.2.1,A.2.2.2.1)
def col3 (A : M) : V := (A.1.2.2,A.2.1.2.2,A.2.2.2.2)

def gram (A : M) (d : ℤ) : Bool := decide (
  norm2 (col1 A)=d^2 ∧ norm2 (col2 A)=d^2 ∧ norm2 (col3 A)=d^2 ∧
  dot (col1 A) (col2 A)=0 ∧ dot (col1 A) (col3 A)=0 ∧ dot (col2 A) (col3 A)=0)

theorem gram_sound {A d} (hg : gram A d=true) : isometry d A := by
  obtain ⟨g1,g2,g3,g4,g5,g6⟩ := of_decide_eq_true hg
  intro X
  simp only [norm2,dot,col1,col2,col3,image] at *
  linear_combination g1*X.1^2 + g2*X.2.1^2 + g3*X.2.2^2 +
    2*g4*X.1*X.2.1 + 2*g5*X.1*X.2.2 + 2*g6*X.2.1*X.2.2

theorem dot_lift {D d : ℤ} {X r : V} (sm : d∣D) (eq : normal D X r)
    (v : V) (h : d∣dot v r) : d∣dot v X := by
  obtain ⟨u,ha,hb,hc⟩ := eq
  obtain ⟨a,ea⟩ := sm.trans ha
  obtain ⟨b,eb⟩ := sm.trans hb
  obtain ⟨c,ec⟩ := sm.trans hc
  obtain ⟨k,ek⟩ := h
  refine ⟨u*k+v.1*a+v.2.1*b+v.2.2*c,?_⟩
  unfold dot at *
  linear_combination u*ek+v.1*ea+v.2.1*eb+v.2.2*ec

def cutOK (D : ℤ) (rep : V) (r : Row) (A : M) : Bool :=
  decide (0<r.2 ∧ r.2∣D ∧ r.1=A.1 ∧ r.2∣dot A.1 rep ∧
      r.2∣dot A.2.1 rep ∧ r.2∣dot A.2.2 rep) && gram A r.2

theorem cutOK_sound {D rep r A} (ok : cutOK D rep r A=true) {m X}
    (safe : rotationSafe m X) (eq : normal D X rep) :
    Holds m X (flip r) ∨ Holds m X r := by
  obtain ⟨ht,hg⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,sd,first,h1,h2,h3⟩ := of_decide_eq_true ht
  apply split_holds
  rw [first]
  exact safe _ _ p (gram_sound hg) (dot_lift sd eq _ h1)
    (dot_lift sd eq _ h2) (dot_lift sd eq _ h3)

inductive Node where
  | dead
  | dual (weights : List (ℕ × ℕ))
  | cut (row lo hi : ℕ)
deriving Inhabited

def zeroRow : Row := ((0,0,0),0)

def combo (rows : ℕ → Row) : List (ℕ × ℕ) → Row
  | [] => zeroRow
  | (i,k)::t => rowAdd (rowScale k (rows i)) (combo rows t)

def dualOK (rows : ℕ → Row) (ws : List (ℕ × ℕ)) (path : List Row) : Bool :=
  ws.all (fun pair => decide (rows pair.1 ∈ path)) && excludes (combo rows ws)

theorem combo_sound (rows : ℕ → Row) (ws : List (ℕ × ℕ)) {m X}
    (h : ∀ pair ∈ ws, Holds m X (rows pair.1)) : Holds m X (combo rows ws) := by
  induction ws with
  | nil => simp [combo,Holds,zeroRow,dot]
  | cons a t ih =>
    cases a with | mk i k =>
      exact holds_add (holds_scale k (h (i,k) (by simp))) (ih fun p hp => h p (by simp [hp]))

def walk (rows : ℕ → Row) (mats : ℕ → M) (nodes : ℕ → Node)
    (D : ℤ) (rep : V) : ℕ → ℕ → List Row → Bool
  | 0,_,_ => false
  | fuel+1, i, path =>
    match nodes i with
    | .dead => false
    | .dual ws => dualOK rows ws path
    | .cut j lo hi =>
      let r := rows j
      cutOK D rep r (mats j) &&
        walk rows mats nodes D rep fuel lo (flip r::path) &&
        walk rows mats nodes D rep fuel hi (r::path)

theorem walk_sound (rows : ℕ → Row) (mats : ℕ → M) (nodes : ℕ → Node)
    {D rep m X} (eq : normal D X rep) (safe : rotationSafe m X)
    (hm : 0<m) (inside : norm2 X<6*m^2) (fuel i : ℕ) (path : List Row)
    (ok : walk rows mats nodes D rep fuel i path=true) (hp : ∀ t∈path,Holds m X t) : False := by
  induction fuel generalizing i path with
  | zero => simp [walk] at ok
  | succ fuel ih =>
    simp only [walk] at ok
    split at ok
    next => contradiction
    next ws he =>
      obtain ⟨chk,dist⟩ := Bool.and_eq_true_iff.mp ok
      apply excluded hm inside dist (combo_sound rows ws ?_)
      intro p hw
      exact hp _ (of_decide_eq_true ((List.all_eq_true.mp chk) p hw))
    next j lo hi he =>
      obtain ⟨both,right⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨ck,left⟩ := Bool.and_eq_true_iff.mp both
      rcases cutOK_sound ck safe eq with a|b
      · exact ih lo _ left (fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ a) (hp t))
      · exact ih hi _ right (fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ b) (hp t))

def start : List Row := [((1,0,0),1),((-1,1,0),0),((0,-1,1),0)]

theorem start_sound {m : ℤ} {X : V} (ord : m≤X.1 ∧ X.1≤X.2.1 ∧ X.2.1≤X.2.2) :
    ∀ t∈start,Holds m X t := by
  intro t ht
  simp only [start,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> simp [Holds,dot] <;> omega

end OMA.Axis23Cert

namespace OMA.Axis23Cert
def rowsPart0 : ℕ → Row
  | 0 => ((-1,1,0),0)
  | 1 => ((0,-1,1),0)
  | 2 => ((13,6,-18),23)
  | 3 => ((-13,-6,18),23)
  | 4 => ((1,0,0),1)
  | 5 => ((-18,3,-14),23)
  | 6 => ((-18,-3,-14),23)
  | 7 => ((18,-13,-6),23)
  | _ => default

def rowsPart8 : ℕ → Row
  | 0 => ((-18,13,6),23)
  | 1 => ((-18,-13,6),23)
  | 2 => ((6,18,-13),23)
  | 3 => ((-6,-18,13),23)
  | 4 => ((-22,3,-6),23)
  | 5 => ((-22,-3,-6),23)
  | 6 => ((18,-14,-3),23)
  | 7 => ((-18,14,3),23)
  | 8 => ((-18,-14,3),23)
  | _ => default

def rowsPart17 : ℕ → Row
  | 0 => ((6,13,-18),23)
  | 1 => ((-6,-13,18),23)
  | 2 => ((-22,6,-3),23)
  | 3 => ((-22,-6,-3),23)
  | 4 => ((14,3,-18),23)
  | 5 => ((-14,-3,18),23)
  | 6 => ((-18,6,-13),23)
  | 7 => ((-18,-6,-13),23)
  | 8 => ((18,6,-13),23)
  | _ => default

def rowsPart26 : ℕ → Row
  | 0 => ((-18,-6,13),23)
  | 1 => ((22,-6,-3),23)
  | 2 => ((-22,6,3),23)
  | 3 => ((-22,-6,3),23)
  | 4 => ((18,-14,3),23)
  | 5 => ((-18,14,-3),23)
  | 6 => ((-18,-14,-3),23)
  | 7 => ((22,-3,-6),23)
  | 8 => ((-22,3,6),23)
  | _ => default

def rowsPart35 : ℕ → Row
  | 0 => ((-22,-3,6),23)
  | 1 => ((18,-13,6),23)
  | 2 => ((-18,13,-6),23)
  | 3 => ((-18,-13,-6),23)
  | 4 => ((18,3,-14),23)
  | 5 => ((-18,-3,14),23)
  | 6 => ((18,-3,-14),23)
  | 7 => ((-18,3,14),23)
  | _ => default

def rowsPart43 : ℕ → Row
  | 0 => ((18,-6,-13),23)
  | 1 => ((-18,6,13),23)
  | 2 => ((13,-6,-18),23)
  | 3 => ((-13,6,18),23)
  | 4 => ((3,-18,-14),23)
  | 5 => ((-3,18,14),23)
  | 6 => ((-6,13,-18),23)
  | 7 => ((-6,-22,3),23)
  | 8 => ((13,-18,6),23)
  | _ => default

def rowsPart52 : ℕ → Row
  | 0 => ((-13,18,-6),23)
  | 1 => ((14,-3,-18),23)
  | 2 => ((-14,3,18),23)
  | 3 => ((6,-18,-13),23)
  | 4 => ((3,14,-18),23)
  | 5 => ((-3,-14,18),23)
  | 6 => ((-6,18,13),23)
  | 7 => ((22,6,-3),23)
  | 8 => ((14,-18,-3),23)
  | _ => default

def rowsPart61 : ℕ → Row
  | 0 => ((-14,18,3),23)
  | 1 => ((14,-18,3),23)
  | 2 => ((-14,18,-3),23)
  | 3 => ((6,-13,-18),23)
  | 4 => ((6,-13,18),23)
  | 5 => ((3,-18,14),23)
  | 6 => ((-3,18,-14),23)
  | 7 => ((-6,13,18),23)
  | 8 => ((18,13,-6),23)
  | _ => default

def rowsPart70 : ℕ → Row
  | 0 => ((22,-3,6),23)
  | 1 => ((6,22,-3),23)
  | 2 => ((13,-18,-6),23)
  | 3 => ((-13,18,6),23)
  | 4 => ((3,-22,6),23)
  | 5 => ((-3,22,-6),23)
  | 6 => ((18,-3,14),23)
  | 7 => ((22,-6,3),23)
  | _ => default

def rowsPart78 : ℕ → Row
  | 0 => ((6,-18,13),23)
  | 1 => ((-6,18,-13),23)
  | 2 => ((-6,3,-22),23)
  | 3 => ((22,3,-6),23)
  | 4 => ((18,14,-3),23)
  | 5 => ((22,3,6),23)
  | 6 => ((336,169,-372),529)
  | 7 => ((-336,-169,372),529)
  | 8 => ((-407,96,-324),529)
  | _ => default

def rowsPart87 : ℕ → Row
  | 0 => ((-492,36,-191),529)
  | 1 => ((420,160,-279),529)
  | 2 => ((-420,-160,279),529)
  | 3 => ((-471,20,-240),529)
  | 4 => ((385,300,-204),529)
  | 5 => ((-385,-300,204),529)
  | 6 => ((-425,204,-240),529)
  | 7 => ((488,-204,9),529)
  | 8 => ((-488,204,-9),529)
  | _ => default

def rowsPart96 : ℕ → Row
  | 0 => ((484,63,-204),529)
  | 1 => ((-484,-63,204),529)
  | 2 => ((-524,72,9),529)
  | 3 => ((520,-15,-96),529)
  | 4 => ((-520,15,96),529)
  | 5 => ((471,-204,-128),529)
  | 6 => ((-471,204,128),529)
  | 7 => ((304,-168,-399),529)
  | 8 => ((-304,168,399),529)
  | _ => default

def rowsPart105 : ℕ → Row
  | 0 => ((304,-273,-336),529)
  | 1 => ((-168,304,-399),529)
  | 2 => ((-273,304,-336),529)
  | 3 => ((-304,273,336),529)
  | 4 => ((-336,-399,-88),529)
  | 5 => ((-399,-336,-88),529)
  | 6 => ((380,-279,-240),529)
  | 7 => ((-380,279,240),529)
  | 8 => ((-420,-321,-20),529)
  | _ => default

def rowsPart114 : ℕ → Row
  | 0 => ((399,-48,-344),529)
  | 1 => ((-399,48,344),529)
  | 2 => ((456,-183,-196),529)
  | 3 => ((-456,183,196),529)
  | 4 => ((432,-279,-124),529)
  | 5 => ((-432,279,124),529)
  | 6 => ((-448,-279,36),529)
  | 7 => ((344,303,-264),529)
  | 8 => ((-344,-303,264),529)
  | _ => default

def rowsPart123 : ℕ → Row
  | 0 => ((-376,48,-369),529)
  | 1 => ((-399,216,-272),529)
  | 2 => ((420,-105,-304),529)
  | 3 => ((-420,105,304),529)
  | 4 => ((-480,-196,-105),529)
  | 5 => ((504,-84,-137),529)
  | 6 => ((-504,84,137),529)
  | 7 => ((-511,-108,-84),529)
  | 8 => ((457,-264,36),529)
  | _ => default

def rowsPart132 : ℕ → Row
  | 0 => ((-457,264,-36),529)
  | 1 => ((412,-84,-321),529)
  | 2 => ((-412,84,321),529)
  | 3 => ((204,196,-447),529)
  | 4 => ((-204,-196,447),529)
  | 5 => ((-471,-48,-236),529)
  | 6 => ((-489,128,-156),529)
  | 7 => ((376,-324,-183),529)
  | 8 => ((-376,324,183),529)
  | _ => default

def rowsPart141 : ℕ → Row
  | 0 => ((372,191,-324),529)
  | 1 => ((-372,-191,324),529)
  | 2 => ((-492,169,-96),529)
  | 3 => ((264,209,-408),529)
  | 4 => ((-264,-209,408),529)
  | 5 => ((-456,168,-209),529)
  | 6 => ((-456,-47,-264),529)
  | 7 => ((468,-216,-119),529)
  | _ => default

def rowsPart149 : ℕ → Row
  | 0 => ((-468,216,119),529)
  | 1 => ((321,236,-348),529)
  | 2 => ((-321,-236,348),529)
  | 3 => ((-393,-84,-344),529)
  | 4 => ((-412,264,-201),529)
  | 5 => ((457,156,-216),529)
  | 6 => ((-457,-156,216),529)
  | 7 => ((376,-216,-303),529)
  | 8 => ((-376,216,303),529)
  | _ => default

def rowsPart158 : ℕ → Row
  | 0 => ((376,-9,-372),529)
  | 1 => ((-376,9,372),529)
  | 2 => ((204,-488,-9),529)
  | 3 => ((-204,488,9),529)
  | 4 => ((-484,-201,-72),529)
  | 5 => ((303,344,-264),529)
  | 6 => ((-303,-344,264),529)
  | 7 => ((-439,-264,132),529)
  | 8 => ((196,204,-447),529)
  | _ => default

def rowsPart167 : ℕ → Row
  | 0 => ((-196,-204,447),529)
  | 1 => ((504,-15,-160),529)
  | 2 => ((-504,15,160),529)
  | 3 => ((204,-471,128),529)
  | 4 => ((-204,471,-128),529)
  | 5 => ((-447,-236,-156),529)
  | 6 => ((209,264,-408),529)
  | 7 => ((-209,-264,408),529)
  | 8 => ((300,385,-204),529)
  | _ => default

def rowsPart176 : ℕ → Row
  | 0 => ((-300,-385,204),529)
  | 1 => ((63,484,-204),529)
  | 2 => ((-63,-484,204),529)
  | 3 => ((279,-380,240),529)
  | 4 => ((-279,380,-240),529)
  | 5 => ((344,-201,-348),529)
  | 6 => ((-344,201,348),529)
  | 7 => ((196,-255,-420),529)
  | 8 => ((105,-420,304),529)
  | _ => default

def rowsPart185 : ℕ → Row
  | 0 => ((-105,420,-304),529)
  | 1 => ((-196,255,420),529)
  | 2 => ((-393,-264,-236),529)
  | 3 => ((324,-376,183),529)
  | 4 => ((-324,376,-183),529)
  | 5 => ((264,-412,-201),529)
  | 6 => ((-264,412,201),529)
  | 7 => ((264,-457,-36),529)
  | 8 => ((-264,457,36),529)
  | _ => default

def rowsPart194 : ℕ → Row
  | 0 => ((169,336,-372),529)
  | 1 => ((-169,-336,372),529)
  | 2 => ((191,372,-324),529)
  | 3 => ((-191,-372,324),529)
  | 4 => ((84,-412,321),529)
  | 5 => ((-84,412,-321),529)
  | 6 => ((524,-72,-9),529)
  | 7 => ((279,-432,124),529)
  | 8 => ((-279,432,-124),529)
  | _ => default

def rowsPart203 : ℕ → Row
  | 0 => ((236,321,-348),529)
  | 1 => ((-236,-321,348),529)
  | 2 => ((180,-321,-380),529)
  | 3 => ((160,420,-279),529)
  | 4 => ((-160,-420,279),529)
  | 5 => ((-180,321,380),529)
  | 6 => ((108,-119,-504),529)
  | 7 => ((-108,119,504),529)
  | 8 => ((84,-504,137),529)
  | _ => default

def rowsPart212 : ℕ → Row
  | 0 => ((-84,504,-137),529)
  | 1 => ((524,-9,-72),529)
  | 2 => ((-524,9,72),529)
  | 3 => ((504,-160,-15),529)
  | 4 => ((-504,160,15),529)
  | 5 => ((-447,-156,-236),529)
  | 6 => ((304,-336,-273),529)
  | 7 => ((-304,336,273),529)
  | _ => default

def rowsPart220 : ℕ → Row
  | 0 => ((168,399,-304),529)
  | 1 => ((-168,-399,304),529)
  | 2 => ((-399,-88,-336),529)
  | 3 => ((-420,-20,-321),529)
  | 4 => ((376,-303,-216),529)
  | 5 => ((-376,303,216),529)
  | 6 => ((376,-372,-9),529)
  | 7 => ((-376,372,9),529)
  | 8 => ((432,-124,-279),529)
  | _ => default

def rowsPart229 : ℕ → Row
  | 0 => ((-432,124,279),529)
  | 1 => ((-480,-105,-196),529)
  | 2 => ((504,-137,-84),529)
  | 3 => ((-504,137,84),529)
  | 4 => ((412,-321,-84),529)
  | 5 => ((-412,321,84),529)
  | 6 => ((-471,-236,-48),529)
  | 7 => ((324,183,-376),529)
  | 8 => ((-324,-183,376),529)
  | _ => default

def rowsPart238 : ℕ → Row
  | 0 => ((264,-408,209),529)
  | 1 => ((-264,408,-209),529)
  | 2 => ((-456,-209,168),529)
  | 3 => ((468,-119,-216),529)
  | 4 => ((-468,119,216),529)
  | 5 => ((-393,-344,-84),529)
  | 6 => ((-492,-191,36),529)
  | 7 => ((420,-279,160),529)
  | 8 => ((-420,279,-160),529)
  | _ => default

def rowsPart247 : ℕ → Row
  | 0 => ((488,9,-204),529)
  | 1 => ((-488,-9,204),529)
  | 2 => ((279,240,-380),529)
  | 3 => ((-279,-240,380),529)
  | 4 => ((399,272,-216),529)
  | 5 => ((-399,-272,216),529)
  | 6 => ((196,-420,-255),529)
  | 7 => ((-196,420,255),529)
  | 8 => ((457,36,-264),529)
  | _ => default

def rowsPart256 : ℕ → Row
  | 0 => ((-457,-36,264),529)
  | 1 => ((372,-324,191),529)
  | 2 => ((-372,324,-191),529)
  | 3 => ((169,-372,336),529)
  | 4 => ((-169,372,-336),529)
  | 5 => ((204,-240,-425),529)
  | 6 => ((-204,240,425),529)
  | 7 => ((-300,-425,96),529)
  | 8 => ((-385,204,-300),529)
  | _ => default

def rowsPart265 : ℕ → Row
  | 0 => ((204,128,-471),529)
  | 1 => ((-204,-128,471),529)
  | 2 => ((-300,96,-425),529)
  | 3 => ((6,-3,22),23)
  | 4 => ((168,-304,399),529)
  | 5 => ((264,-201,-412),529)
  | 6 => ((-264,201,412),529)
  | 7 => ((236,-348,321),529)
  | 8 => ((-236,348,-321),529)
  | _ => default

def rowsPart274 : ℕ → Row
  | 0 => ((105,304,-420),529)
  | 1 => ((-105,-304,420),529)
  | 2 => ((204,-425,-240),529)
  | 3 => ((204,-447,196),529)
  | 4 => ((-204,447,-196),529)
  | 5 => ((300,-96,425),529)
  | 6 => ((-204,425,240),529)
  | 7 => ((300,425,-96),529)
  | 8 => ((385,-204,300),529)
  | _ => default

def rows (i : ℕ) : Row := if i<141 then (if i<70 then (if i<35 then (if i<17 then (if i<8 then (rowsPart0 (i-0)) else (rowsPart8 (i-8))) else (if i<26 then (rowsPart17 (i-17)) else (rowsPart26 (i-26)))) else (if i<52 then (if i<43 then (rowsPart35 (i-35)) else (rowsPart43 (i-43))) else (if i<61 then (rowsPart52 (i-52)) else (rowsPart61 (i-61))))) else (if i<105 then (if i<87 then (if i<78 then (rowsPart70 (i-70)) else (rowsPart78 (i-78))) else (if i<96 then (rowsPart87 (i-87)) else (rowsPart96 (i-96)))) else (if i<123 then (if i<114 then (rowsPart105 (i-105)) else (rowsPart114 (i-114))) else (if i<132 then (rowsPart123 (i-123)) else (rowsPart132 (i-132)))))) else (if i<212 then (if i<176 then (if i<158 then (if i<149 then (rowsPart141 (i-141)) else (rowsPart149 (i-149))) else (if i<167 then (rowsPart158 (i-158)) else (rowsPart167 (i-167)))) else (if i<194 then (if i<185 then (rowsPart176 (i-176)) else (rowsPart185 (i-185))) else (if i<203 then (rowsPart194 (i-194)) else (rowsPart203 (i-203))))) else (if i<247 then (if i<229 then (if i<220 then (rowsPart212 (i-212)) else (rowsPart220 (i-220))) else (if i<238 then (rowsPart229 (i-229)) else (rowsPart238 (i-238)))) else (if i<265 then (if i<256 then (rowsPart247 (i-247)) else (rowsPart256 (i-256))) else (if i<274 then (rowsPart265 (i-265)) else (rowsPart274 (i-274))))))
def completionsPart0 : ℕ → M
  | 0 => default
  | 1 => default
  | 2 => default
  | 3 => ((-13,-6,18),(-18,-3,-14),(-6,22,3))
  | 4 => default
  | 5 => ((-18,3,-14),(-13,6,18),(-6,-22,3))
  | 6 => ((-18,-3,-14),(-13,-6,18),(-6,22,3))
  | 7 => default
  | _ => default

def completionsPart8 : ℕ → M
  | 0 => ((-18,13,6),(-14,-18,-3),(-3,6,-22))
  | 1 => ((-18,-13,6),(-14,18,-3),(-3,-6,-22))
  | 2 => default
  | 3 => ((-6,-18,13),(-22,3,-6),(-3,14,18))
  | 4 => ((-22,3,-6),(-6,-18,13),(-3,14,18))
  | 5 => ((-22,-3,-6),(-6,18,13),(-3,-14,18))
  | 6 => default
  | 7 => ((-18,14,3),(-13,-18,6),(-6,-3,-22))
  | 8 => ((-18,-14,3),(-13,18,6),(-6,3,-22))
  | _ => default

def completionsPart17 : ℕ → M
  | 0 => default
  | 1 => ((-6,-13,18),(-22,6,-3),(-3,-18,-14))
  | 2 => ((-22,6,-3),(-6,-13,18),(-3,-18,-14))
  | 3 => ((-22,-6,-3),(-6,13,18),(-3,18,-14))
  | 4 => default
  | 5 => ((-14,-3,18),(-18,6,-13),(-3,-22,-6))
  | 6 => ((-18,6,-13),(-14,-3,18),(-3,-22,-6))
  | 7 => ((-18,-6,-13),(-14,3,18),(-3,22,-6))
  | 8 => default
  | _ => default

def completionsPart26 : ℕ → M
  | 0 => ((-18,-6,13),(-14,3,-18),(-3,22,6))
  | 1 => default
  | 2 => ((-22,6,3),(-6,-13,-18),(-3,-18,14))
  | 3 => ((-22,-6,3),(-6,13,-18),(-3,18,14))
  | 4 => default
  | 5 => ((-18,14,-3),(-13,-18,-6),(-6,-3,22))
  | 6 => ((-18,-14,-3),(-13,18,-6),(-6,3,22))
  | 7 => default
  | 8 => ((-22,3,6),(-6,-18,-13),(-3,14,-18))
  | _ => default

def completionsPart35 : ℕ → M
  | 0 => ((-22,-3,6),(-6,18,-13),(-3,-14,-18))
  | 1 => default
  | 2 => ((-18,13,-6),(-14,-18,3),(-3,6,22))
  | 3 => ((-18,-13,-6),(-14,18,3),(-3,-6,22))
  | 4 => default
  | 5 => ((-18,-3,14),(-13,-6,-18),(-6,22,-3))
  | 6 => default
  | 7 => ((-18,3,14),(-13,6,-18),(-6,-22,-3))
  | _ => default

def completionsPart43 : ℕ → M
  | 0 => default
  | 1 => ((-18,6,13),(-14,-3,-18),(-3,-22,6))
  | 2 => default
  | 3 => ((-13,6,18),(-18,3,-14),(-6,-22,3))
  | 4 => default
  | 5 => ((-3,18,14),(-22,-6,3),(-6,13,-18))
  | 6 => ((-6,13,-18),(-22,-6,3),(-3,18,14))
  | 7 => ((-6,-22,3),(-18,3,-14),(-13,6,18))
  | 8 => default
  | _ => default

def completionsPart52 : ℕ → M
  | 0 => ((-13,18,-6),(-18,-14,-3),(-6,3,22))
  | 1 => default
  | 2 => ((-14,3,18),(-18,-6,-13),(-3,22,-6))
  | 3 => default
  | 4 => default
  | 5 => ((-3,-14,18),(-22,-3,-6),(-6,18,13))
  | 6 => ((-6,18,13),(-22,-3,-6),(-3,-14,18))
  | 7 => default
  | 8 => default
  | _ => default

def completionsPart61 : ℕ → M
  | 0 => ((-14,18,3),(-18,-13,-6),(-3,-6,22))
  | 1 => default
  | 2 => ((-14,18,-3),(-18,-13,6),(-3,-6,-22))
  | 3 => default
  | 4 => default
  | 5 => default
  | 6 => ((-3,18,-14),(-22,-6,-3),(-6,13,18))
  | 7 => ((-6,13,18),(-22,-6,-3),(-3,18,-14))
  | 8 => default
  | _ => default

def completionsPart70 : ℕ → M
  | 0 => default
  | 1 => default
  | 2 => default
  | 3 => ((-13,18,6),(-18,-14,3),(-6,3,-22))
  | 4 => default
  | 5 => ((-3,22,-6),(-18,-6,-13),(-14,3,18))
  | 6 => default
  | 7 => default
  | _ => default

def completionsPart78 : ℕ → M
  | 0 => default
  | 1 => ((-6,18,-13),(-22,-3,6),(-3,-14,-18))
  | 2 => ((-6,3,-22),(-18,-14,3),(-13,18,6))
  | 3 => default
  | 4 => default
  | 5 => default
  | 6 => default
  | 7 => ((-336,-169,372),(-407,96,-324),(-36,492,191))
  | 8 => ((-407,96,-324),(-336,-169,372),(-36,492,191))
  | _ => default

def completionsPart87 : ℕ → M
  | 0 => ((-492,36,-191),(-169,-336,372),(-96,407,324))
  | 1 => default
  | 2 => ((-420,-160,279),(-321,180,-380),(-20,471,240))
  | 3 => ((-471,20,-240),(-180,321,380),(-160,-420,279))
  | 4 => default
  | 5 => ((-385,-300,204),(-300,96,-425),(-204,425,240))
  | 6 => ((-425,204,-240),(-300,-385,204),(-96,300,425))
  | 7 => default
  | 8 => ((-488,204,-9),(-201,-484,-72),(-36,-63,524))
  | _ => default

def completionsPart96 : ℕ → M
  | 0 => default
  | 1 => ((-484,-63,204),(-201,-36,-488),(-72,524,-9))
  | 2 => ((-524,72,9),(-63,-484,204),(-36,-201,-488))
  | 3 => default
  | 4 => ((-520,15,96),(-96,-160,-495),(-15,504,-160))
  | 5 => default
  | 6 => ((-471,204,128),(-236,-447,-156),(-48,196,-489))
  | 7 => default
  | 8 => ((-304,168,399),(-336,-399,-88),(-273,304,-336))
  | _ => default

def completionsPart105 : ℕ → M
  | 0 => default
  | 1 => ((-168,304,-399),(-399,-336,-88),(-304,273,336))
  | 2 => ((-273,304,-336),(-336,-399,-88),(-304,168,399))
  | 3 => ((-304,273,336),(-399,-336,-88),(-168,304,-399))
  | 4 => ((-336,-399,-88),(-304,168,399),(-273,304,-336))
  | 5 => ((-399,-336,-88),(-304,273,336),(-168,304,-399))
  | 6 => default
  | 7 => ((-380,279,240),(-321,-420,-20),(-180,160,-471))
  | 8 => ((-420,-321,-20),(-279,380,-240),(-160,180,471))
  | _ => default

def completionsPart114 : ℕ → M
  | 0 => default
  | 1 => ((-399,48,344),(-272,-369,-264),(-216,376,-303))
  | 2 => default
  | 3 => ((-456,183,196),(-268,-324,-321),(-9,376,-372))
  | 4 => default
  | 5 => ((-432,279,124),(-279,-448,36),(-124,36,-513))
  | 6 => ((-448,-279,36),(-279,432,-124),(-36,124,513))
  | 7 => default
  | 8 => ((-344,-303,264),(-399,216,-272),(-48,376,369))
  | _ => default

def completionsPart123 : ℕ → M
  | 0 => ((-376,48,-369),(-303,-344,264),(-216,399,272))
  | 1 => ((-399,216,-272),(-344,-303,264),(-48,376,369))
  | 2 => default
  | 3 => ((-420,105,304),(-255,196,-420),(-196,-480,-105))
  | 4 => ((-480,-196,-105),(-196,255,420),(-105,420,-304))
  | 5 => default
  | 6 => ((-504,84,137),(-119,108,-504),(-108,-511,-84))
  | 7 => ((-511,-108,-84),(-108,119,504),(-84,504,-137))
  | 8 => default
  | _ => default

def completionsPart132 : ℕ → M
  | 0 => ((-457,264,-36),(-264,-439,132),(-36,-132,-511))
  | 1 => default
  | 2 => ((-412,84,321),(-264,-393,-236),(-201,344,-348))
  | 3 => default
  | 4 => ((-204,-196,447),(-471,-48,-236),(-128,489,156))
  | 5 => ((-471,-48,-236),(-204,-196,447),(-128,489,156))
  | 6 => ((-489,128,-156),(-196,-204,447),(-48,-471,-236))
  | 7 => default
  | 8 => ((-376,324,183),(-372,-321,-196),(-9,-268,456))
  | _ => default

def completionsPart141 : ℕ → M
  | 0 => default
  | 1 => ((-372,-191,324),(-336,-36,-407),(-169,492,96))
  | 2 => ((-492,169,-96),(-191,-372,324),(-36,-336,-407))
  | 3 => default
  | 4 => ((-264,-209,408),(-456,168,-209),(-47,-456,-264))
  | 5 => ((-456,168,-209),(-264,-209,408),(-47,-456,-264))
  | 6 => ((-456,-47,-264),(-209,-264,408),(-168,456,209))
  | 7 => default
  | _ => default

def completionsPart149 : ℕ → M
  | 0 => ((-468,216,119),(-191,-156,-468),(-156,-457,216))
  | 1 => default
  | 2 => ((-321,-236,348),(-412,264,-201),(-84,-393,-344))
  | 3 => ((-393,-84,-344),(-264,412,201),(-236,-321,348))
  | 4 => ((-412,264,-201),(-321,-236,348),(-84,-393,-344))
  | 5 => default
  | 6 => ((-457,-156,216),(-216,468,-119),(-156,-191,-468))
  | 7 => default
  | 8 => ((-376,216,303),(-369,-272,-264),(-48,399,-344))
  | _ => default

def completionsPart158 : ℕ → M
  | 0 => default
  | 1 => ((-376,9,372),(-324,-268,-321),(-183,456,-196))
  | 2 => default
  | 3 => ((-204,488,9),(-484,-201,-72),(-63,-36,524))
  | 4 => ((-484,-201,-72),(-204,488,9),(-63,-36,524))
  | 5 => default
  | 6 => ((-303,-344,264),(-376,48,-369),(-216,399,272))
  | 7 => ((-439,-264,132),(-264,457,36),(-132,-36,-511))
  | 8 => default
  | _ => default

def completionsPart167 : ℕ → M
  | 0 => ((-196,-204,447),(-489,128,-156),(-48,-471,-236))
  | 1 => default
  | 2 => ((-504,15,160),(-160,-96,-495),(-15,520,-96))
  | 3 => default
  | 4 => ((-204,471,-128),(-447,-236,-156),(-196,48,489))
  | 5 => ((-447,-236,-156),(-204,471,-128),(-196,48,489))
  | 6 => default
  | 7 => ((-209,-264,408),(-456,-47,-264),(-168,456,209))
  | 8 => default
  | _ => default

def completionsPart176 : ℕ → M
  | 0 => ((-300,-385,204),(-425,204,-240),(-96,300,425))
  | 1 => default
  | 2 => ((-63,-484,204),(-524,72,9),(-36,-201,-488))
  | 3 => default
  | 4 => ((-279,380,-240),(-420,-321,-20),(-160,180,471))
  | 5 => default
  | 6 => ((-344,201,348),(-393,-264,-236),(-84,412,-321))
  | 7 => default
  | 8 => default
  | _ => default

def completionsPart185 : ℕ → M
  | 0 => ((-105,420,-304),(-480,-196,-105),(-196,255,420))
  | 1 => ((-196,255,420),(-480,-196,-105),(-105,420,-304))
  | 2 => ((-393,-264,-236),(-344,201,348),(-84,412,-321))
  | 3 => default
  | 4 => ((-324,376,-183),(-321,-372,-196),(-268,-9,456))
  | 5 => default
  | 6 => ((-264,412,201),(-393,-84,-344),(-236,-321,348))
  | 7 => default
  | 8 => ((-264,457,36),(-439,-264,132),(-132,-36,-511))
  | _ => default

def completionsPart194 : ℕ → M
  | 0 => default
  | 1 => ((-169,-336,372),(-492,36,-191),(-96,407,324))
  | 2 => default
  | 3 => ((-191,-372,324),(-492,169,-96),(-36,-336,-407))
  | 4 => default
  | 5 => ((-84,412,-321),(-393,-264,-236),(-344,201,348))
  | 6 => default
  | 7 => default
  | 8 => ((-279,432,-124),(-448,-279,36),(-36,124,513))
  | _ => default

def completionsPart203 : ℕ → M
  | 0 => default
  | 1 => ((-236,-321,348),(-393,-84,-344),(-264,412,201))
  | 2 => default
  | 3 => default
  | 4 => ((-160,-420,279),(-471,20,-240),(-180,321,380))
  | 5 => ((-180,321,380),(-471,20,-240),(-160,-420,279))
  | 6 => default
  | 7 => ((-108,119,504),(-511,-108,-84),(-84,504,-137))
  | 8 => default
  | _ => default

def completionsPart212 : ℕ → M
  | 0 => ((-84,504,-137),(-511,-108,-84),(-108,119,504))
  | 1 => default
  | 2 => ((-524,9,72),(-63,204,-484),(-36,-488,-201))
  | 3 => default
  | 4 => ((-504,160,15),(-160,-495,-96),(-15,-96,520))
  | 5 => ((-447,-156,-236),(-204,-128,471),(-196,489,48))
  | 6 => default
  | 7 => ((-304,336,273),(-399,-88,-336),(-168,-399,304))
  | _ => default

def completionsPart220 : ℕ → M
  | 0 => default
  | 1 => ((-168,-399,304),(-399,-88,-336),(-304,336,273))
  | 2 => ((-399,-88,-336),(-304,336,273),(-168,-399,304))
  | 3 => ((-420,-20,-321),(-279,-240,380),(-160,471,180))
  | 4 => default
  | 5 => ((-376,303,216),(-369,-264,-272),(-48,-344,399))
  | 6 => default
  | 7 => ((-376,372,9),(-324,-321,-268),(-183,-196,456))
  | 8 => default
  | _ => default

def completionsPart229 : ℕ → M
  | 0 => ((-432,124,279),(-279,36,-448),(-124,-513,36))
  | 1 => ((-480,-105,-196),(-196,420,255),(-105,-304,420))
  | 2 => default
  | 3 => ((-504,137,84),(-119,-504,108),(-108,-84,-511))
  | 4 => default
  | 5 => ((-412,321,84),(-264,-236,-393),(-201,-348,344))
  | 6 => ((-471,-236,-48),(-204,447,-196),(-128,156,489))
  | 7 => default
  | 8 => ((-324,-183,376),(-321,-196,-372),(-268,456,-9))
  | _ => default

def completionsPart238 : ℕ → M
  | 0 => default
  | 1 => ((-264,408,-209),(-456,-209,168),(-47,-264,-456))
  | 2 => ((-456,-209,168),(-264,408,-209),(-47,-264,-456))
  | 3 => default
  | 4 => ((-468,119,216),(-191,-468,-156),(-156,216,-457))
  | 5 => ((-393,-344,-84),(-264,201,412),(-236,348,-321))
  | 6 => ((-492,-191,36),(-169,372,-336),(-96,324,407))
  | 7 => default
  | 8 => ((-420,279,-160),(-321,-380,180),(-20,240,471))
  | _ => default

def completionsPart247 : ℕ → M
  | 0 => default
  | 1 => ((-488,-9,204),(-201,-72,-484),(-36,524,-63))
  | 2 => default
  | 3 => ((-279,-240,380),(-420,-20,-321),(-160,471,180))
  | 4 => default
  | 5 => ((-399,-272,216),(-344,264,-303),(-48,369,376))
  | 6 => default
  | 7 => ((-196,420,255),(-480,-105,-196),(-105,-304,420))
  | 8 => default
  | _ => default

def completionsPart256 : ℕ → M
  | 0 => ((-457,-36,264),(-264,132,-439),(-36,-511,-132))
  | 1 => default
  | 2 => ((-372,324,-191),(-336,-407,-36),(-169,96,492))
  | 3 => default
  | 4 => ((-169,372,-336),(-492,-191,36),(-96,324,407))
  | 5 => default
  | 6 => ((-204,240,425),(-385,204,-300),(-300,-425,96))
  | 7 => ((-300,-425,96),(-385,204,-300),(-204,240,425))
  | 8 => ((-385,204,-300),(-300,-425,96),(-204,240,425))
  | _ => default

def completionsPart265 : ℕ → M
  | 0 => default
  | 1 => ((-204,-128,471),(-447,-156,-236),(-196,489,48))
  | 2 => ((-300,96,-425),(-385,-300,204),(-204,425,240))
  | 3 => default
  | 4 => default
  | 5 => default
  | 6 => ((-264,201,412),(-393,-344,-84),(-236,348,-321))
  | 7 => default
  | 8 => ((-236,348,-321),(-393,-344,-84),(-264,201,412))
  | _ => default

def completionsPart274 : ℕ → M
  | 0 => default
  | 1 => ((-105,-304,420),(-480,-105,-196),(-196,420,255))
  | 2 => default
  | 3 => default
  | 4 => ((-204,447,-196),(-471,-236,-48),(-128,156,489))
  | 5 => default
  | 6 => ((-204,425,240),(-385,-300,204),(-300,96,-425))
  | 7 => default
  | 8 => default
  | _ => default

def completions (i : ℕ) : M := if i<141 then (if i<70 then (if i<35 then (if i<17 then (if i<8 then (completionsPart0 (i-0)) else (completionsPart8 (i-8))) else (if i<26 then (completionsPart17 (i-17)) else (completionsPart26 (i-26)))) else (if i<52 then (if i<43 then (completionsPart35 (i-35)) else (completionsPart43 (i-43))) else (if i<61 then (completionsPart52 (i-52)) else (completionsPart61 (i-61))))) else (if i<105 then (if i<87 then (if i<78 then (completionsPart70 (i-70)) else (completionsPart78 (i-78))) else (if i<96 then (completionsPart87 (i-87)) else (completionsPart96 (i-96)))) else (if i<123 then (if i<114 then (completionsPart105 (i-105)) else (completionsPart114 (i-114))) else (if i<132 then (completionsPart123 (i-123)) else (completionsPart132 (i-132)))))) else (if i<212 then (if i<176 then (if i<158 then (if i<149 then (completionsPart141 (i-141)) else (completionsPart149 (i-149))) else (if i<167 then (completionsPart158 (i-158)) else (completionsPart167 (i-167)))) else (if i<194 then (if i<185 then (completionsPart176 (i-176)) else (completionsPart185 (i-185))) else (if i<203 then (completionsPart194 (i-194)) else (completionsPart203 (i-203))))) else (if i<247 then (if i<229 then (if i<220 then (completionsPart212 (i-212)) else (completionsPart220 (i-220))) else (if i<238 then (completionsPart229 (i-229)) else (completionsPart238 (i-238)))) else (if i<265 then (if i<256 then (completionsPart247 (i-247)) else (completionsPart256 (i-256))) else (if i<274 then (completionsPart265 (i-265)) else (completionsPart274 (i-274))))))
def nodesPart0 : ℕ → Node
  | 0 => .dual [(0,38),(1,55),(2,3)]
  | 1 => .dual [(3,7),(0,96),(4,241)]
  | 2 => .cut 3 0 1
  | 3 => .dual [(5,1),(4,23)]
  | 4 => .cut 5 2 3
  | 5 => .dual [(6,1),(4,23)]
  | 6 => .cut 6 4 5
  | 7 => .dual [(0,31),(7,2)]
  | 8 => .dual [(8,1),(4,23)]
  | _ => default

def nodesPart9 : ℕ → Node
  | 0 => .cut 8 7 8
  | 1 => .dual [(9,1),(4,23)]
  | 2 => .cut 9 9 10
  | 3 => .dual [(1,31),(10,2)]
  | 4 => .dual [(11,47),(0,1015),(4,1466)]
  | 5 => .cut 11 12 13
  | 6 => .dual [(12,1),(4,23)]
  | 7 => .cut 12 14 15
  | 8 => .dual [(13,1),(4,23)]
  | 9 => .cut 13 16 17
  | _ => default

def nodesPart19 : ℕ → Node
  | 0 => .dual [(0,16),(14,1)]
  | 1 => .dual [(15,1),(4,23)]
  | 2 => .cut 15 19 20
  | 3 => .dual [(16,1),(4,23)]
  | 4 => .cut 16 21 22
  | 5 => .dual [(1,31),(17,2)]
  | 6 => .dual [(18,7),(0,145),(4,241)]
  | 7 => .cut 18 24 25
  | 8 => .dual [(19,1),(4,23)]
  | _ => default

def nodesPart28 : ℕ → Node
  | 0 => .cut 19 26 27
  | 1 => .dual [(20,1),(4,23)]
  | 2 => .cut 20 28 29
  | 3 => .dual [(0,43),(1,53),(21,3)]
  | 4 => .dual [(22,10),(0,111),(4,332)]
  | 5 => .cut 22 31 32
  | 6 => .dual [(23,1),(4,23)]
  | 7 => .cut 23 33 34
  | 8 => .dual [(24,1),(4,23)]
  | 9 => .cut 24 35 36
  | _ => default

def nodesPart38 : ℕ → Node
  | 0 => .dual [(0,43),(1,50),(25,3)]
  | 1 => .dual [(26,1),(4,23)]
  | 2 => .cut 26 38 39
  | 3 => .dual [(0,53),(1,22),(27,3)]
  | 4 => .dual [(28,1),(4,23)]
  | 5 => .cut 28 41 42
  | 6 => .dual [(29,1),(4,23)]
  | 7 => .cut 29 43 44
  | 8 => .dual [(0,16),(30,1)]
  | _ => default

def nodesPart47 : ℕ → Node
  | 0 => .dual [(31,1),(4,23)]
  | 1 => .cut 31 46 47
  | 2 => .dual [(32,1),(4,23)]
  | 3 => .cut 32 48 49
  | 4 => .dual [(0,53),(1,31),(33,3)]
  | 5 => .dual [(34,1),(4,23)]
  | 6 => .cut 34 51 52
  | 7 => .dual [(35,1),(4,23)]
  | 8 => .cut 35 53 54
  | 9 => .dual [(0,31),(36,2)]
  | _ => default

def nodesPart57 : ℕ → Node
  | 0 => .dual [(37,1),(4,23)]
  | 1 => .cut 37 56 57
  | 2 => .dual [(38,1),(4,23)]
  | 3 => .cut 38 58 59
  | 4 => .dual [(0,47),(1,49),(39,3)]
  | 5 => .dual [(40,1),(4,23)]
  | 6 => .cut 40 61 62
  | 7 => .cut 16 58 22
  | 8 => .dual [(0,53),(1,43),(41,3)]
  | 9 => .dual [(42,1),(4,23)]
  | _ => default

def nodesPart67 : ℕ → Node
  | 0 => .cut 42 65 66
  | 1 => .cut 20 67 29
  | 2 => .dual [(0,55),(1,38),(43,3)]
  | 3 => .dual [(44,1),(4,23)]
  | 4 => .cut 44 69 70
  | 5 => .cut 35 71 54
  | 6 => .cut 9 21 10
  | 7 => .cut 6 2 5
  | 8 => .cut 19 74 27
  | 9 => .cut 38 48 59
  | _ => default

def nodesPart77 : ℕ → Node
  | 0 => .cut 13 35 17
  | 1 => .cut 12 40 15
  | 2 => .dual [(0,50),(1,43),(45,3)]
  | 3 => .dual [(46,1),(47,1)]
  | 4 => .dead
  | 5 => .cut 48 80 81
  | 6 => .dual [(49,2),(1,31)]
  | 7 => .cut 49 82 83
  | 8 => .dual [(46,145),(50,96),(4,3703)]
  | _ => default

def nodesPart86 : ℕ → Node
  | 0 => .cut 50 84 85
  | 1 => .cut 46 79 86
  | 2 => .cut 5 87 3
  | 3 => .cut 29 88 44
  | 4 => .cut 32 9 49
  | 5 => .dual [(0,31),(51,2)]
  | 6 => .dual [(52,1),(1,12),(4,15)]
  | 7 => .cut 52 91 92
  | 8 => .cut 16 93 22
  | 9 => .cut 32 94 49
  | _ => default

def nodesPart96 : ℕ → Node
  | 0 => .dual [(0,49),(1,47),(53,3)]
  | 1 => .dual [(54,1),(55,1)]
  | 2 => .dual [(1,16),(56,1)]
  | 3 => .dual [(57,10),(0,221),(4,332)]
  | 4 => .cut 57 98 99
  | 5 => .cut 58 97 100
  | 6 => .cut 54 96 101
  | 7 => .cut 24 102 36
  | 8 => .cut 13 103 17
  | _ => default

def nodesPart105 : ℕ → Node
  | 0 => .cut 20 71 29
  | 1 => .cut 12 63 15
  | 2 => .cut 5 58 3
  | 3 => .cut 19 21 27
  | 4 => .dual [(22,1),(59,1)]
  | 5 => .cut 22 31 109
  | 6 => .cut 23 110 34
  | 7 => .cut 29 111 44
  | 8 => .cut 35 40 54
  | 9 => .cut 23 71 34
  | _ => default

def nodesPart115 : ℕ → Node
  | 0 => .dual [(0,16),(60,1)]
  | 1 => .dual [(61,74),(1,555),(4,1477)]
  | 2 => .cut 61 115 116
  | 3 => .cut 38 117 59
  | 4 => .cut 20 118 29
  | 5 => .cut 32 74 49
  | 6 => .cut 35 43 54
  | 7 => .cut 13 28 17
  | 8 => .cut 16 63 22
  | _ => default

def nodesPart124 : ℕ → Node
  | 0 => .dual [(0,16),(62,1)]
  | 1 => .dual [(63,74),(1,777),(4,1261)]
  | 2 => .cut 63 124 125
  | 3 => .cut 9 126 10
  | 4 => .cut 29 127 44
  | 5 => .cut 24 67 36
  | 6 => .dual [(0,19),(64,1),(65,1)]
  | 7 => .dual [(0,440),(4,481),(66,19)]
  | 8 => .dual [(67,1),(1,16)]
  | 9 => .cut 67 131 132
  | _ => default

def nodesPart134 : ℕ → Node
  | 0 => .cut 68 130 133
  | 1 => .cut 49 134 83
  | 2 => .cut 29 135 44
  | 3 => .cut 20 136 29
  | 4 => .cut 13 9 17
  | 5 => .dual [(22,1),(69,1)]
  | 6 => .cut 22 31 139
  | 7 => .cut 23 140 34
  | 8 => .cut 9 141 10
  | 9 => .dual [(52,1),(70,1)]
  | _ => default

def nodesPart144 : ℕ → Node
  | 0 => .cut 52 91 143
  | 1 => .cut 32 144 49
  | 2 => .cut 12 145 15
  | 3 => .dual [(18,1),(71,1)]
  | 4 => .cut 18 24 147
  | 5 => .cut 50 148 85
  | 6 => .cut 46 79 149
  | 7 => .cut 5 150 3
  | 8 => .cut 19 151 27
  | 9 => .cut 24 21 36
  | _ => default

def nodesPart154 : ℕ → Node
  | 0 => .cut 38 71 59
  | 1 => .cut 35 58 54
  | 2 => .cut 29 48 44
  | 3 => .cut 5 35 3
  | 4 => .cut 32 40 49
  | 5 => .cut 35 127 54
  | 6 => .cut 13 118 17
  | 7 => .dual [(0,31),(72,2)]
  | 8 => .dual [(54,416),(73,333),(4,15355)]
  | _ => default

def nodesPart163 : ℕ → Node
  | 0 => .cut 73 161 162
  | 1 => .cut 54 96 163
  | 2 => .cut 24 164 36
  | 3 => .cut 16 165 22
  | 4 => .cut 19 14 27
  | 5 => .cut 12 167 15
  | 6 => .cut 6 9 5
  | 7 => .cut 20 21 29
  | 8 => .cut 5 67 3
  | 9 => .cut 13 21 17
  | _ => default

def nodesPart173 : ℕ → Node
  | 0 => .dual [(3,1),(59,1)]
  | 1 => .cut 3 0 173
  | 2 => .cut 6 174 5
  | 3 => .cut 29 175 44
  | 4 => .cut 12 118 15
  | 5 => .cut 24 58 36
  | 6 => .cut 16 71 22
  | 7 => .cut 32 35 49
  | 8 => .cut 20 63 29
  | _ => default

def nodesPart182 : ℕ → Node
  | 0 => .cut 35 48 54
  | 1 => .dual [(54,239),(0,877),(47,277)]
  | 2 => .dual [(54,161219),(74,78279),(59,168751)]
  | 3 => .dual [(75,1),(65,1)]
  | 4 => .cut 75 184 185
  | 5 => .cut 48 183 186
  | 6 => .cut 49 187 83
  | 7 => .cut 54 96 188
  | 8 => .cut 24 189 36
  | 9 => .cut 29 190 44
  | _ => default

def nodesPart192 : ℕ → Node
  | 0 => .cut 16 67 22
  | 1 => .cut 35 63 54
  | 2 => .cut 13 74 17
  | 3 => .dual [(52,1),(76,1)]
  | 4 => .cut 52 91 195
  | 5 => .cut 46 79 196
  | 6 => .cut 5 197 3
  | 7 => .cut 32 198 49
  | 8 => .cut 23 58 34
  | _ => default

def nodesPart201 : ℕ → Node
  | 0 => .cut 20 40 29
  | 1 => .cut 12 48 15
  | 2 => .dual [(63,1),(77,1)]
  | 3 => .cut 63 124 203
  | 4 => .cut 9 204 10
  | 5 => .cut 19 205 27
  | 6 => .dual [(0,799),(4,758),(78,35)]
  | 7 => .dual [(79,2),(1,31)]
  | 8 => .cut 79 207 208
  | 9 => .cut 35 209 54
  | _ => default

def nodesPart211 : ℕ → Node
  | 0 => .cut 13 210 17
  | 1 => .cut 19 9 27
  | 2 => .cut 16 127 22
  | 3 => .cut 5 21 3
  | 4 => .cut 29 16 44
  | 5 => .cut 20 53 29
  | 6 => .cut 32 118 49
  | 7 => .cut 6 35 5
  | 8 => .cut 16 40 22
  | 9 => .cut 6 58 5
  | _ => default

def nodesPart221 : ℕ → Node
  | 0 => .cut 29 21 44
  | 1 => .cut 13 127 17
  | 2 => .cut 35 118 54
  | 3 => .cut 20 48 29
  | 4 => .cut 12 43 15
  | 5 => .dual [(54,848),(52,777),(4,28471)]
  | 6 => .cut 52 91 226
  | 7 => .cut 54 96 227
  | 8 => .cut 24 228 36
  | 9 => .cut 32 229 49
  | _ => default

def nodesPart231 : ℕ → Node
  | 0 => .cut 5 71 3
  | 1 => .cut 32 93 49
  | 2 => .cut 35 232 54
  | 3 => .cut 19 35 27
  | 4 => .cut 38 40 59
  | 5 => .cut 12 67 15
  | 6 => .cut 20 58 29
  | 7 => .cut 29 9 44
  | 8 => .cut 6 21 5
  | _ => default

def nodesPart240 : ℕ → Node
  | 0 => .dual [(54,1),(63,1),(4,37)]
  | 1 => .cut 63 124 240
  | 2 => .cut 54 96 241
  | 3 => .cut 24 242 36
  | 4 => .cut 9 243 10
  | 5 => .dual [(73,1),(55,1)]
  | 6 => .dual [(73,156),(57,101),(4,3487)]
  | 7 => .cut 57 98 246
  | 8 => .cut 58 245 247
  | 9 => .dual [(73,733),(80,1214),(1,19573)]
  | _ => default

def nodesPart250 : ℕ → Node
  | 0 => .cut 80 248 249
  | 1 => .cut 73 161 250
  | 2 => .cut 16 251 22
  | 3 => .cut 13 252 17
  | 4 => .cut 38 127 59
  | 5 => .cut 5 9 3
  | 6 => .cut 19 48 27
  | 7 => .cut 20 35 29
  | 8 => .cut 13 40 17
  | 9 => .dual [(54,1),(81,1)]
  | _ => default

def nodesPart260 : ℕ → Node
  | 0 => .cut 54 96 259
  | 1 => .cut 24 260 36
  | 2 => .cut 35 261 54
  | 3 => .cut 29 71 44
  | 4 => .cut 12 74 15
  | 5 => .cut 35 67 54
  | 6 => .cut 6 126 5
  | 7 => .cut 9 266 10
  | 8 => .cut 20 232 29
  | 9 => .dual [(54,38),(0,979),(77,93)]
  | _ => default

def nodesPart270 : ℕ → Node
  | 0 => .cut 54 96 269
  | 1 => .cut 24 270 36
  | 2 => .cut 19 271 27
  | 3 => .cut 12 71 15
  | 4 => .dual [(73,1105),(4,19791),(65,592)]
  | 5 => .cut 49 274 83
  | 6 => .cut 80 275 249
  | 7 => .cut 73 161 276
  | 8 => .cut 16 277 22
  | _ => default

def nodesPart279 : ℕ → Node
  | 0 => .cut 29 278 44
  | 1 => .cut 38 63 59
  | 2 => .dual [(46,1),(55,1)]
  | 3 => .dual [(57,1),(71,1)]
  | 4 => .cut 57 98 282
  | 5 => .cut 58 281 283
  | 6 => .cut 50 284 85
  | 7 => .cut 46 79 285
  | 8 => .cut 5 286 3
  | 9 => .cut 13 287 17
  | _ => default

def nodesPart289 : ℕ → Node
  | 0 => .dual [(54,1),(64,1)]
  | 1 => .cut 68 289 133
  | 2 => .cut 54 96 290
  | 3 => .cut 24 291 36
  | 4 => .cut 20 292 29
  | 5 => .cut 13 63 17
  | 6 => .cut 32 67 49
  | 7 => .dual [(61,1),(77,1)]
  | 8 => .cut 61 115 296
  | 9 => .cut 38 297 59
  | _ => default

def nodesPart299 : ℕ → Node
  | 0 => .cut 19 298 27
  | 1 => .dual [(46,1),(72,1)]
  | 2 => .dead
  | 3 => .dual [(80,1),(76,1)]
  | 4 => .cut 80 301 302
  | 5 => .dual [(50,1),(82,1)]
  | 6 => .cut 50 303 304
  | 7 => .cut 73 300 305
  | 8 => .cut 46 79 306
  | 9 => .cut 5 307 3
  | _ => default

def nodesPart309 : ℕ → Node
  | 0 => .cut 16 308 22
  | 1 => .dual [(3,1),(81,1)]
  | 2 => .cut 3 0 310
  | 3 => .cut 6 311 5
  | 4 => .cut 35 312 54
  | 5 => .cut 23 9 34
  | 6 => .cut 29 40 44
  | 7 => .cut 12 21 15
  | 8 => .cut 24 63 36
  | _ => default

def nodesPart318 : ℕ → Node
  | 0 => .dual [(0,31),(1,18),(4,25),(64,1)]
  | 1 => .cut 68 318 209
  | 2 => .cut 35 319 54
  | 3 => .cut 20 320 29
  | 4 => .cut 5 117 3
  | 5 => .cut 38 322 59
  | 6 => .cut 12 9 15
  | 7 => .dual [(52,1),(77,1)]
  | 8 => .cut 52 91 325
  | 9 => .cut 32 326 49
  | _ => default

def nodesPart328 : ℕ → Node
  | 0 => .cut 19 327 27
  | 1 => .cut 9 67 10
  | 2 => .dual [(0,799),(4,758),(55,35)]
  | 3 => .cut 58 330 100
  | 4 => .cut 49 331 83
  | 5 => .cut 13 332 17
  | 6 => .cut 29 333 44
  | 7 => .cut 23 48 34
  | 8 => .cut 12 53 15
  | _ => default

def nodesPart337 : ℕ → Node
  | 0 => .cut 20 127 29
  | 1 => .dual [(3,1),(82,1)]
  | 2 => .cut 3 0 338
  | 3 => .cut 6 339 5
  | 4 => .cut 16 340 22
  | 5 => .cut 13 43 17
  | 6 => .cut 35 28 54
  | 7 => .cut 32 63 49
  | 8 => .dual [(54,1),(45,1)]
  | 9 => .dual [(74,1),(71,1)]
  | _ => default

def nodesPart347 : ℕ → Node
  | 0 => .dual [(54,221),(75,111),(4,5290)]
  | 1 => .cut 75 346 347
  | 2 => .dual [(54,18589),(50,10101),(4,484877)]
  | 3 => .cut 50 348 349
  | 4 => .cut 46 345 350
  | 5 => .cut 54 96 351
  | 6 => .cut 5 352 3
  | 7 => .cut 24 353 36
  | 8 => .cut 29 118 44
  | _ => default

def nodesPart356 : ℕ → Node
  | 0 => .cut 29 58 44
  | 1 => .dual [(73,1621),(1,16737),(81,1558)]
  | 2 => .cut 73 161 357
  | 3 => .cut 16 358 22
  | 4 => .cut 35 359 54
  | 5 => .cut 9 40 10
  | 6 => .dual [(11,1),(71,1)]
  | 7 => .cut 11 12 362
  | 8 => .cut 50 363 85
  | 9 => .cut 46 79 364
  | _ => default

def nodesPart366 : ℕ → Node
  | 0 => .cut 5 365 3
  | 1 => .cut 12 366 15
  | 2 => .cut 6 48 5
  | 3 => .dual [(54,37),(61,37),(4,1477)]
  | 4 => .cut 61 115 369
  | 5 => .cut 54 96 370
  | 6 => .cut 24 371 36
  | 7 => .cut 38 372 59
  | 8 => .cut 19 71 27
  | 9 => .cut 13 232 17
  | _ => default

def nodesPart376 : ℕ → Node
  | 0 => .cut 20 9 29
  | 1 => .cut 6 63 5
  | 2 => .dual [(11,1),(82,1)]
  | 3 => .cut 11 12 378
  | 4 => .cut 73 161 379
  | 5 => .cut 16 380 22
  | 6 => .cut 12 381 15
  | 7 => .cut 13 58 17
  | 8 => .cut 38 35 59
  | 9 => .cut 24 48 36
  | _ => default

def nodesPart386 : ℕ → Node
  | 0 => .cut 9 71 10
  | 1 => .cut 35 9 54
  | 2 => .cut 19 67 27
  | 3 => .cut 38 67 59
  | 4 => .dual [(0,19),(65,1),(81,1)]
  | 5 => .cut 49 390 83
  | 6 => .cut 35 391 54
  | 7 => .cut 29 392 44
  | 8 => .dual [(54,1),(2,1)]
  | _ => default

def nodesPart395 : ℕ → Node
  | 0 => .cut 3 394 1
  | 1 => .cut 54 96 395
  | 2 => .cut 6 396 5
  | 3 => .cut 24 397 36
  | 4 => .cut 12 58 15
  | 5 => .cut 23 21 34
  | 6 => .dual [(0,19),(64,1),(83,1)]
  | 7 => .dual [(68,1),(55,1)]
  | 8 => .cut 58 402 100
  | 9 => .cut 68 401 403
  | _ => default

def nodesPart405 : ℕ → Node
  | 0 => .cut 13 404 17
  | 1 => .cut 20 405 29
  | 2 => .cut 5 126 3
  | 3 => .cut 9 407 10
  | 4 => .dual [(73,1),(77,1)]
  | 5 => .cut 73 161 409
  | 6 => .cut 16 410 22
  | 7 => .cut 19 411 27
  | 8 => .cut 19 43 27
  | 9 => .dual [(63,1),(70,1)]
  | _ => default

def nodesPart415 : ℕ → Node
  | 0 => .cut 63 124 414
  | 1 => .cut 9 415 10
  | 2 => .cut 12 416 15
  | 3 => .cut 24 9 36
  | 4 => .cut 32 71 49
  | 5 => .cut 13 48 17
  | 6 => .cut 29 63 44
  | 7 => .cut 20 74 29
  | 8 => .cut 35 21 54
  | 9 => .cut 16 35 22
  | _ => default

def nodesPart425 : ℕ → Node
  | 0 => .cut 24 40 36
  | 1 => .cut 6 71 5
  | 2 => .cut 19 58 27
  | 3 => .cut 5 48 3
  | 4 => .cut 32 127 49
  | 5 => .cut 29 53 44
  | 6 => .cut 20 16 29
  | 7 => .cut 16 118 22
  | 8 => .cut 12 35 15
  | _ => default

def nodesPart434 : ℕ → Node
  | 0 => .cut 19 40 27
  | 1 => .cut 13 67 17
  | 2 => .cut 6 117 5
  | 3 => .cut 38 436 59
  | 4 => .cut 29 232 44
  | 5 => .dual [(73,1),(64,1)]
  | 6 => .dual [(73,49),(4,808),(66,33)]
  | 7 => .cut 67 440 132
  | 8 => .cut 68 439 441
  | 9 => .cut 80 442 249
  | _ => default

def nodesPart444 : ℕ → Node
  | 0 => .cut 73 161 443
  | 1 => .cut 16 444 22
  | 2 => .cut 20 445 29
  | 3 => .cut 9 63 10
  | 4 => .dual [(46,1),(81,1)]
  | 5 => .cut 46 79 448
  | 6 => .cut 5 449 3
  | 7 => .cut 35 450 54
  | 8 => .cut 38 21 59
  | 9 => .cut 19 63 27
  | _ => default

def nodesPart454 : ℕ → Node
  | 0 => .dual [(22,1),(81,1)]
  | 1 => .cut 22 31 454
  | 2 => .cut 23 455 34
  | 3 => .cut 35 456 54
  | 4 => .cut 16 9 22
  | 5 => .dual [(46,1),(64,1)]
  | 6 => .dual [(66,1),(71,1)]
  | 7 => .cut 67 460 132
  | 8 => .cut 68 459 461
  | 9 => .cut 50 462 85
  | _ => default

def nodesPart464 : ℕ → Node
  | 0 => .cut 46 79 463
  | 1 => .cut 5 464 3
  | 2 => .cut 20 465 29
  | 3 => .cut 29 67 44
  | 4 => .cut 32 58 49
  | 5 => .cut 54 96 14
  | 6 => .cut 24 469 36
  | 7 => .cut 12 470 15
  | 8 => .cut 13 71 17
  | _ => default

def nodesPart473 : ℕ → Node
  | 0 => .cut 9 48 10
  | 1 => .cut 29 28 44
  | 2 => .cut 32 21 49
  | 3 => .cut 9 58 10
  | 4 => .cut 6 67 5
  | 5 => .cut 13 53 17
  | 6 => .cut 35 16 54
  | 7 => .cut 38 9 59
  | 8 => .cut 24 71 36
  | 9 => .cut 16 48 22
  | _ => default

def nodesPart483 : ℕ → Node
  | 0 => .cut 20 43 29
  | 1 => .dual [(46,23),(84,1)]
  | 2 => .dual [(85,1),(59,23)]
  | 3 => .cut 85 484 485
  | 4 => .dual [(86,1),(4,529)]
  | 5 => .cut 86 486 487
  | 6 => .dual [(87,1),(4,529)]
  | 7 => .cut 87 488 489
  | 8 => .dual [(46,23),(88,1)]
  | _ => default

def nodesPart492 : ℕ → Node
  | 0 => .dual [(89,1),(4,529)]
  | 1 => .cut 89 491 492
  | 2 => .dual [(90,1),(4,529)]
  | 3 => .cut 90 493 494
  | 4 => .dual [(46,505441),(65,372416),(91,29735)]
  | 5 => .dual [(92,1),(4,529)]
  | 6 => .cut 92 496 497
  | 7 => .dual [(93,1),(4,529)]
  | 8 => .cut 93 498 499
  | 9 => .dual [(0,346),(94,1)]
  | _ => default

def nodesPart502 : ℕ → Node
  | 0 => .dual [(95,1),(4,529)]
  | 1 => .cut 95 501 502
  | 2 => .dual [(46,23),(96,1)]
  | 3 => .dual [(97,1),(4,529)]
  | 4 => .cut 97 504 505
  | 5 => .dual [(98,1),(4,529)]
  | 6 => .cut 98 506 507
  | 7 => .dual [(46,23),(99,1)]
  | 8 => .dual [(100,1),(4,529)]
  | _ => default

def nodesPart511 : ℕ → Node
  | 0 => .cut 100 509 510
  | 1 => .dual [(46,23),(101,1)]
  | 2 => .dual [(102,1),(4,529)]
  | 3 => .cut 102 512 513
  | 4 => .dual [(46,23),(103,1)]
  | 5 => .dual [(104,1),(105,1)]
  | 6 => .dual [(106,2),(1,703)]
  | 7 => .cut 106 81 517
  | 8 => .dual [(107,1),(65,23)]
  | 9 => .cut 107 518 519
  | _ => default

def nodesPart521 : ℕ → Node
  | 0 => .cut 108 516 520
  | 1 => .cut 104 515 521
  | 2 => .dual [(109,1),(71,23)]
  | 3 => .cut 109 522 523
  | 4 => .dual [(110,1),(4,529)]
  | 5 => .cut 110 524 525
  | 6 => .dual [(46,23),(111,1)]
  | 7 => .dual [(112,1),(4,529)]
  | 8 => .cut 112 527 528
  | 9 => .dual [(113,1),(4,529)]
  | _ => default

def nodesPart531 : ℕ → Node
  | 0 => .cut 113 529 530
  | 1 => .dual [(46,23),(114,1)]
  | 2 => .dual [(115,1),(4,529)]
  | 3 => .cut 115 532 533
  | 4 => .dual [(46,23),(116,1)]
  | 5 => .dual [(117,1),(4,529)]
  | 6 => .cut 117 535 536
  | 7 => .dual [(46,23),(118,1)]
  | 8 => .dual [(119,1),(4,529)]
  | 9 => .cut 119 538 539
  | _ => default

def nodesPart541 : ℕ → Node
  | 0 => .dual [(120,1),(4,529)]
  | 1 => .cut 120 540 541
  | 2 => .dual [(46,422377),(1,5695743),(121,29030)]
  | 3 => .dual [(122,1),(71,23)]
  | 4 => .cut 122 543 544
  | 5 => .dual [(123,1),(4,529)]
  | 6 => .cut 123 545 546
  | 7 => .dual [(124,1),(4,529)]
  | 8 => .cut 124 547 548
  | _ => default

def nodesPart550 : ℕ → Node
  | 0 => .dual [(46,23),(125,1)]
  | 1 => .dual [(126,1),(4,529)]
  | 2 => .cut 126 550 551
  | 3 => .dual [(127,1),(4,529)]
  | 4 => .cut 127 552 553
  | 5 => .dual [(46,23),(128,1)]
  | 6 => .dual [(129,1),(4,529)]
  | 7 => .cut 129 555 556
  | 8 => .dual [(130,1),(4,529)]
  | 9 => .cut 130 557 558
  | _ => default

def nodesPart560 : ℕ → Node
  | 0 => .dual [(0,721),(131,2)]
  | 1 => .dual [(132,1),(4,529)]
  | 2 => .cut 132 560 561
  | 3 => .dual [(46,23),(133,1)]
  | 4 => .dual [(134,1),(4,529)]
  | 5 => .cut 134 563 564
  | 6 => .dual [(46,23),(135,1)]
  | 7 => .dual [(136,929),(0,381893),(4,771218)]
  | 8 => .cut 136 566 567
  | 9 => .dual [(137,1),(4,529)]
  | _ => default

def nodesPart570 : ℕ → Node
  | 0 => .cut 137 568 569
  | 1 => .dual [(138,1),(4,529)]
  | 2 => .cut 138 570 571
  | 3 => .dual [(46,23),(139,1)]
  | 4 => .dual [(140,1),(4,529)]
  | 5 => .cut 140 573 574
  | 6 => .dual [(46,23),(141,1)]
  | 7 => .dual [(142,1),(4,529)]
  | 8 => .cut 142 576 577
  | 9 => .dual [(143,1),(4,529)]
  | _ => default

def nodesPart580 : ℕ → Node
  | 0 => .cut 143 578 579
  | 1 => .dual [(46,23),(144,1)]
  | 2 => .dual [(145,1),(59,23)]
  | 3 => .cut 145 581 582
  | 4 => .dual [(146,1),(4,529)]
  | 5 => .cut 146 583 584
  | 6 => .dual [(147,1),(4,529)]
  | 7 => .cut 147 585 586
  | 8 => .dual [(46,23),(148,1)]
  | _ => default

def nodesPart589 : ℕ → Node
  | 0 => .dual [(149,1),(4,529)]
  | 1 => .cut 149 588 589
  | 2 => .dual [(46,23),(150,1)]
  | 3 => .dual [(151,1),(71,23)]
  | 4 => .cut 151 591 592
  | 5 => .dual [(152,1),(4,529)]
  | 6 => .cut 152 593 594
  | 7 => .dual [(153,1),(4,529)]
  | 8 => .cut 153 595 596
  | 9 => .dual [(46,23),(154,1)]
  | _ => default

def nodesPart599 : ℕ → Node
  | 0 => .dual [(155,1),(4,529)]
  | 1 => .cut 155 598 599
  | 2 => .dual [(46,23),(156,1)]
  | 3 => .dual [(157,1),(4,529)]
  | 4 => .cut 157 601 602
  | 5 => .cut 153 603 596
  | 6 => .dual [(46,23),(158,1)]
  | 7 => .dual [(159,1),(4,529)]
  | 8 => .cut 159 605 606
  | 9 => .cut 86 607 487
  | _ => default

def nodesPart609 : ℕ → Node
  | 0 => .cut 90 540 494
  | 1 => .cut 124 545 548
  | 2 => .cut 93 610 499
  | 3 => .dual [(48,23),(160,1)]
  | 4 => .dual [(161,20281),(4,5343429),(65,373097)]
  | 5 => .cut 161 612 613
  | 6 => .cut 127 614 553
  | 7 => .dual [(162,1),(4,529)]
  | 8 => .cut 162 615 616
  | 9 => .dual [(104,1),(135,1)]
  | _ => default

def nodesPart619 : ℕ → Node
  | 0 => .cut 136 618 567
  | 1 => .cut 107 619 519
  | 2 => .cut 104 515 620
  | 3 => .cut 109 621 523
  | 4 => .cut 137 622 569
  | 5 => .cut 146 537 584
  | 6 => .dual [(46,81763),(1,1559902),(163,6745)]
  | 7 => .dual [(164,1),(71,23)]
  | 8 => .cut 164 625 626
  | _ => default

def nodesPart628 : ℕ → Node
  | 0 => .cut 123 627 546
  | 1 => .cut 152 628 594
  | 2 => .cut 87 552 489
  | 3 => .cut 130 493 558
  | 4 => .dual [(165,1),(4,529)]
  | 5 => .cut 165 498 632
  | 6 => .dual [(46,23),(166,1)]
  | 7 => .dual [(167,929),(0,389325),(4,771218)]
  | 8 => .cut 167 634 635
  | 9 => .cut 138 636 571
  | _ => default

def nodesPart638 : ℕ → Node
  | 0 => .cut 98 637 507
  | 1 => .dual [(46,23),(168,1)]
  | 2 => .dual [(169,1),(4,529)]
  | 3 => .cut 169 639 640
  | 4 => .dual [(71,23),(170,1)]
  | 5 => .dual [(171,1),(65,23)]
  | 6 => .cut 171 642 643
  | 7 => .dual [(172,1),(4,529)]
  | 8 => .cut 172 644 645
  | _ => default

def nodesPart647 : ℕ → Node
  | 0 => .cut 143 646 579
  | 1 => .dual [(46,23),(105,1)]
  | 2 => .dual [(46,23),(173,1)]
  | 3 => .dual [(174,1),(71,23)]
  | 4 => .cut 174 649 650
  | 5 => .cut 108 648 651
  | 6 => .cut 110 652 525
  | 7 => .cut 147 653 586
  | 8 => .cut 143 565 579
  | 9 => .cut 147 651 586
  | _ => default

def nodesPart657 : ℕ → Node
  | 0 => .cut 137 656 569
  | 1 => .cut 153 578 596
  | 2 => .cut 146 488 584
  | 3 => .cut 90 590 494
  | 4 => .dual [(46,372416),(65,505441),(175,29735)]
  | 5 => .dual [(176,1),(71,23)]
  | 6 => .cut 176 661 662
  | 7 => .cut 152 663 594
  | 8 => .cut 93 664 499
  | _ => default

def nodesPart666 : ℕ → Node
  | 0 => .cut 162 614 616
  | 1 => .cut 87 666 489
  | 2 => .dual [(1,344),(177,1)]
  | 3 => .dual [(178,1),(71,23)]
  | 4 => .cut 178 668 669
  | 5 => .cut 107 670 519
  | 6 => .cut 104 515 671
  | 7 => .cut 109 672 523
  | 8 => .cut 98 673 507
  | 9 => .cut 172 534 645
  | _ => default

def nodesPart676 : ℕ → Node
  | 0 => .dual [(46,111),(71,221),(179,10)]
  | 1 => .dual [(180,1),(65,23)]
  | 2 => .cut 180 676 677
  | 3 => .cut 113 678 530
  | 4 => .cut 120 679 541
  | 5 => .cut 123 603 546
  | 6 => .cut 130 540 558
  | 7 => .cut 165 610 632
  | 8 => .dual [(46,23),(181,1)]
  | 9 => .dual [(182,1),(183,1)]
  | _ => default

def nodesPart686 : ℕ → Node
  | 0 => .dual [(71,23),(184,1)]
  | 1 => .dual [(185,1),(1,362)]
  | 2 => .cut 185 686 687
  | 3 => .cut 186 685 688
  | 4 => .cut 182 684 689
  | 5 => .dual [(187,1),(4,529)]
  | 6 => .cut 187 690 691
  | 7 => .cut 127 692 553
  | 8 => .cut 138 493 571
  | 9 => .cut 143 503 579
  | _ => default

def nodesPart696 : ℕ → Node
  | 0 => .cut 98 656 507
  | 1 => .cut 153 593 596
  | 2 => .cut 172 697 645
  | 3 => .cut 110 486 525
  | 4 => .cut 86 699 487
  | 5 => .cut 90 679 494
  | 6 => .cut 93 603 499
  | 7 => .cut 162 607 616
  | 8 => .cut 127 514 553
  | _ => default

def nodesPart705 : ℕ → Node
  | 0 => .cut 137 537 569
  | 1 => .dual [(0,350),(188,1)]
  | 2 => .dual [(189,1),(65,23)]
  | 3 => .cut 189 706 707
  | 4 => .cut 120 708 541
  | 5 => .cut 123 578 546
  | 6 => .cut 146 552 584
  | 7 => .cut 130 590 558
  | 8 => .dual [(46,23),(190,1)]
  | 9 => .dual [(191,1),(192,1)]
  | _ => default

def nodesPart715 : ℕ → Node
  | 0 => .dual [(193,1586),(1,333853),(4,661753)]
  | 1 => .cut 193 714 715
  | 2 => .cut 191 713 716
  | 3 => .cut 152 717 594
  | 4 => .cut 165 718 632
  | 5 => .dual [(1,354),(194,1)]
  | 6 => .dual [(195,1),(71,23)]
  | 7 => .cut 195 720 721
  | 8 => .cut 182 684 722
  | _ => default

def nodesPart724 : ℕ → Node
  | 0 => .cut 187 723 691
  | 1 => .cut 87 724 489
  | 2 => .cut 165 603 632
  | 3 => .cut 187 607 691
  | 4 => .cut 138 540 571
  | 5 => .cut 124 575 548
  | 6 => .dual [(46,23),(183,1)]
  | 7 => .dual [(1,348),(196,1)]
  | 8 => .dual [(197,1),(71,23)]
  | 9 => .cut 197 731 732
  | _ => default

def nodesPart734 : ℕ → Node
  | 0 => .cut 186 730 733
  | 1 => .cut 127 734 553
  | 2 => .cut 143 735 579
  | 3 => .cut 137 488 569
  | 4 => .cut 90 708 494
  | 5 => .cut 93 578 499
  | 6 => .cut 162 585 616
  | 7 => .cut 87 514 489
  | 8 => .cut 98 537 507
  | _ => default

def nodesPart743 : ℕ → Node
  | 0 => .cut 172 628 645
  | 1 => .cut 130 679 558
  | 2 => .cut 137 552 569
  | 3 => .cut 130 708 558
  | 4 => .cut 165 578 632
  | 5 => .dual [(182,1),(144,1)]
  | 6 => .cut 145 748 582
  | 7 => .cut 182 684 749
  | 8 => .cut 187 750 691
  | 9 => .cut 146 751 584
  | _ => default

def nodesPart753 : ℕ → Node
  | 0 => .cut 138 590 571
  | 1 => .cut 152 575 594
  | 2 => .cut 143 733 579
  | 3 => .cut 87 755 489
  | 4 => .cut 147 493 586
  | 5 => .cut 98 488 507
  | 6 => .cut 93 663 499
  | 7 => .cut 172 759 645
  | 8 => .dual [(108,1),(160,1)]
  | 9 => .cut 161 761 613
  | _ => default

def nodesPart763 : ℕ → Node
  | 0 => .cut 108 648 762
  | 1 => .cut 110 763 525
  | 2 => .cut 162 764 616
  | 3 => .cut 124 529 548
  | 4 => .cut 127 534 553
  | 5 => .cut 120 498 541
  | 6 => .cut 98 552 507
  | 7 => .cut 130 641 558
  | 8 => .dual [(48,23),(192,1)]
  | 9 => .cut 193 771 715
  | _ => default

def nodesPart773 : ℕ → Node
  | 0 => .cut 165 772 632
  | 1 => .cut 172 773 645
  | 2 => .dual [(182,1),(105,1)]
  | 3 => .dual [(71,23),(198,1)]
  | 4 => .dual [(199,2),(1,733)]
  | 5 => .cut 199 776 777
  | 6 => .cut 106 778 517
  | 7 => .cut 108 775 779
  | 8 => .cut 182 684 780
  | _ => default

def nodesPart782 : ℕ → Node
  | 0 => .cut 187 781 691
  | 1 => .cut 110 782 525
  | 2 => .cut 138 679 571
  | 3 => .cut 143 607 579
  | 4 => .cut 147 540 586
  | 5 => .cut 127 697 553
  | 6 => .cut 90 562 494
  | 7 => .cut 93 565 499
  | 8 => .cut 162 570 616
  | 9 => .cut 152 529 594
  | _ => default

def nodesPart792 : ℕ → Node
  | 0 => .cut 87 534 489
  | 1 => .cut 120 610 541
  | 2 => .cut 127 628 553
  | 3 => .cut 130 562 558
  | 4 => .cut 165 565 632
  | 5 => .dual [(182,984750608),(136,824825793),(59,37291196575)]
  | 6 => .cut 136 566 797
  | 7 => .cut 182 684 798
  | 8 => .cut 187 799 691
  | _ => default

def nodesPart801 : ℕ → Node
  | 0 => .cut 137 800 569
  | 1 => .cut 138 708 571
  | 2 => .cut 143 585 579
  | 3 => .cut 87 697 489
  | 4 => .cut 90 498 494
  | 5 => .dual [(161,46799043),(46,1485278080),(200,93080003)]
  | 6 => .cut 161 612 806
  | 7 => .cut 162 807 616
  | 8 => .cut 98 808 507
  | 9 => .dual [(104,110567877),(71,4885577371),(179,229221200)]
  | _ => default

def nodesPart811 : ℕ → Node
  | 0 => .cut 180 810 677
  | 1 => .cut 104 515 811
  | 2 => .cut 109 812 523
  | 3 => .cut 113 813 530
  | 4 => .cut 109 708 523
  | 5 => .cut 146 534 584
  | 6 => .dual [(0,711),(201,2)]
  | 7 => .dual [(202,1),(65,23)]
  | 8 => .cut 202 817 818
  | _ => default

def nodesPart820 : ℕ → Node
  | 0 => .cut 152 819 594
  | 1 => .cut 120 820 541
  | 2 => .cut 87 628 489
  | 3 => .cut 130 498 558
  | 4 => .dual [(182,1),(200,1)]
  | 5 => .cut 182 684 824
  | 6 => .cut 187 825 691
  | 7 => .cut 98 826 507
  | 8 => .cut 172 575 645
  | 9 => .cut 108 648 733
  | _ => default

def nodesPart830 : ℕ → Node
  | 0 => .cut 110 829 525
  | 1 => .cut 143 830 579
  | 2 => .cut 147 679 586
  | 3 => .cut 153 607 596
  | 4 => .cut 90 610 494
  | 5 => .cut 127 759 553
  | 6 => .cut 137 514 569
  | 7 => .cut 98 514 507
  | 8 => .cut 172 529 645
  | 9 => .cut 110 534 525
  | _ => default

def nodesPart840 : ℕ → Node
  | 0 => .cut 120 603 541
  | 1 => .cut 130 610 558
  | 2 => .cut 127 773 553
  | 3 => .cut 138 562 571
  | 4 => .cut 143 570 579
  | 5 => .cut 147 708 586
  | 6 => .cut 146 697 584
  | 7 => .dual [(65,23),(203,1)]
  | 8 => .dual [(204,1),(71,23)]
  | 9 => .cut 204 847 848
  | _ => default

def nodesPart850 : ℕ → Node
  | 0 => .cut 191 713 849
  | 1 => .cut 152 850 594
  | 2 => .cut 90 851 494
  | 3 => .cut 87 759 489
  | 4 => .cut 162 493 616
  | 5 => .cut 162 540 616
  | 6 => .cut 137 534 569
  | 7 => .cut 120 578 541
  | 8 => .cut 146 628 584
  | _ => default

def nodesPart859 : ℕ → Node
  | 0 => .cut 130 851 558
  | 1 => .cut 87 773 489
  | 2 => .cut 138 498 571
  | 3 => .cut 98 755 507
  | 4 => .cut 110 593 525
  | 5 => .cut 153 863 596
  | 6 => .cut 113 488 530
  | 7 => .cut 90 603 494
  | 8 => .cut 93 607 499
  | 9 => .cut 90 578 494
  | _ => default

def nodesPart869 : ℕ → Node
  | 0 => .cut 146 759 584
  | 1 => .cut 162 590 616
  | 2 => .cut 98 534 507
  | 3 => .cut 172 819 645
  | 4 => .cut 120 872 541
  | 5 => .dual [(108,325522),(1,199876025),(163,691217)]
  | 6 => .cut 164 874 626
  | 7 => .cut 108 648 875
  | 8 => .cut 123 876 546
  | 9 => .cut 110 877 525
  | _ => default

def nodesPart879 : ℕ → Node
  | 0 => .cut 113 552 530
  | 1 => .cut 130 603 558
  | 2 => .cut 165 607 632
  | 3 => .cut 138 610 571
  | 4 => .cut 127 575 553
  | 5 => .cut 137 697 569
  | 6 => .cut 98 697 507
  | 7 => .cut 90 646 494
  | 8 => .dual [(108,408917),(65,16431330),(175,779909)]
  | 9 => .cut 176 887 662
  | _ => default

def nodesPart889 : ℕ → Node
  | 0 => .cut 108 648 888
  | 1 => .cut 110 889 525
  | 2 => .cut 93 890 499
  | 3 => .cut 162 679 616
  | 4 => .cut 127 529 553
  | 5 => .cut 120 565 541
  | 6 => .cut 137 628 569
  | 7 => .cut 130 578 558
  | 8 => .cut 165 583 632
  | _ => default

def nodesPart898 : ℕ → Node
  | 0 => .cut 146 897 584
  | 1 => .cut 138 851 571
  | 2 => .cut 87 575 489
  | 3 => .cut 143 493 579
  | 4 => .cut 147 498 586
  | 5 => .cut 147 610 586
  | 6 => .cut 127 600 553
  | 7 => .cut 90 565 494
  | 8 => .cut 137 759 569
  | 9 => .cut 162 708 616
  | _ => default

def nodesPart908 : ℕ → Node
  | 0 => .dual [(104,1),(190,1)]
  | 1 => .cut 191 908 849
  | 2 => .cut 107 909 519
  | 3 => .cut 104 515 910
  | 4 => .cut 109 911 523
  | 5 => .cut 152 912 594
  | 6 => .cut 87 529 489
  | 7 => .cut 98 628 507
  | 8 => .cut 130 646 558
  | 9 => .dual [(108,1),(192,1)]
  | _ => default

def nodesPart918 : ℕ → Node
  | 0 => .cut 193 917 715
  | 1 => .cut 108 648 918
  | 2 => .cut 110 919 525
  | 3 => .cut 165 920 632
  | 4 => .dual [(182,3290554041),(71,122076696917),(179,6177929161)]
  | 5 => .cut 180 922 677
  | 6 => .cut 182 684 923
  | 7 => .cut 187 924 691
  | 8 => .cut 113 925 530
  | 9 => .cut 138 603 571
  | _ => default

def nodesPart928 : ℕ → Node
  | 0 => .cut 143 540 579
  | 1 => .cut 146 575 584
  | 2 => .cut 143 590 579
  | 3 => .cut 147 851 586
  | 4 => .cut 87 600 489
  | 5 => .cut 86 498 487
  | 6 => .cut 98 759 507
  | 7 => .cut 120 819 541
  | 8 => .cut 127 935 553
  | _ => default

def nodesPart937 : ℕ → Node
  | 0 => .cut 130 565 558
  | 1 => .cut 137 773 569
  | 2 => .cut 182 684 708
  | 3 => .cut 187 939 691
  | 4 => .cut 138 578 571
  | 5 => .cut 138 646 571
  | 6 => .cut 110 575 525
  | 7 => .cut 143 679 579
  | 8 => .cut 147 603 586
  | 9 => .cut 86 610 487
  | _ => default

def nodesPart947 : ℕ → Node
  | 0 => .dual [(186,1),(205,1)]
  | 1 => .dual [(1,699),(206,2)]
  | 2 => .dual [(207,1),(71,23)]
  | 3 => .cut 207 948 949
  | 4 => .cut 208 947 950
  | 5 => .cut 186 730 951
  | 6 => .cut 90 952 494
  | 7 => .cut 127 953 553
  | 8 => .cut 162 562 616
  | _ => default

def nodesPart956 : ℕ → Node
  | 0 => .cut 146 529 584
  | 1 => .cut 87 935 489
  | 2 => .cut 130 503 558
  | 3 => .dual [(193,2430203253),(46,54940051145),(200,4161878905)]
  | 4 => .cut 193 771 959
  | 5 => .cut 165 960 632
  | 6 => .cut 98 961 507
  | 7 => .dual [(186,1),(209,1)]
  | 8 => .cut 210 963 688
  | 9 => .cut 186 730 964
  | _ => default

def nodesPart966 : ℕ → Node
  | 0 => .cut 127 965 553
  | 1 => .cut 130 966 558
  | 2 => .cut 138 565 571
  | 3 => .cut 137 575 569
  | 4 => .cut 143 708 579
  | 5 => .cut 147 578 586
  | 6 => .cut 152 486 594
  | 7 => .cut 86 972 487
  | 8 => .dual [(46,23),(205,1)]
  | _ => default

def nodesPart975 : ℕ → Node
  | 0 => .cut 208 974 722
  | 1 => .cut 90 975 494
  | 2 => .cut 87 976 489
  | 3 => .cut 93 493 499
  | 4 => .cut 162 498 616
  | 5 => .cut 98 511 507
  | 6 => .cut 107 644 519
  | 7 => .cut 104 515 981
  | 8 => .cut 109 982 523
  | 9 => .cut 172 983 645
  | _ => default

def nodesPart985 : ℕ → Node
  | 0 => .cut 110 529 525
  | 1 => .cut 113 534 530
  | 2 => .cut 120 607 541
  | 3 => .cut 87 722 489
  | 4 => .cut 130 988 558
  | 5 => .cut 165 493 632
  | 6 => .cut 187 498 691
  | 7 => .cut 138 503 571
  | 8 => .cut 98 575 507
  | 9 => .cut 172 651 645
  | _ => default

def nodesPart995 : ℕ → Node
  | 0 => .cut 147 994 586
  | 1 => .cut 113 697 530
  | 2 => .cut 86 603 487
  | 3 => .cut 90 607 494
  | 4 => .cut 162 610 616
  | 5 => .cut 137 529 569
  | 6 => .cut 146 935 584
  | 7 => .cut 108 648 819
  | 8 => .cut 110 1002 525
  | 9 => .cut 120 1003 541
  | _ => default

def nodesPart1005 : ℕ → Node
  | 0 => .cut 113 628 530
  | 1 => .cut 130 607 558
  | 2 => .cut 165 540 632
  | 3 => .cut 187 545 691
  | 4 => .cut 124 1008 548
  | 5 => .cut 127 636 553
  | 6 => .cut 138 1010 571
  | 7 => .cut 143 562 579
  | 8 => .cut 147 565 586
  | _ => default

def nodesPart1014 : ℕ → Node
  | 0 => .cut 137 600 569
  | 1 => .cut 153 708 596
  | 2 => .cut 86 578 487
  | 3 => .cut 90 585 494
  | 4 => .cut 162 851 616
  | 5 => .cut 87 506 489
  | 6 => .cut 98 529 507
  | 7 => .cut 137 935 569
  | 8 => .cut 123 708 546
  | 9 => .cut 130 585 558
  | _ => default

def nodesPart1024 : ℕ → Node
  | 0 => .dual [(182,1),(190,1)]
  | 1 => .cut 191 1024 849
  | 2 => .cut 182 684 1025
  | 3 => .cut 152 1026 594
  | 4 => .cut 187 1027 691
  | 5 => .cut 87 637 489
  | 6 => .cut 143 498 579
  | 7 => .cut 98 600 507
  | 8 => .cut 172 488 645
  | 9 => .dual [(108,1),(205,1)]
  | _ => default

def nodesPart1034 : ℕ → Node
  | 0 => .cut 106 950 517
  | 1 => .cut 208 1033 1034
  | 2 => .cut 108 648 1035
  | 3 => .cut 110 1036 525
  | 4 => .cut 90 1037 494
  | 5 => .cut 113 663 530
  | 6 => .cut 93 1039 499
  | 7 => .cut 162 603 616
  | 8 => .dual [(104,1),(183,1)]
  | 9 => .cut 186 1042 688
  | _ => default

def nodesPart1044 : ℕ → Node
  | 0 => .cut 107 1043 519
  | 1 => .cut 104 515 1044
  | 2 => .cut 109 1045 523
  | 3 => .cut 127 1046 553
  | 4 => .cut 107 722 519
  | 5 => .cut 104 515 1048
  | 6 => .cut 109 1049 523
  | 7 => .cut 87 1050 489
  | 8 => .cut 98 935 507
  | _ => default

def nodesPart1053 : ℕ → Node
  | 0 => .cut 172 552 645
  | 1 => .dual [(108,1),(209,1)]
  | 2 => .dual [(71,23),(211,1)]
  | 3 => .dual [(212,1),(65,23)]
  | 4 => .cut 212 1055 1056
  | 5 => .cut 210 1054 1057
  | 6 => .cut 106 1058 517
  | 7 => .cut 108 648 1059
  | 8 => .cut 110 1060 525
  | 9 => .cut 130 1061 558
  | _ => default

def nodesPart1063 : ℕ → Node
  | 0 => .cut 165 679 632
  | 1 => .cut 187 603 691
  | 2 => .cut 138 607 571
  | 3 => .cut 143 610 579
  | 4 => .cut 127 656 553
  | 5 => .cut 90 568 494
  | 6 => .cut 137 1068 569
  | 7 => .cut 93 708 499
  | 8 => .cut 162 578 616
  | 9 => .cut 127 537 553
  | _ => default

def nodesPart1073 : ℕ → Node
  | 0 => .cut 130 570 558
  | 1 => .cut 165 708 632
  | 2 => .cut 187 578 691
  | 3 => .cut 138 585 571
  | 4 => .cut 143 851 579
  | 5 => .cut 87 656 489
  | 6 => .cut 153 498 596
  | 7 => .cut 208 974 950
  | 8 => .cut 90 1080 494
  | 9 => .cut 98 1081 507
  | _ => default

def nodesPart1083 : ℕ → Node
  | 0 => .cut 162 646 616
  | 1 => .cut 162 565 616
  | 2 => .dual [(104,1),(144,1)]
  | 3 => .cut 145 1085 582
  | 4 => .cut 107 1086 519
  | 5 => .cut 104 515 1087
  | 6 => .cut 109 1088 523
  | 7 => .cut 146 1089 584
  | 8 => .cut 87 537 489
  | _ => default

def nodesPart1092 : ℕ → Node
  | 0 => .cut 120 493 541
  | 1 => .dual [(46,23),(209,1)]
  | 2 => .cut 210 1093 1057
  | 3 => .cut 130 1094 558
  | 4 => .cut 98 1095 507
  | 5 => .cut 182 684 644
  | 6 => .cut 187 1097 691
  | 7 => .cut 172 1098 645
  | 8 => .cut 108 648 636
  | 9 => .cut 110 1100 525
  | _ => default

def nodesPart1102 : ℕ → Node
  | 0 => .cut 138 1101 571
  | 1 => .cut 113 575 530
  | 2 => .cut 143 603 579
  | 3 => .cut 147 607 586
  | 4 => .cut 153 610 596
  | 5 => .cut 127 488 553
  | 6 => .dual [(46,23),(213,1)]
  | 7 => .dual [(214,1),(4,529)]
  | 8 => .cut 214 1108 1109
  | _ => default

def nodesPart1111 : ℕ → Node
  | 0 => .dual [(73,23),(215,1)]
  | 1 => .dual [(216,1),(4,529)]
  | 2 => .cut 216 1111 1112
  | 3 => .dual [(217,1),(4,529)]
  | 4 => .cut 217 607 1114
  | 5 => .dual [(46,23),(218,1)]
  | 6 => .dual [(219,1),(183,1)]
  | 7 => .dual [(1,703),(220,2)]
  | 8 => .dual [(221,1),(71,23)]
  | 9 => .cut 221 1118 1119
  | _ => default

def nodesPart1121 : ℕ → Node
  | 0 => .cut 186 1117 1120
  | 1 => .cut 219 1116 1121
  | 2 => .dual [(222,1),(4,529)]
  | 3 => .cut 222 1122 1123
  | 4 => .cut 127 1124 553
  | 5 => .dual [(223,1),(4,529)]
  | 6 => .cut 223 565 1126
  | 7 => .dual [(46,23),(224,1)]
  | 8 => .dual [(225,1),(4,529)]
  | _ => default

def nodesPart1130 : ℕ → Node
  | 0 => .cut 225 1128 1129
  | 1 => .dual [(73,23),(226,1)]
  | 2 => .dual [(227,1),(4,529)]
  | 3 => .cut 227 1131 1132
  | 4 => .cut 152 1133 594
  | 5 => .dual [(46,23),(228,1)]
  | 6 => .dual [(229,1),(4,529)]
  | 7 => .cut 229 1135 1136
  | 8 => .dual [(73,23),(179,1)]
  | 9 => .dual [(180,1),(76,23)]
  | _ => default

def nodesPart1140 : ℕ → Node
  | 0 => .cut 180 1138 1139
  | 1 => .cut 113 1140 530
  | 2 => .dual [(230,1),(4,529)]
  | 3 => .cut 230 1141 1142
  | 4 => .dual [(46,23),(231,1)]
  | 5 => .dual [(232,1),(4,529)]
  | 6 => .cut 232 1144 1145
  | 7 => .dual [(46,23),(233,1)]
  | 8 => .dual [(234,1),(4,529)]
  | 9 => .cut 234 1147 1148
  | _ => default

def nodesPart1150 : ℕ → Node
  | 0 => .cut 137 1149 569
  | 1 => .dual [(145,1),(82,23)]
  | 2 => .cut 145 581 1151
  | 3 => .cut 146 1152 584
  | 4 => .dual [(235,1),(4,529)]
  | 5 => .cut 235 1153 1154
  | 6 => .dual [(46,23),(236,1)]
  | 7 => .dual [(237,1),(82,23)]
  | 8 => .cut 237 1156 1157
  | 9 => .cut 87 1158 489
  | _ => default

def nodesPart1160 : ℕ → Node
  | 0 => .dual [(73,23),(94,1)]
  | 1 => .cut 95 1160 502
  | 2 => .dual [(73,23),(238,1)]
  | 3 => .dual [(239,1),(76,23)]
  | 4 => .cut 239 1162 1163
  | 5 => .cut 172 1164 645
  | 6 => .dual [(240,1),(4,529)]
  | 7 => .cut 240 1165 1166
  | 8 => .dual [(46,23),(241,1)]
  | _ => default

def nodesPart1169 : ℕ → Node
  | 0 => .dual [(242,1),(4,529)]
  | 1 => .cut 242 1168 1169
  | 2 => .dual [(243,1),(4,529)]
  | 3 => .cut 243 545 1171
  | 4 => .cut 124 1172 548
  | 5 => .dual [(73,23),(131,1)]
  | 6 => .cut 132 1174 561
  | 7 => .dual [(244,1),(4,529)]
  | 8 => .cut 244 1175 1176
  | 9 => .dual [(73,23),(245,1)]
  | _ => default

def nodesPart1179 : ℕ → Node
  | 0 => .dual [(246,1),(4,529)]
  | 1 => .cut 246 1178 1179
  | 2 => .dual [(46,23),(247,1)]
  | 3 => .dual [(248,1),(4,529)]
  | 4 => .cut 248 1181 1182
  | 5 => .dual [(46,23),(249,1)]
  | 6 => .dual [(250,1),(82,23)]
  | 7 => .cut 250 1184 1185
  | 8 => .cut 223 1186 1126
  | 9 => .cut 113 1187 530
  | _ => default

def nodesPart1189 : ℕ → Node
  | 0 => .cut 137 1137 569
  | 1 => .dual [(46,132307),(1,1039330),(251,7513)]
  | 2 => .dual [(252,1),(4,529)]
  | 3 => .cut 252 1190 1191
  | 4 => .cut 146 1192 584
  | 5 => .dual [(46,23),(253,1)]
  | 6 => .cut 254 1194 722
  | 7 => .cut 230 1195 1142
  | 8 => .cut 87 1196 489
  | 9 => .dual [(46,23),(255,1)]
  | _ => default

def nodesPart1199 : ℕ → Node
  | 0 => .dual [(256,1),(4,529)]
  | 1 => .cut 256 1198 1199
  | 2 => .cut 235 610 1154
  | 3 => .dual [(73,23),(257,1)]
  | 4 => .dual [(258,1),(4,529)]
  | 5 => .cut 258 1202 1203
  | 6 => .dual [(73,23),(200,1)]
  | 7 => .cut 98 1205 507
  | 8 => .dual [(71,23),(259,1)]
  | _ => default

def nodesPart1208 : ℕ → Node
  | 0 => .dual [(260,1),(1,354)]
  | 1 => .cut 260 1207 1208
  | 2 => .cut 108 648 1209
  | 3 => .cut 110 1210 525
  | 4 => .cut 244 1211 1176
  | 5 => .dual [(46,23),(261,1)]
  | 6 => .dual [(262,1),(183,1)]
  | 7 => .cut 186 1214 688
  | 8 => .cut 262 1213 1215
  | 9 => .dual [(263,1),(71,23)]
  | _ => default

def nodesPart1218 : ℕ → Node
  | 0 => .cut 263 1216 1217
  | 1 => .dual [(264,1),(4,529)]
  | 2 => .cut 264 1218 1219
  | 3 => .cut 127 1220 553
  | 4 => .dual [(46,23),(265,1)]
  | 5 => .dual [(266,1),(91,1)]
  | 6 => .cut 266 1222 1223
  | 7 => .dual [(267,1),(268,23)]
  | 8 => .cut 267 1224 1225
  | 9 => .cut 92 1226 497
  | _ => default

def nodesPart1228 : ℕ → Node
  | 0 => .cut 217 1227 1114
  | 1 => .cut 172 1133 645
  | 2 => .cut 230 1175 1142
  | 3 => .cut 110 1158 525
  | 4 => .cut 240 1164 1166
  | 5 => .cut 127 1232 553
  | 6 => .cut 243 578 1171
  | 7 => .dual [(191,3166),(1,3078251),(203,8204)]
  | 8 => .cut 204 1235 848
  | 9 => .cut 191 713 1236
  | _ => default

def nodesPart1238 : ℕ → Node
  | 0 => .cut 152 1237 594
  | 1 => .cut 244 1238 1176
  | 2 => .dual [(136,16352),(73,510901),(4,14702259)]
  | 3 => .cut 136 566 1240
  | 4 => .cut 217 1241 1114
  | 5 => .cut 137 1242 569
  | 6 => .cut 219 1116 1152
  | 7 => .cut 222 1244 1123
  | 8 => .cut 146 1245 584
  | _ => default

def nodesPart1247 : ℕ → Node
  | 0 => .cut 87 1187 489
  | 1 => .dual [(108,1),(253,1)]
  | 2 => .dual [(73,29735),(4,505441),(269,704)]
  | 3 => .cut 106 1249 517
  | 4 => .cut 254 1248 1250
  | 5 => .cut 108 648 1251
  | 6 => .cut 110 1252 525
  | 7 => .cut 230 1253 1142
  | 8 => .cut 127 1200 553
  | 9 => .cut 235 578 1154
  | _ => default

def nodesPart1257 : ℕ → Node
  | 0 => .cut 152 1158 594
  | 1 => .cut 92 1204 497
  | 2 => .cut 137 1180 569
  | 3 => .cut 263 1152 1217
  | 4 => .cut 264 1260 1219
  | 5 => .cut 146 1261 584
  | 6 => .cut 87 1183 489
  | 7 => .cut 217 603 1114
  | 8 => .cut 222 610 1123
  | _ => default

def nodesPart1266 : ℕ → Node
  | 0 => .cut 113 1149 530
  | 1 => .cut 235 540 1154
  | 2 => .cut 137 1204 569
  | 3 => .cut 240 1153 1166
  | 4 => .cut 87 1170 489
  | 5 => .dual [(73,23),(170,1)]
  | 6 => .dual [(171,592),(46,19791),(4,584545)]
  | 7 => .cut 171 1271 1272
  | 8 => .cut 172 1273 645
  | 9 => .cut 244 1274 1176
  | _ => default

def nodesPart1276 : ℕ → Node
  | 0 => .cut 264 545 1219
  | 1 => .cut 124 1276 548
  | 2 => .cut 217 493 1114
  | 3 => .cut 108 648 1186
  | 4 => .cut 110 1279 525
  | 5 => .cut 223 1280 1126
  | 6 => .cut 127 1133 553
  | 7 => .cut 230 1238 1142
  | 8 => .cut 240 610 1166
  | _ => default

def nodesPart1285 : ℕ → Node
  | 0 => .dual [(73,23),(188,1)]
  | 1 => .dual [(189,1),(76,23)]
  | 2 => .cut 189 1285 1286
  | 3 => .cut 243 1287 1171
  | 4 => .cut 244 590 1176
  | 5 => .cut 217 565 1114
  | 6 => .cut 222 578 1123
  | 7 => .cut 152 1186 594
  | 8 => .cut 223 1292 1126
  | 9 => .cut 92 1130 497
  | _ => default

def nodesPart1295 : ℕ → Node
  | 0 => .cut 87 1149 489
  | 1 => .cut 172 1158 645
  | 2 => .cut 243 607 1171
  | 3 => .cut 186 730 1209
  | 4 => .cut 127 1298 553
  | 5 => .cut 244 1299 1176
  | 6 => .cut 264 578 1219
  | 7 => .cut 217 1141 1114
  | 8 => .cut 137 1130 569
  | 9 => .cut 146 1133 584
  | _ => default

def nodesPart1305 : ℕ → Node
  | 0 => .cut 87 1137 489
  | 1 => .cut 230 1274 1142
  | 2 => .cut 235 1287 1154
  | 3 => .dual [(266,592),(73,19791),(4,584545)]
  | 4 => .cut 266 1222 1308
  | 5 => .cut 217 1309 1114
  | 6 => .cut 87 1310 489
  | 7 => .cut 172 1187 645
  | 8 => .cut 124 1133 548
  | 9 => .cut 230 590 1142
  | _ => default

def nodesPart1315 : ℕ → Node
  | 0 => .cut 235 607 1154
  | 1 => .cut 127 1158 553
  | 2 => .cut 240 578 1166
  | 3 => .dual [(46,23),(270,1)]
  | 4 => .dual [(271,10642141575),(272,8601059203),(91,12319440343)]
  | 5 => .dual [(273,1),(268,23)]
  | 6 => .cut 273 1319 1320
  | 7 => .cut 271 1318 1321
  | 8 => .cut 267 1322 1225
  | _ => default

def nodesPart1324 : ℕ → Node
  | 0 => .cut 92 1323 497
  | 1 => .cut 243 1324 1171
  | 2 => .cut 113 1180 530
  | 3 => .cut 222 1287 1123
  | 4 => .dual [(186,1),(253,1)]
  | 5 => .dual [(1,362),(274,1)]
  | 6 => .dual [(275,1),(71,23)]
  | 7 => .cut 275 1329 1330
  | 8 => .cut 254 1328 1331
  | 9 => .cut 186 730 1332
  | _ => default

def nodesPart1334 : ℕ → Node
  | 0 => .cut 230 1333 1142
  | 1 => .cut 127 1334 553
  | 2 => .dual [(46,23),(276,1)]
  | 3 => .dual [(73,23),(277,1)]
  | 4 => .dual [(278,1),(279,1)]
  | 5 => .cut 278 1337 1338
  | 6 => .cut 280 1336 1339
  | 7 => .cut 267 1340 1225
  | 8 => .cut 92 1341 497
  | _ => default

def nodesPart1343 : ℕ → Node
  | 0 => .cut 235 1342 1154
  | 1 => .cut 113 1204 530
  | 2 => .cut 240 540 1166
  | 3 => .dual [(73,22561),(4,293595),(272,632)]
  | 4 => .cut 273 1346 1320
  | 5 => .cut 271 1318 1347
  | 6 => .cut 243 1348 1171
  | 7 => .cut 137 1349 569
  | 8 => .cut 244 1153 1176
  | 9 => .cut 87 1180 489
  | _ => default

def nodesPart1353 : ℕ → Node
  | 0 => .cut 127 1187 553
  | 1 => .cut 137 1241 569
  | 2 => .cut 235 1354 1154
  | 3 => .cut 146 1158 584
  | 4 => .cut 87 1204 489
  | 5 => .cut 243 603 1171
  | 6 => .cut 244 610 1176
  | 7 => .cut 264 1287 1219
  | 8 => .cut 108 648 1309
  | _ => default

def nodesPart1362 : ℕ → Node
  | 0 => .cut 110 1361 525
  | 1 => .cut 217 1362 1114
  | 2 => .cut 222 607 1123
  | 3 => .cut 137 1192 569
  | 4 => .cut 230 1153 1142
  | 5 => .cut 172 1149 645
  | 6 => .cut 235 603 1154
  | 7 => .cut 240 1287 1166
  | 8 => .cut 264 607 1219
  | 9 => .cut 217 1238 1114
  | _ => default

def nodesPart1372 : ℕ → Node
  | 0 => .dual [(219,1),(276,1)]
  | 1 => .cut 280 1372 1120
  | 2 => .cut 267 1373 1225
  | 3 => .cut 219 1116 1374
  | 4 => .cut 92 1375 497
  | 5 => .cut 222 1376 1123
  | 6 => .cut 113 1130 530
  | 7 => .cut 235 493 1154
  | 8 => .cut 110 1204 525
  | 9 => .cut 240 607 1166
  | _ => default

def nodesPart1382 : ℕ → Node
  | 0 => .cut 127 1170 553
  | 1 => .cut 244 578 1176
  | 2 => .dual [(262,1),(276,1)]
  | 3 => .cut 280 1384 301
  | 4 => .cut 262 1213 1385
  | 5 => .cut 267 1386 1225
  | 6 => .cut 263 1387 1217
  | 7 => .cut 264 1388 1219
  | 8 => .cut 92 1389 497
  | 9 => .cut 219 1116 1241
  | _ => default

def nodesPart1392 : ℕ → Node
  | 0 => .cut 222 1391 1123
  | 1 => .cut 137 1392 569
  | 2 => .cut 146 1187 584
  | 3 => .cut 87 1130 489
  | 4 => .cut 172 1137 645
  | 5 => .cut 230 610 1142
  | 6 => .cut 235 565 1154
  | 7 => .cut 152 1204 594
  | 8 => .cut 267 1164 1225
  | _ => default

def nodesPart1401 : ℕ → Node
  | 0 => .cut 92 1400 497
  | 1 => .cut 240 1401 1166
  | 2 => .cut 243 1140 1171
  | 3 => .cut 113 1403 530
  | 4 => .cut 244 540 1176
  | 5 => .dual [(136,1),(281,1)]
  | 6 => .cut 136 566 1406
  | 7 => .cut 263 1407 1217
  | 8 => .cut 264 1408 1219
  | 9 => .cut 137 1409 569
  | _ => default

def nodesPart1411 : ℕ → Node
  | 0 => .cut 172 1310 645
  | 1 => .cut 222 603 1123
  | 2 => .cut 223 610 1126
  | 3 => .cut 127 1149 553
  | 4 => .cut 137 1232 569
  | 5 => .cut 87 1349 489
  | 6 => .cut 244 1161 1176
  | 7 => .cut 172 1180 645
  | 8 => .cut 264 603 1219
  | _ => default

def nodesPart1420 : ℕ → Node
  | 0 => .cut 110 1130 525
  | 1 => .cut 127 1137 553
  | 2 => .cut 230 578 1142
  | 3 => .cut 235 1141 1154
  | 4 => .cut 244 1287 1176
  | 5 => .cut 127 1310 553
  | 6 => .cut 223 578 1126
  | 7 => .cut 152 1130 594
  | 8 => .cut 92 1133 497
  | 9 => .cut 113 1192 530
  | _ => default

def nodesPart1430 : ℕ → Node
  | 0 => .cut 230 540 1142
  | 1 => .cut 137 1200 569
  | 2 => .cut 146 1149 584
  | 3 => .dual [(278,16352),(46,510901),(4,14702259)]
  | 4 => .cut 278 1337 1433
  | 5 => .cut 235 1434 1154
  | 6 => .cut 87 1435 489
  | 7 => .cut 172 1204 645
  | 8 => .cut 240 603 1166
  | _ => default

def nodesPart1439 : ℕ → Node
  | 0 => .cut 219 1116 1140
  | 1 => .cut 222 1439 1123
  | 2 => .cut 113 1440 530
  | 3 => .cut 137 1133 569
  | 4 => .cut 146 1137 584
  | 5 => .cut 87 1192 489
  | 6 => .cut 235 1175 1154
  | 7 => .cut 240 493 1166
  | 8 => .dual [(108,1),(270,1)]
  | 9 => .cut 271 1447 1347
  | _ => default

def nodesPart1449 : ℕ → Node
  | 0 => .cut 108 648 1448
  | 1 => .cut 243 1449 1171
  | 2 => .cut 110 1450 525
  | 3 => .cut 244 607 1176
  | 4 => .cut 127 1180 553
  | 5 => .cut 217 1152 1114
  | 6 => .cut 146 1454 584
  | 7 => .cut 219 1116 722
  | 8 => .cut 222 1456 1123
  | 9 => .cut 87 1457 489
  | _ => default

def nodesPart1459 : ℕ → Node
  | 0 => .cut 172 1130 645
  | 1 => .cut 230 1287 1142
  | 2 => .cut 108 648 1434
  | 3 => .cut 110 1461 525
  | 4 => .cut 235 1462 1154
  | 5 => .cut 127 1204 553
  | 6 => .cut 240 565 1166
  | 7 => .dual [(271,1),(190,1)]
  | 8 => .dual [(271,3166),(1,2410225),(203,8204)]
  | 9 => .cut 204 1467 848
  | _ => default

def nodesPart1469 : ℕ → Node
  | 0 => .cut 191 1466 1468
  | 1 => .cut 271 1318 1469
  | 2 => .cut 152 1470 594
  | 3 => .cut 243 1471 1171
  | 4 => .cut 280 1336 1209
  | 5 => .cut 267 1473 1225
  | 6 => .cut 92 1474 497
  | 7 => .cut 244 1475 1176
  | 8 => .cut 263 1140 1217
  | _ => default

def nodesPart1478 : ℕ → Node
  | 0 => .cut 264 1477 1219
  | 1 => .cut 113 1478 530
  | 2 => .cut 110 1192 525
  | 3 => .cut 230 607 1142
  | 4 => .cut 235 1238 1154
  | 5 => .cut 92 1158 497
  | 6 => .cut 240 1141 1166
  | 7 => .cut 244 1354 1176
  | 8 => .cut 146 1180 584
  | 9 => .cut 262 1213 722
  | _ => default

def nodesPart1488 : ℕ → Node
  | 0 => .cut 263 1487 1217
  | 1 => .cut 264 1488 1219
  | 2 => .cut 87 1489 489
  | 3 => .cut 217 610 1114
  | 4 => .cut 223 1287 1126
  | 5 => .dual [(280,1),(253,1)]
  | 6 => .cut 254 1493 1331
  | 7 => .cut 280 1336 1494
  | 8 => .cut 267 1495 1225
  | 9 => .cut 92 1496 497
  | _ => default

def nodesPart1498 : ℕ → Node
  | 0 => .cut 230 1497 1142
  | 1 => .cut 137 1158 569
  | 2 => .cut 146 1204 584
  | 3 => .cut 87 1232 489
  | 4 => .cut 172 1349 645
  | 5 => .cut 244 603 1176
  | 6 => .dual [(108,1),(218,1)]
  | 7 => .cut 219 1504 1120
  | 8 => .cut 108 648 1505
  | 9 => .cut 222 1506 1123
  | _ => default

def nodesPart1508 : ℕ → Node
  | 0 => .cut 110 1507 525
  | 1 => .cut 223 607 1126
  | 2 => .cut 127 1130 553
  | 3 => .cut 87 1200 489
  | 4 => .cut 172 1434 645
  | 5 => .cut 235 1512 1154
  | 6 => .cut 124 1204 548
  | 7 => .cut 244 493 1176
  | 8 => .dual [(108,1),(261,1)]
  | _ => default

def nodesPart1517 : ℕ → Node
  | 0 => .cut 262 1516 1250
  | 1 => .cut 263 1517 1217
  | 2 => .cut 108 648 1518
  | 3 => .cut 264 1519 1219
  | 4 => .cut 110 1520 525
  | 5 => .cut 217 578 1114
  | 6 => .dual [(219,1),(190,1)]
  | 7 => .dual [(219,7557),(1,6887571),(203,19879)]
  | 8 => .cut 204 1524 848
  | 9 => .cut 191 1523 1525
  | _ => default

def nodesPart1527 : ℕ → Node
  | 0 => .cut 219 1116 1526
  | 1 => .cut 152 1527 594
  | 2 => .cut 222 1528 1123
  | 3 => .cut 267 1186 1225
  | 4 => .cut 92 1530 497
  | 5 => .cut 223 1531 1126
  | 6 => .cut 113 1133 530
  | 7 => .cut 230 1354 1142
  | 8 => .cut 108 648 1164
  | 9 => .cut 110 1535 525
  | _ => default

def nodesPart1537 : ℕ → Node
  | 0 => .cut 240 1536 1166
  | 1 => .cut 127 1349 553
  | 2 => .cut 244 565 1176
  | 3 => .cut 263 1237 1217
  | 4 => .cut 264 1540 1219
  | 5 => .cut 152 1541 594
  | 6 => .cut 217 540 1114
  | 7 => .cut 137 1187 569
  | 8 => .cut 146 1130 584
  | 9 => .cut 87 1133 489
  | _ => default

def nodesPart1547 : ℕ → Node
  | 0 => .cut 172 1192 645
  | 1 => .cut 230 603 1142
  | 2 => .cut 235 590 1154
  | 3 => .cut 244 1141 1176
  | 4 => .cut 219 1116 1273
  | 5 => .cut 222 1551 1123
  | 6 => .cut 172 1552 645
  | 7 => .cut 223 603 1126
  | 8 => .cut 124 1130 548
  | _ => default

def nodesPart1556 : ℕ → Node
  | 0 => .cut 230 493 1142
  | 1 => .cut 127 1435 553
  | 2 => .cut 152 1164 594
  | 3 => .cut 240 1558 1166
  | 4 => .dual [(171,1),(282,1)]
  | 5 => .cut 171 1271 1560
  | 6 => .cut 262 1213 1561
  | 7 => .cut 263 1562 1217
  | 8 => .cut 264 1563 1219
  | 9 => .cut 172 1564 645
  | _ => default

def nodesPart1566 : ℕ → Node
  | 0 => .cut 217 1287 1114
  | 1 => .cut 110 1133 525
  | 2 => .cut 127 1192 553
  | 3 => .cut 230 565 1142
  | 4 => .cut 113 1158 530
  | 5 => .cut 137 1170 569
  | 6 => .cut 243 1152 1171
  | 7 => .cut 146 1572 584
  | 8 => .cut 244 988 1176
  | _ => default

def nodesPart1575 : ℕ → Node
  | 0 => .cut 48 80 490
  | 1 => .cut 49 1575 83
  | 2 => .cut 50 1576 85
  | 3 => .cut 46 79 1577
  | 4 => .cut 5 1578 3
  | 5 => .cut 29 1579 44
  | 6 => .cut 48 80 495
  | 7 => .cut 49 1581 83
  | 8 => .cut 50 1582 85
  | 9 => .cut 46 79 1583
  | _ => default

def nodesPart1585 : ℕ → Node
  | 0 => .cut 5 1584 3
  | 1 => .cut 29 1585 44
  | 2 => .cut 48 80 500
  | 3 => .cut 49 1587 83
  | 4 => .cut 50 1588 85
  | 5 => .cut 46 79 1589
  | 6 => .cut 5 1590 3
  | 7 => .cut 29 1591 44
  | 8 => .cut 48 80 503
  | _ => default

def nodesPart1594 : ℕ → Node
  | 0 => .cut 49 1593 83
  | 1 => .cut 50 1594 85
  | 2 => .cut 46 79 1595
  | 3 => .cut 5 1596 3
  | 4 => .cut 29 1597 44
  | 5 => .cut 48 80 508
  | 6 => .cut 49 1599 83
  | 7 => .cut 50 1600 85
  | 8 => .cut 46 79 1601
  | 9 => .cut 5 1602 3
  | _ => default

def nodesPart1604 : ℕ → Node
  | 0 => .cut 29 1603 44
  | 1 => .cut 48 80 511
  | 2 => .cut 49 1605 83
  | 3 => .cut 50 1606 85
  | 4 => .cut 46 79 1607
  | 5 => .cut 5 1608 3
  | 6 => .cut 29 1609 44
  | 7 => .cut 48 80 514
  | 8 => .cut 49 1611 83
  | 9 => .cut 50 1612 85
  | _ => default

def nodesPart1614 : ℕ → Node
  | 0 => .cut 46 79 1613
  | 1 => .cut 5 1614 3
  | 2 => .cut 29 1615 44
  | 3 => .cut 48 80 526
  | 4 => .cut 49 1617 83
  | 5 => .cut 50 1618 85
  | 6 => .cut 46 79 1619
  | 7 => .cut 5 1620 3
  | 8 => .cut 29 1621 44
  | 9 => .cut 48 80 531
  | _ => default

def nodesPart1624 : ℕ → Node
  | 0 => .cut 49 1623 83
  | 1 => .cut 50 1624 85
  | 2 => .cut 46 79 1625
  | 3 => .cut 5 1626 3
  | 4 => .cut 29 1627 44
  | 5 => .cut 48 80 534
  | 6 => .cut 49 1629 83
  | 7 => .cut 50 1630 85
  | 8 => .cut 46 79 1631
  | _ => default

def nodesPart1633 : ℕ → Node
  | 0 => .cut 5 1632 3
  | 1 => .cut 29 1633 44
  | 2 => .cut 48 80 537
  | 3 => .cut 49 1635 83
  | 4 => .cut 50 1636 85
  | 5 => .cut 46 79 1637
  | 6 => .cut 5 1638 3
  | 7 => .cut 29 1639 44
  | 8 => .cut 48 80 542
  | 9 => .cut 49 1641 83
  | _ => default

def nodesPart1643 : ℕ → Node
  | 0 => .cut 50 1642 85
  | 1 => .cut 46 79 1643
  | 2 => .cut 5 1644 3
  | 3 => .cut 29 1645 44
  | 4 => .cut 48 80 549
  | 5 => .cut 49 1647 83
  | 6 => .cut 50 1648 85
  | 7 => .cut 46 79 1649
  | 8 => .cut 5 1650 3
  | 9 => .cut 29 1651 44
  | _ => default

def nodesPart1653 : ℕ → Node
  | 0 => .cut 48 80 554
  | 1 => .cut 49 1653 83
  | 2 => .cut 50 1654 85
  | 3 => .cut 46 79 1655
  | 4 => .cut 5 1656 3
  | 5 => .cut 29 1657 44
  | 6 => .cut 48 80 559
  | 7 => .cut 49 1659 83
  | 8 => .cut 50 1660 85
  | 9 => .cut 46 79 1661
  | _ => default

def nodesPart1663 : ℕ → Node
  | 0 => .cut 5 1662 3
  | 1 => .cut 29 1663 44
  | 2 => .cut 48 80 562
  | 3 => .cut 49 1665 83
  | 4 => .cut 50 1666 85
  | 5 => .cut 46 79 1667
  | 6 => .cut 5 1668 3
  | 7 => .cut 29 1669 44
  | 8 => .cut 48 80 565
  | _ => default

def nodesPart1672 : ℕ → Node
  | 0 => .cut 49 1671 83
  | 1 => .cut 50 1672 85
  | 2 => .cut 46 79 1673
  | 3 => .cut 5 1674 3
  | 4 => .cut 29 1675 44
  | 5 => .cut 48 80 572
  | 6 => .cut 49 1677 83
  | 7 => .cut 50 1678 85
  | 8 => .cut 46 79 1679
  | 9 => .cut 5 1680 3
  | _ => default

def nodesPart1682 : ℕ → Node
  | 0 => .cut 29 1681 44
  | 1 => .cut 48 80 575
  | 2 => .cut 49 1683 83
  | 3 => .cut 50 1684 85
  | 4 => .cut 46 79 1685
  | 5 => .cut 5 1686 3
  | 6 => .cut 29 1687 44
  | 7 => .cut 48 80 580
  | 8 => .cut 49 1689 83
  | 9 => .cut 50 1690 85
  | _ => default

def nodesPart1692 : ℕ → Node
  | 0 => .cut 46 79 1691
  | 1 => .cut 5 1692 3
  | 2 => .cut 29 1693 44
  | 3 => .cut 48 80 587
  | 4 => .cut 49 1695 83
  | 5 => .cut 50 1696 85
  | 6 => .cut 46 79 1697
  | 7 => .cut 5 1698 3
  | 8 => .cut 29 1699 44
  | 9 => .cut 48 80 590
  | _ => default

def nodesPart1702 : ℕ → Node
  | 0 => .cut 49 1701 83
  | 1 => .cut 50 1702 85
  | 2 => .cut 46 79 1703
  | 3 => .cut 5 1704 3
  | 4 => .cut 29 1705 44
  | 5 => .cut 48 80 597
  | 6 => .cut 49 1707 83
  | 7 => .cut 50 1708 85
  | 8 => .cut 46 79 1709
  | _ => default

def nodesPart1711 : ℕ → Node
  | 0 => .cut 5 1710 3
  | 1 => .cut 29 1711 44
  | 2 => .cut 48 80 600
  | 3 => .cut 49 1713 83
  | 4 => .cut 50 1714 85
  | 5 => .cut 46 79 1715
  | 6 => .cut 5 1716 3
  | 7 => .cut 29 1717 44
  | 8 => .cut 48 80 604
  | 9 => .cut 49 1719 83
  | _ => default

def nodesPart1721 : ℕ → Node
  | 0 => .cut 50 1720 85
  | 1 => .cut 46 79 1721
  | 2 => .cut 5 1722 3
  | 3 => .cut 29 1723 44
  | 4 => .cut 48 80 608
  | 5 => .cut 49 1725 83
  | 6 => .cut 50 1726 85
  | 7 => .cut 46 79 1727
  | 8 => .cut 5 1728 3
  | _ => default

def nodesPart1730 : ℕ → Node
  | 0 => .cut 29 1729 44
  | 1 => .cut 48 80 609
  | 2 => .cut 49 1731 83
  | 3 => .cut 50 1732 85
  | 4 => .cut 46 79 1733
  | 5 => .cut 5 1734 3
  | 6 => .cut 29 1735 44
  | 7 => .cut 48 80 611
  | 8 => .cut 49 1737 83
  | 9 => .cut 50 1738 85
  | _ => default

def nodesPart1740 : ℕ → Node
  | 0 => .cut 46 79 1739
  | 1 => .cut 5 1740 3
  | 2 => .cut 29 1741 44
  | 3 => .cut 48 80 617
  | 4 => .cut 49 1743 83
  | 5 => .cut 50 1744 85
  | 6 => .cut 46 79 1745
  | 7 => .cut 5 1746 3
  | 8 => .cut 29 1747 44
  | _ => default

def nodesPart1749 : ℕ → Node
  | 0 => .cut 48 80 557
  | 1 => .cut 49 1749 83
  | 2 => .cut 50 1750 85
  | 3 => .cut 46 79 1751
  | 4 => .cut 5 1752 3
  | 5 => .cut 29 1753 44
  | 6 => .cut 48 80 623
  | 7 => .cut 49 1755 83
  | 8 => .cut 50 1756 85
  | 9 => .cut 46 79 1757
  | _ => default

def nodesPart1759 : ℕ → Node
  | 0 => .cut 5 1758 3
  | 1 => .cut 29 1759 44
  | 2 => .cut 48 80 529
  | 3 => .cut 49 1761 83
  | 4 => .cut 50 1762 85
  | 5 => .cut 46 79 1763
  | 6 => .cut 5 1764 3
  | 7 => .cut 29 1765 44
  | 8 => .cut 48 80 624
  | 9 => .cut 49 1767 83
  | _ => default

def nodesPart1769 : ℕ → Node
  | 0 => .cut 50 1768 85
  | 1 => .cut 46 79 1769
  | 2 => .cut 5 1770 3
  | 3 => .cut 29 1771 44
  | 4 => .cut 48 80 629
  | 5 => .cut 49 1773 83
  | 6 => .cut 50 1774 85
  | 7 => .cut 46 79 1775
  | 8 => .cut 5 1776 3
  | 9 => .cut 29 1777 44
  | _ => default

def nodesPart1779 : ℕ → Node
  | 0 => .cut 48 80 630
  | 1 => .cut 49 1779 83
  | 2 => .cut 50 1780 85
  | 3 => .cut 46 79 1781
  | 4 => .cut 5 1782 3
  | 5 => .cut 29 1783 44
  | 6 => .cut 48 80 631
  | 7 => .cut 49 1785 83
  | 8 => .cut 50 1786 85
  | _ => default

def nodesPart1788 : ℕ → Node
  | 0 => .cut 46 79 1787
  | 1 => .cut 5 1788 3
  | 2 => .cut 29 1789 44
  | 3 => .cut 48 80 633
  | 4 => .cut 49 1791 83
  | 5 => .cut 50 1792 85
  | 6 => .cut 46 79 1793
  | 7 => .cut 5 1794 3
  | 8 => .cut 29 1795 44
  | 9 => .cut 48 80 638
  | _ => default

def nodesPart1798 : ℕ → Node
  | 0 => .cut 49 1797 83
  | 1 => .cut 50 1798 85
  | 2 => .cut 46 79 1799
  | 3 => .cut 5 1800 3
  | 4 => .cut 29 1801 44
  | 5 => .cut 48 80 641
  | 6 => .cut 49 1803 83
  | 7 => .cut 50 1804 85
  | 8 => .cut 46 79 1805
  | 9 => .cut 5 1806 3
  | _ => default

def nodesPart1808 : ℕ → Node
  | 0 => .cut 29 1807 44
  | 1 => .cut 48 80 647
  | 2 => .cut 49 1809 83
  | 3 => .cut 50 1810 85
  | 4 => .cut 46 79 1811
  | 5 => .cut 5 1812 3
  | 6 => .cut 29 1813 44
  | 7 => .cut 48 80 654
  | 8 => .cut 49 1815 83
  | 9 => .cut 50 1816 85
  | _ => default

def nodesPart1818 : ℕ → Node
  | 0 => .cut 46 79 1817
  | 1 => .cut 5 1818 3
  | 2 => .cut 29 1819 44
  | 3 => .cut 48 80 655
  | 4 => .cut 49 1821 83
  | 5 => .cut 50 1822 85
  | 6 => .cut 46 79 1823
  | 7 => .cut 5 1824 3
  | 8 => .cut 29 1825 44
  | _ => default

def nodesPart1827 : ℕ → Node
  | 0 => .cut 48 80 657
  | 1 => .cut 49 1827 83
  | 2 => .cut 50 1828 85
  | 3 => .cut 46 79 1829
  | 4 => .cut 5 1830 3
  | 5 => .cut 29 1831 44
  | 6 => .cut 48 80 658
  | 7 => .cut 49 1833 83
  | 8 => .cut 50 1834 85
  | 9 => .cut 46 79 1835
  | _ => default

def nodesPart1837 : ℕ → Node
  | 0 => .cut 5 1836 3
  | 1 => .cut 29 1837 44
  | 2 => .cut 48 80 659
  | 3 => .cut 49 1839 83
  | 4 => .cut 50 1840 85
  | 5 => .cut 46 79 1841
  | 6 => .cut 5 1842 3
  | 7 => .cut 29 1843 44
  | 8 => .cut 48 80 660
  | 9 => .cut 49 1845 83
  | _ => default

def nodesPart1847 : ℕ → Node
  | 0 => .cut 50 1846 85
  | 1 => .cut 46 79 1847
  | 2 => .cut 5 1848 3
  | 3 => .cut 29 1849 44
  | 4 => .cut 48 80 665
  | 5 => .cut 49 1851 83
  | 6 => .cut 50 1852 85
  | 7 => .cut 46 79 1853
  | 8 => .cut 5 1854 3
  | 9 => .cut 29 1855 44
  | _ => default

def nodesPart1857 : ℕ → Node
  | 0 => .cut 48 80 667
  | 1 => .cut 49 1857 83
  | 2 => .cut 50 1858 85
  | 3 => .cut 46 79 1859
  | 4 => .cut 5 1860 3
  | 5 => .cut 29 1861 44
  | 6 => .cut 48 80 506
  | 7 => .cut 49 1863 83
  | 8 => .cut 50 1864 85
  | _ => default

def nodesPart1866 : ℕ → Node
  | 0 => .cut 46 79 1865
  | 1 => .cut 5 1866 3
  | 2 => .cut 29 1867 44
  | 3 => .cut 48 80 674
  | 4 => .cut 49 1869 83
  | 5 => .cut 50 1870 85
  | 6 => .cut 46 79 1871
  | 7 => .cut 5 1872 3
  | 8 => .cut 29 1873 44
  | 9 => .cut 48 80 675
  | _ => default

def nodesPart1876 : ℕ → Node
  | 0 => .cut 49 1875 83
  | 1 => .cut 50 1876 85
  | 2 => .cut 46 79 1877
  | 3 => .cut 5 1878 3
  | 4 => .cut 29 1879 44
  | 5 => .cut 48 80 680
  | 6 => .cut 49 1881 83
  | 7 => .cut 50 1882 85
  | 8 => .cut 46 79 1883
  | _ => default

def nodesPart1885 : ℕ → Node
  | 0 => .cut 5 1884 3
  | 1 => .cut 29 1885 44
  | 2 => .cut 48 80 681
  | 3 => .cut 49 1887 83
  | 4 => .cut 50 1888 85
  | 5 => .cut 46 79 1889
  | 6 => .cut 5 1890 3
  | 7 => .cut 29 1891 44
  | 8 => .cut 48 80 552
  | 9 => .cut 49 1893 83
  | _ => default

def nodesPart1895 : ℕ → Node
  | 0 => .cut 50 1894 85
  | 1 => .cut 46 79 1895
  | 2 => .cut 5 1896 3
  | 3 => .cut 29 1897 44
  | 4 => .cut 48 80 682
  | 5 => .cut 49 1899 83
  | 6 => .cut 50 1900 85
  | 7 => .cut 46 79 1901
  | 8 => .cut 5 1902 3
  | _ => default

def nodesPart1904 : ℕ → Node
  | 0 => .cut 29 1903 44
  | 1 => .cut 48 80 683
  | 2 => .cut 49 1905 83
  | 3 => .cut 50 1906 85
  | 4 => .cut 46 79 1907
  | 5 => .cut 5 1908 3
  | 6 => .cut 29 1909 44
  | 7 => .cut 48 80 693
  | 8 => .cut 49 1911 83
  | 9 => .cut 50 1912 85
  | _ => default

def nodesPart1914 : ℕ → Node
  | 0 => .cut 46 79 1913
  | 1 => .cut 5 1914 3
  | 2 => .cut 29 1915 44
  | 3 => .cut 48 80 694
  | 4 => .cut 49 1917 83
  | 5 => .cut 50 1918 85
  | 6 => .cut 46 79 1919
  | 7 => .cut 5 1920 3
  | 8 => .cut 29 1921 44
  | 9 => .cut 48 80 498
  | _ => default

def nodesPart1924 : ℕ → Node
  | 0 => .cut 49 1923 83
  | 1 => .cut 50 1924 85
  | 2 => .cut 46 79 1925
  | 3 => .cut 5 1926 3
  | 4 => .cut 29 1927 44
  | 5 => .cut 48 80 695
  | 6 => .cut 49 1929 83
  | 7 => .cut 50 1930 85
  | 8 => .cut 46 79 1931
  | 9 => .cut 5 1932 3
  | _ => default

def nodesPart1934 : ℕ → Node
  | 0 => .cut 29 1933 44
  | 1 => .cut 48 80 696
  | 2 => .cut 49 1935 83
  | 3 => .cut 50 1936 85
  | 4 => .cut 46 79 1937
  | 5 => .cut 5 1938 3
  | 6 => .cut 29 1939 44
  | 7 => .cut 48 80 698
  | 8 => .cut 49 1941 83
  | _ => default

def nodesPart1943 : ℕ → Node
  | 0 => .cut 50 1942 85
  | 1 => .cut 46 79 1943
  | 2 => .cut 5 1944 3
  | 3 => .cut 29 1945 44
  | 4 => .cut 48 80 700
  | 5 => .cut 49 1947 83
  | 6 => .cut 50 1948 85
  | 7 => .cut 46 79 1949
  | 8 => .cut 5 1950 3
  | 9 => .cut 29 1951 44
  | _ => default

def nodesPart1953 : ℕ → Node
  | 0 => .cut 48 80 701
  | 1 => .cut 49 1953 83
  | 2 => .cut 50 1954 85
  | 3 => .cut 46 79 1955
  | 4 => .cut 5 1956 3
  | 5 => .cut 29 1957 44
  | 6 => .cut 48 80 702
  | 7 => .cut 49 1959 83
  | 8 => .cut 50 1960 85
  | _ => default

def nodesPart1962 : ℕ → Node
  | 0 => .cut 46 79 1961
  | 1 => .cut 5 1962 3
  | 2 => .cut 29 1963 44
  | 3 => .cut 48 80 703
  | 4 => .cut 49 1965 83
  | 5 => .cut 50 1966 85
  | 6 => .cut 46 79 1967
  | 7 => .cut 5 1968 3
  | 8 => .cut 29 1969 44
  | 9 => .cut 48 80 704
  | _ => default

def nodesPart1972 : ℕ → Node
  | 0 => .cut 49 1971 83
  | 1 => .cut 50 1972 85
  | 2 => .cut 46 79 1973
  | 3 => .cut 5 1974 3
  | 4 => .cut 29 1975 44
  | 5 => .cut 48 80 705
  | 6 => .cut 49 1977 83
  | 7 => .cut 50 1978 85
  | 8 => .cut 46 79 1979
  | _ => default

def nodesPart1981 : ℕ → Node
  | 0 => .cut 5 1980 3
  | 1 => .cut 29 1981 44
  | 2 => .cut 48 80 709
  | 3 => .cut 49 1983 83
  | 4 => .cut 50 1984 85
  | 5 => .cut 46 79 1985
  | 6 => .cut 5 1986 3
  | 7 => .cut 29 1987 44
  | 8 => .cut 48 80 710
  | 9 => .cut 49 1989 83
  | _ => default

def nodesPart1991 : ℕ → Node
  | 0 => .cut 50 1990 85
  | 1 => .cut 46 79 1991
  | 2 => .cut 5 1992 3
  | 3 => .cut 29 1993 44
  | 4 => .cut 48 80 711
  | 5 => .cut 49 1995 83
  | 6 => .cut 50 1996 85
  | 7 => .cut 46 79 1997
  | 8 => .cut 5 1998 3
  | 9 => .cut 29 1999 44
  | _ => default

def nodesPart2001 : ℕ → Node
  | 0 => .cut 48 80 712
  | 1 => .cut 49 2001 83
  | 2 => .cut 50 2002 85
  | 3 => .cut 46 79 2003
  | 4 => .cut 5 2004 3
  | 5 => .cut 29 2005 44
  | 6 => .cut 48 80 719
  | 7 => .cut 49 2007 83
  | 8 => .cut 50 2008 85
  | 9 => .cut 46 79 2009
  | _ => default

def nodesPart2011 : ℕ → Node
  | 0 => .cut 5 2010 3
  | 1 => .cut 29 2011 44
  | 2 => .cut 48 80 725
  | 3 => .cut 49 2013 83
  | 4 => .cut 50 2014 85
  | 5 => .cut 46 79 2015
  | 6 => .cut 5 2016 3
  | 7 => .cut 29 2017 44
  | 8 => .cut 48 80 726
  | _ => default

def nodesPart2020 : ℕ → Node
  | 0 => .cut 49 2019 83
  | 1 => .cut 50 2020 85
  | 2 => .cut 46 79 2021
  | 3 => .cut 5 2022 3
  | 4 => .cut 29 2023 44
  | 5 => .cut 48 80 727
  | 6 => .cut 49 2025 83
  | 7 => .cut 50 2026 85
  | 8 => .cut 46 79 2027
  | 9 => .cut 5 2028 3
  | _ => default

def nodesPart2030 : ℕ → Node
  | 0 => .cut 29 2029 44
  | 1 => .cut 48 80 728
  | 2 => .cut 49 2031 83
  | 3 => .cut 50 2032 85
  | 4 => .cut 46 79 2033
  | 5 => .cut 5 2034 3
  | 6 => .cut 29 2035 44
  | 7 => .cut 48 80 729
  | 8 => .cut 49 2037 83
  | _ => default

def nodesPart2039 : ℕ → Node
  | 0 => .cut 50 2038 85
  | 1 => .cut 46 79 2039
  | 2 => .cut 5 2040 3
  | 3 => .cut 29 2041 44
  | 4 => .cut 48 80 736
  | 5 => .cut 49 2043 83
  | 6 => .cut 50 2044 85
  | 7 => .cut 46 79 2045
  | 8 => .cut 5 2046 3
  | 9 => .cut 29 2047 44
  | _ => default

def nodesPart2049 : ℕ → Node
  | 0 => .cut 48 80 737
  | 1 => .cut 49 2049 83
  | 2 => .cut 50 2050 85
  | 3 => .cut 46 79 2051
  | 4 => .cut 5 2052 3
  | 5 => .cut 29 2053 44
  | 6 => .cut 48 80 738
  | 7 => .cut 49 2055 83
  | 8 => .cut 50 2056 85
  | _ => default

def nodesPart2058 : ℕ → Node
  | 0 => .cut 46 79 2057
  | 1 => .cut 5 2058 3
  | 2 => .cut 29 2059 44
  | 3 => .cut 48 80 739
  | 4 => .cut 49 2061 83
  | 5 => .cut 50 2062 85
  | 6 => .cut 46 79 2063
  | 7 => .cut 5 2064 3
  | 8 => .cut 29 2065 44
  | 9 => .cut 48 80 740
  | _ => default

def nodesPart2068 : ℕ → Node
  | 0 => .cut 49 2067 83
  | 1 => .cut 50 2068 85
  | 2 => .cut 46 79 2069
  | 3 => .cut 5 2070 3
  | 4 => .cut 29 2071 44
  | 5 => .cut 48 80 741
  | 6 => .cut 49 2073 83
  | 7 => .cut 50 2074 85
  | 8 => .cut 46 79 2075
  | 9 => .cut 5 2076 3
  | _ => default

def nodesPart2078 : ℕ → Node
  | 0 => .cut 29 2077 44
  | 1 => .cut 48 80 493
  | 2 => .cut 49 2079 83
  | 3 => .cut 50 2080 85
  | 4 => .cut 46 79 2081
  | 5 => .cut 5 2082 3
  | 6 => .cut 29 2083 44
  | 7 => .cut 48 80 742
  | 8 => .cut 49 2085 83
  | 9 => .cut 50 2086 85
  | _ => default

def nodesPart2088 : ℕ → Node
  | 0 => .cut 46 79 2087
  | 1 => .cut 5 2088 3
  | 2 => .cut 29 2089 44
  | 3 => .cut 48 80 743
  | 4 => .cut 49 2091 83
  | 5 => .cut 50 2092 85
  | 6 => .cut 46 79 2093
  | 7 => .cut 5 2094 3
  | 8 => .cut 29 2095 44
  | _ => default

def nodesPart2097 : ℕ → Node
  | 0 => .cut 48 80 744
  | 1 => .cut 49 2097 83
  | 2 => .cut 50 2098 85
  | 3 => .cut 46 79 2099
  | 4 => .cut 5 2100 3
  | 5 => .cut 29 2101 44
  | 6 => .cut 48 80 745
  | 7 => .cut 49 2103 83
  | 8 => .cut 50 2104 85
  | 9 => .cut 46 79 2105
  | _ => default

def nodesPart2107 : ℕ → Node
  | 0 => .cut 5 2106 3
  | 1 => .cut 29 2107 44
  | 2 => .cut 48 80 746
  | 3 => .cut 49 2109 83
  | 4 => .cut 50 2110 85
  | 5 => .cut 46 79 2111
  | 6 => .cut 5 2112 3
  | 7 => .cut 29 2113 44
  | 8 => .cut 48 80 747
  | 9 => .cut 49 2115 83
  | _ => default

def nodesPart2117 : ℕ → Node
  | 0 => .cut 50 2116 85
  | 1 => .cut 46 79 2117
  | 2 => .cut 5 2118 3
  | 3 => .cut 29 2119 44
  | 4 => .cut 48 80 752
  | 5 => .cut 49 2121 83
  | 6 => .cut 50 2122 85
  | 7 => .cut 46 79 2123
  | 8 => .cut 5 2124 3
  | 9 => .cut 29 2125 44
  | _ => default

def nodesPart2127 : ℕ → Node
  | 0 => .cut 48 80 753
  | 1 => .cut 49 2127 83
  | 2 => .cut 50 2128 85
  | 3 => .cut 46 79 2129
  | 4 => .cut 5 2130 3
  | 5 => .cut 29 2131 44
  | 6 => .cut 48 80 754
  | 7 => .cut 49 2133 83
  | 8 => .cut 50 2134 85
  | _ => default

def nodesPart2136 : ℕ → Node
  | 0 => .cut 46 79 2135
  | 1 => .cut 5 2136 3
  | 2 => .cut 29 2137 44
  | 3 => .cut 48 80 756
  | 4 => .cut 49 2139 83
  | 5 => .cut 50 2140 85
  | 6 => .cut 46 79 2141
  | 7 => .cut 5 2142 3
  | 8 => .cut 29 2143 44
  | 9 => .cut 48 80 757
  | _ => default

def nodesPart2146 : ℕ → Node
  | 0 => .cut 49 2145 83
  | 1 => .cut 50 2146 85
  | 2 => .cut 46 79 2147
  | 3 => .cut 5 2148 3
  | 4 => .cut 29 2149 44
  | 5 => .cut 48 80 758
  | 6 => .cut 49 2151 83
  | 7 => .cut 50 2152 85
  | 8 => .cut 46 79 2153
  | 9 => .cut 5 2154 3
  | _ => default

def nodesPart2156 : ℕ → Node
  | 0 => .cut 29 2155 44
  | 1 => .cut 48 80 760
  | 2 => .cut 49 2157 83
  | 3 => .cut 50 2158 85
  | 4 => .cut 46 79 2159
  | 5 => .cut 5 2160 3
  | 6 => .cut 29 2161 44
  | 7 => .cut 48 80 765
  | 8 => .cut 49 2163 83
  | 9 => .cut 50 2164 85
  | _ => default

def nodesPart2166 : ℕ → Node
  | 0 => .cut 46 79 2165
  | 1 => .cut 5 2166 3
  | 2 => .cut 29 2167 44
  | 3 => .cut 48 80 540
  | 4 => .cut 49 2169 83
  | 5 => .cut 50 2170 85
  | 6 => .cut 46 79 2171
  | 7 => .cut 5 2172 3
  | 8 => .cut 29 2173 44
  | _ => default

def nodesPart2175 : ℕ → Node
  | 0 => .cut 48 80 766
  | 1 => .cut 49 2175 83
  | 2 => .cut 50 2176 85
  | 3 => .cut 46 79 2177
  | 4 => .cut 5 2178 3
  | 5 => .cut 29 2179 44
  | 6 => .cut 48 80 767
  | 7 => .cut 49 2181 83
  | 8 => .cut 50 2182 85
  | 9 => .cut 46 79 2183
  | _ => default

def nodesPart2185 : ℕ → Node
  | 0 => .cut 5 2184 3
  | 1 => .cut 29 2185 44
  | 2 => .cut 48 80 768
  | 3 => .cut 49 2187 83
  | 4 => .cut 50 2188 85
  | 5 => .cut 46 79 2189
  | 6 => .cut 5 2190 3
  | 7 => .cut 29 2191 44
  | 8 => .cut 48 80 769
  | _ => default

def nodesPart2194 : ℕ → Node
  | 0 => .cut 49 2193 83
  | 1 => .cut 50 2194 85
  | 2 => .cut 46 79 2195
  | 3 => .cut 5 2196 3
  | 4 => .cut 29 2197 44
  | 5 => .cut 48 80 770
  | 6 => .cut 49 2199 83
  | 7 => .cut 50 2200 85
  | 8 => .cut 46 79 2201
  | 9 => .cut 5 2202 3
  | _ => default

def nodesPart2204 : ℕ → Node
  | 0 => .cut 29 2203 44
  | 1 => .cut 48 80 774
  | 2 => .cut 49 2205 83
  | 3 => .cut 50 2206 85
  | 4 => .cut 46 79 2207
  | 5 => .cut 5 2208 3
  | 6 => .cut 29 2209 44
  | 7 => .cut 48 80 783
  | 8 => .cut 49 2211 83
  | _ => default

def nodesPart2213 : ℕ → Node
  | 0 => .cut 50 2212 85
  | 1 => .cut 46 79 2213
  | 2 => .cut 5 2214 3
  | 3 => .cut 29 2215 44
  | 4 => .cut 48 80 784
  | 5 => .cut 49 2217 83
  | 6 => .cut 50 2218 85
  | 7 => .cut 46 79 2219
  | 8 => .cut 5 2220 3
  | 9 => .cut 29 2221 44
  | _ => default

def nodesPart2223 : ℕ → Node
  | 0 => .cut 48 80 603
  | 1 => .cut 49 2223 83
  | 2 => .cut 50 2224 85
  | 3 => .cut 46 79 2225
  | 4 => .cut 5 2226 3
  | 5 => .cut 29 2227 44
  | 6 => .cut 48 80 785
  | 7 => .cut 49 2229 83
  | 8 => .cut 50 2230 85
  | 9 => .cut 46 79 2231
  | _ => default

def nodesPart2233 : ℕ → Node
  | 0 => .cut 5 2232 3
  | 1 => .cut 29 2233 44
  | 2 => .cut 48 80 786
  | 3 => .cut 49 2235 83
  | 4 => .cut 50 2236 85
  | 5 => .cut 46 79 2237
  | 6 => .cut 5 2238 3
  | 7 => .cut 29 2239 44
  | 8 => .cut 48 80 787
  | 9 => .cut 49 2241 83
  | _ => default

def nodesPart2243 : ℕ → Node
  | 0 => .cut 50 2242 85
  | 1 => .cut 46 79 2243
  | 2 => .cut 5 2244 3
  | 3 => .cut 29 2245 44
  | 4 => .cut 48 80 788
  | 5 => .cut 49 2247 83
  | 6 => .cut 50 2248 85
  | 7 => .cut 46 79 2249
  | 8 => .cut 5 2250 3
  | _ => default

def nodesPart2252 : ℕ → Node
  | 0 => .cut 29 2251 44
  | 1 => .cut 48 80 789
  | 2 => .cut 49 2253 83
  | 3 => .cut 50 2254 85
  | 4 => .cut 46 79 2255
  | 5 => .cut 5 2256 3
  | 6 => .cut 29 2257 44
  | 7 => .cut 48 80 790
  | 8 => .cut 49 2259 83
  | 9 => .cut 50 2260 85
  | _ => default

def nodesPart2262 : ℕ → Node
  | 0 => .cut 46 79 2261
  | 1 => .cut 5 2262 3
  | 2 => .cut 29 2263 44
  | 3 => .cut 48 80 791
  | 4 => .cut 49 2265 83
  | 5 => .cut 50 2266 85
  | 6 => .cut 46 79 2267
  | 7 => .cut 5 2268 3
  | 8 => .cut 29 2269 44
  | 9 => .cut 48 80 792
  | _ => default

def nodesPart2272 : ℕ → Node
  | 0 => .cut 49 2271 83
  | 1 => .cut 50 2272 85
  | 2 => .cut 46 79 2273
  | 3 => .cut 5 2274 3
  | 4 => .cut 29 2275 44
  | 5 => .cut 48 80 793
  | 6 => .cut 49 2277 83
  | 7 => .cut 50 2278 85
  | 8 => .cut 46 79 2279
  | 9 => .cut 5 2280 3
  | _ => default

def nodesPart2282 : ℕ → Node
  | 0 => .cut 29 2281 44
  | 1 => .cut 48 80 794
  | 2 => .cut 49 2283 83
  | 3 => .cut 50 2284 85
  | 4 => .cut 46 79 2285
  | 5 => .cut 5 2286 3
  | 6 => .cut 29 2287 44
  | 7 => .cut 48 80 795
  | 8 => .cut 49 2289 83
  | _ => default

def nodesPart2291 : ℕ → Node
  | 0 => .cut 50 2290 85
  | 1 => .cut 46 79 2291
  | 2 => .cut 5 2292 3
  | 3 => .cut 29 2293 44
  | 4 => .cut 48 80 796
  | 5 => .cut 49 2295 83
  | 6 => .cut 50 2296 85
  | 7 => .cut 46 79 2297
  | 8 => .cut 5 2298 3
  | 9 => .cut 29 2299 44
  | _ => default

def nodesPart2301 : ℕ → Node
  | 0 => .cut 48 80 801
  | 1 => .cut 49 2301 83
  | 2 => .cut 50 2302 85
  | 3 => .cut 46 79 2303
  | 4 => .cut 5 2304 3
  | 5 => .cut 29 2305 44
  | 6 => .cut 48 80 802
  | 7 => .cut 49 2307 83
  | 8 => .cut 50 2308 85
  | 9 => .cut 46 79 2309
  | _ => default

def nodesPart2311 : ℕ → Node
  | 0 => .cut 5 2310 3
  | 1 => .cut 29 2311 44
  | 2 => .cut 48 80 803
  | 3 => .cut 49 2313 83
  | 4 => .cut 50 2314 85
  | 5 => .cut 46 79 2315
  | 6 => .cut 5 2316 3
  | 7 => .cut 29 2317 44
  | 8 => .cut 48 80 804
  | 9 => .cut 49 2319 83
  | _ => default

def nodesPart2321 : ℕ → Node
  | 0 => .cut 50 2320 85
  | 1 => .cut 46 79 2321
  | 2 => .cut 5 2322 3
  | 3 => .cut 29 2323 44
  | 4 => .cut 48 80 805
  | 5 => .cut 49 2325 83
  | 6 => .cut 50 2326 85
  | 7 => .cut 46 79 2327
  | 8 => .cut 5 2328 3
  | _ => default

def nodesPart2330 : ℕ → Node
  | 0 => .cut 29 2329 44
  | 1 => .cut 48 80 809
  | 2 => .cut 49 2331 83
  | 3 => .cut 50 2332 85
  | 4 => .cut 46 79 2333
  | 5 => .cut 5 2334 3
  | 6 => .cut 29 2335 44
  | 7 => .cut 48 80 814
  | 8 => .cut 49 2337 83
  | 9 => .cut 50 2338 85
  | _ => default

def nodesPart2340 : ℕ → Node
  | 0 => .cut 46 79 2339
  | 1 => .cut 5 2340 3
  | 2 => .cut 29 2341 44
  | 3 => .cut 48 80 815
  | 4 => .cut 49 2343 83
  | 5 => .cut 50 2344 85
  | 6 => .cut 46 79 2345
  | 7 => .cut 5 2346 3
  | 8 => .cut 29 2347 44
  | _ => default

def nodesPart2349 : ℕ → Node
  | 0 => .cut 48 80 816
  | 1 => .cut 49 2349 83
  | 2 => .cut 50 2350 85
  | 3 => .cut 46 79 2351
  | 4 => .cut 5 2352 3
  | 5 => .cut 29 2353 44
  | 6 => .cut 48 80 821
  | 7 => .cut 49 2355 83
  | 8 => .cut 50 2356 85
  | 9 => .cut 46 79 2357
  | _ => default

def nodesPart2359 : ℕ → Node
  | 0 => .cut 5 2358 3
  | 1 => .cut 29 2359 44
  | 2 => .cut 48 80 822
  | 3 => .cut 49 2361 83
  | 4 => .cut 50 2362 85
  | 5 => .cut 46 79 2363
  | 6 => .cut 5 2364 3
  | 7 => .cut 29 2365 44
  | 8 => .cut 48 80 823
  | _ => default

def nodesPart2368 : ℕ → Node
  | 0 => .cut 49 2367 83
  | 1 => .cut 50 2368 85
  | 2 => .cut 46 79 2369
  | 3 => .cut 5 2370 3
  | 4 => .cut 29 2371 44
  | 5 => .cut 48 80 827
  | 6 => .cut 49 2373 83
  | 7 => .cut 50 2374 85
  | 8 => .cut 46 79 2375
  | 9 => .cut 5 2376 3
  | _ => default

def nodesPart2378 : ℕ → Node
  | 0 => .cut 29 2377 44
  | 1 => .cut 48 80 828
  | 2 => .cut 49 2379 83
  | 3 => .cut 50 2380 85
  | 4 => .cut 46 79 2381
  | 5 => .cut 5 2382 3
  | 6 => .cut 29 2383 44
  | 7 => .cut 48 80 831
  | 8 => .cut 49 2385 83
  | 9 => .cut 50 2386 85
  | _ => default

def nodesPart2388 : ℕ → Node
  | 0 => .cut 46 79 2387
  | 1 => .cut 5 2388 3
  | 2 => .cut 29 2389 44
  | 3 => .cut 48 80 832
  | 4 => .cut 49 2391 83
  | 5 => .cut 50 2392 85
  | 6 => .cut 46 79 2393
  | 7 => .cut 5 2394 3
  | 8 => .cut 29 2395 44
  | 9 => .cut 48 80 833
  | _ => default

def nodesPart2398 : ℕ → Node
  | 0 => .cut 49 2397 83
  | 1 => .cut 50 2398 85
  | 2 => .cut 46 79 2399
  | 3 => .cut 5 2400 3
  | 4 => .cut 29 2401 44
  | 5 => .cut 48 80 834
  | 6 => .cut 49 2403 83
  | 7 => .cut 50 2404 85
  | 8 => .cut 46 79 2405
  | _ => default

def nodesPart2407 : ℕ → Node
  | 0 => .cut 5 2406 3
  | 1 => .cut 29 2407 44
  | 2 => .cut 48 80 835
  | 3 => .cut 49 2409 83
  | 4 => .cut 50 2410 85
  | 5 => .cut 46 79 2411
  | 6 => .cut 5 2412 3
  | 7 => .cut 29 2413 44
  | 8 => .cut 48 80 836
  | 9 => .cut 49 2415 83
  | _ => default

def nodesPart2417 : ℕ → Node
  | 0 => .cut 50 2416 85
  | 1 => .cut 46 79 2417
  | 2 => .cut 5 2418 3
  | 3 => .cut 29 2419 44
  | 4 => .cut 48 80 837
  | 5 => .cut 49 2421 83
  | 6 => .cut 50 2422 85
  | 7 => .cut 46 79 2423
  | 8 => .cut 5 2424 3
  | 9 => .cut 29 2425 44
  | _ => default

def nodesPart2427 : ℕ → Node
  | 0 => .cut 48 80 838
  | 1 => .cut 49 2427 83
  | 2 => .cut 50 2428 85
  | 3 => .cut 46 79 2429
  | 4 => .cut 5 2430 3
  | 5 => .cut 29 2431 44
  | 6 => .cut 48 80 839
  | 7 => .cut 49 2433 83
  | 8 => .cut 50 2434 85
  | 9 => .cut 46 79 2435
  | _ => default

def nodesPart2437 : ℕ → Node
  | 0 => .cut 5 2436 3
  | 1 => .cut 29 2437 44
  | 2 => .cut 48 80 840
  | 3 => .cut 49 2439 83
  | 4 => .cut 50 2440 85
  | 5 => .cut 46 79 2441
  | 6 => .cut 5 2442 3
  | 7 => .cut 29 2443 44
  | 8 => .cut 48 80 607
  | _ => default

def nodesPart2446 : ℕ → Node
  | 0 => .cut 49 2445 83
  | 1 => .cut 50 2446 85
  | 2 => .cut 46 79 2447
  | 3 => .cut 5 2448 3
  | 4 => .cut 29 2449 44
  | 5 => .cut 48 80 841
  | 6 => .cut 49 2451 83
  | 7 => .cut 50 2452 85
  | 8 => .cut 46 79 2453
  | 9 => .cut 5 2454 3
  | _ => default

def nodesPart2456 : ℕ → Node
  | 0 => .cut 29 2455 44
  | 1 => .cut 48 80 842
  | 2 => .cut 49 2457 83
  | 3 => .cut 50 2458 85
  | 4 => .cut 46 79 2459
  | 5 => .cut 5 2460 3
  | 6 => .cut 29 2461 44
  | 7 => .cut 48 80 843
  | 8 => .cut 49 2463 83
  | 9 => .cut 50 2464 85
  | _ => default

def nodesPart2466 : ℕ → Node
  | 0 => .cut 46 79 2465
  | 1 => .cut 5 2466 3
  | 2 => .cut 29 2467 44
  | 3 => .cut 48 80 844
  | 4 => .cut 49 2469 83
  | 5 => .cut 50 2470 85
  | 6 => .cut 46 79 2471
  | 7 => .cut 5 2472 3
  | 8 => .cut 29 2473 44
  | 9 => .cut 48 80 845
  | _ => default

def nodesPart2476 : ℕ → Node
  | 0 => .cut 49 2475 83
  | 1 => .cut 50 2476 85
  | 2 => .cut 46 79 2477
  | 3 => .cut 5 2478 3
  | 4 => .cut 29 2479 44
  | 5 => .cut 48 80 846
  | 6 => .cut 49 2481 83
  | 7 => .cut 50 2482 85
  | 8 => .cut 46 79 2483
  | _ => default

def nodesPart2485 : ℕ → Node
  | 0 => .cut 5 2484 3
  | 1 => .cut 29 2485 44
  | 2 => .cut 48 80 852
  | 3 => .cut 49 2487 83
  | 4 => .cut 50 2488 85
  | 5 => .cut 46 79 2489
  | 6 => .cut 5 2490 3
  | 7 => .cut 29 2491 44
  | 8 => .cut 48 80 853
  | 9 => .cut 49 2493 83
  | _ => default

def nodesPart2495 : ℕ → Node
  | 0 => .cut 50 2494 85
  | 1 => .cut 46 79 2495
  | 2 => .cut 5 2496 3
  | 3 => .cut 29 2497 44
  | 4 => .cut 48 80 854
  | 5 => .cut 49 2499 83
  | 6 => .cut 50 2500 85
  | 7 => .cut 46 79 2501
  | 8 => .cut 5 2502 3
  | _ => default

def nodesPart2504 : ℕ → Node
  | 0 => .cut 29 2503 44
  | 1 => .cut 48 80 855
  | 2 => .cut 49 2505 83
  | 3 => .cut 50 2506 85
  | 4 => .cut 46 79 2507
  | 5 => .cut 5 2508 3
  | 6 => .cut 29 2509 44
  | 7 => .cut 48 80 856
  | 8 => .cut 49 2511 83
  | 9 => .cut 50 2512 85
  | _ => default

def nodesPart2514 : ℕ → Node
  | 0 => .cut 46 79 2513
  | 1 => .cut 5 2514 3
  | 2 => .cut 29 2515 44
  | 3 => .cut 48 80 857
  | 4 => .cut 49 2517 83
  | 5 => .cut 50 2518 85
  | 6 => .cut 46 79 2519
  | 7 => .cut 5 2520 3
  | 8 => .cut 29 2521 44
  | _ => default

def nodesPart2523 : ℕ → Node
  | 0 => .cut 48 80 858
  | 1 => .cut 49 2523 83
  | 2 => .cut 50 2524 85
  | 3 => .cut 46 79 2525
  | 4 => .cut 5 2526 3
  | 5 => .cut 29 2527 44
  | 6 => .cut 48 80 859
  | 7 => .cut 49 2529 83
  | 8 => .cut 50 2530 85
  | 9 => .cut 46 79 2531
  | _ => default

def nodesPart2533 : ℕ → Node
  | 0 => .cut 5 2532 3
  | 1 => .cut 29 2533 44
  | 2 => .cut 48 80 860
  | 3 => .cut 49 2535 83
  | 4 => .cut 50 2536 85
  | 5 => .cut 46 79 2537
  | 6 => .cut 5 2538 3
  | 7 => .cut 29 2539 44
  | 8 => .cut 48 80 861
  | 9 => .cut 49 2541 83
  | _ => default

def nodesPart2543 : ℕ → Node
  | 0 => .cut 50 2542 85
  | 1 => .cut 46 79 2543
  | 2 => .cut 5 2544 3
  | 3 => .cut 29 2545 44
  | 4 => .cut 48 80 862
  | 5 => .cut 49 2547 83
  | 6 => .cut 50 2548 85
  | 7 => .cut 46 79 2549
  | 8 => .cut 5 2550 3
  | 9 => .cut 29 2551 44
  | _ => default

def nodesPart2553 : ℕ → Node
  | 0 => .cut 48 80 864
  | 1 => .cut 49 2553 83
  | 2 => .cut 50 2554 85
  | 3 => .cut 46 79 2555
  | 4 => .cut 5 2556 3
  | 5 => .cut 29 2557 44
  | 6 => .cut 48 80 865
  | 7 => .cut 49 2559 83
  | 8 => .cut 50 2560 85
  | _ => default

def nodesPart2562 : ℕ → Node
  | 0 => .cut 46 79 2561
  | 1 => .cut 5 2562 3
  | 2 => .cut 29 2563 44
  | 3 => .cut 48 80 866
  | 4 => .cut 49 2565 83
  | 5 => .cut 50 2566 85
  | 6 => .cut 46 79 2567
  | 7 => .cut 5 2568 3
  | 8 => .cut 29 2569 44
  | 9 => .cut 48 80 867
  | _ => default

def nodesPart2572 : ℕ → Node
  | 0 => .cut 49 2571 83
  | 1 => .cut 50 2572 85
  | 2 => .cut 46 79 2573
  | 3 => .cut 5 2574 3
  | 4 => .cut 29 2575 44
  | 5 => .cut 48 80 868
  | 6 => .cut 49 2577 83
  | 7 => .cut 50 2578 85
  | 8 => .cut 46 79 2579
  | _ => default

def nodesPart2581 : ℕ → Node
  | 0 => .cut 5 2580 3
  | 1 => .cut 29 2581 44
  | 2 => .cut 48 80 869
  | 3 => .cut 49 2583 83
  | 4 => .cut 50 2584 85
  | 5 => .cut 46 79 2585
  | 6 => .cut 5 2586 3
  | 7 => .cut 29 2587 44
  | 8 => .cut 48 80 870
  | 9 => .cut 49 2589 83
  | _ => default

def nodesPart2591 : ℕ → Node
  | 0 => .cut 50 2590 85
  | 1 => .cut 46 79 2591
  | 2 => .cut 5 2592 3
  | 3 => .cut 29 2593 44
  | 4 => .cut 48 80 871
  | 5 => .cut 49 2595 83
  | 6 => .cut 50 2596 85
  | 7 => .cut 46 79 2597
  | 8 => .cut 5 2598 3
  | _ => default

def nodesPart2600 : ℕ → Node
  | 0 => .cut 29 2599 44
  | 1 => .cut 48 80 873
  | 2 => .cut 49 2601 83
  | 3 => .cut 50 2602 85
  | 4 => .cut 46 79 2603
  | 5 => .cut 5 2604 3
  | 6 => .cut 29 2605 44
  | 7 => .cut 48 80 878
  | 8 => .cut 49 2607 83
  | 9 => .cut 50 2608 85
  | _ => default

def nodesPart2610 : ℕ → Node
  | 0 => .cut 46 79 2609
  | 1 => .cut 5 2610 3
  | 2 => .cut 29 2611 44
  | 3 => .cut 48 80 879
  | 4 => .cut 49 2613 83
  | 5 => .cut 50 2614 85
  | 6 => .cut 46 79 2615
  | 7 => .cut 5 2616 3
  | 8 => .cut 29 2617 44
  | 9 => .cut 48 80 880
  | _ => default

def nodesPart2620 : ℕ → Node
  | 0 => .cut 49 2619 83
  | 1 => .cut 50 2620 85
  | 2 => .cut 46 79 2621
  | 3 => .cut 5 2622 3
  | 4 => .cut 29 2623 44
  | 5 => .cut 48 80 881
  | 6 => .cut 49 2625 83
  | 7 => .cut 50 2626 85
  | 8 => .cut 46 79 2627
  | 9 => .cut 5 2628 3
  | _ => default

def nodesPart2630 : ℕ → Node
  | 0 => .cut 29 2629 44
  | 1 => .cut 48 80 882
  | 2 => .cut 49 2631 83
  | 3 => .cut 50 2632 85
  | 4 => .cut 46 79 2633
  | 5 => .cut 5 2634 3
  | 6 => .cut 29 2635 44
  | 7 => .cut 48 80 883
  | 8 => .cut 49 2637 83
  | _ => default

def nodesPart2639 : ℕ → Node
  | 0 => .cut 50 2638 85
  | 1 => .cut 46 79 2639
  | 2 => .cut 5 2640 3
  | 3 => .cut 29 2641 44
  | 4 => .cut 48 80 884
  | 5 => .cut 49 2643 83
  | 6 => .cut 50 2644 85
  | 7 => .cut 46 79 2645
  | 8 => .cut 5 2646 3
  | 9 => .cut 29 2647 44
  | _ => default

def nodesPart2649 : ℕ → Node
  | 0 => .cut 48 80 488
  | 1 => .cut 49 2649 83
  | 2 => .cut 50 2650 85
  | 3 => .cut 46 79 2651
  | 4 => .cut 5 2652 3
  | 5 => .cut 29 2653 44
  | 6 => .cut 48 80 885
  | 7 => .cut 49 2655 83
  | 8 => .cut 50 2656 85
  | _ => default

def nodesPart2658 : ℕ → Node
  | 0 => .cut 46 79 2657
  | 1 => .cut 5 2658 3
  | 2 => .cut 29 2659 44
  | 3 => .cut 48 80 886
  | 4 => .cut 49 2661 83
  | 5 => .cut 50 2662 85
  | 6 => .cut 46 79 2663
  | 7 => .cut 5 2664 3
  | 8 => .cut 29 2665 44
  | 9 => .cut 48 80 891
  | _ => default

def nodesPart2668 : ℕ → Node
  | 0 => .cut 49 2667 83
  | 1 => .cut 50 2668 85
  | 2 => .cut 46 79 2669
  | 3 => .cut 5 2670 3
  | 4 => .cut 29 2671 44
  | 5 => .cut 48 80 892
  | 6 => .cut 49 2673 83
  | 7 => .cut 50 2674 85
  | 8 => .cut 46 79 2675
  | _ => default

def nodesPart2677 : ℕ → Node
  | 0 => .cut 5 2676 3
  | 1 => .cut 29 2677 44
  | 2 => .cut 48 80 610
  | 3 => .cut 49 2679 83
  | 4 => .cut 50 2680 85
  | 5 => .cut 46 79 2681
  | 6 => .cut 5 2682 3
  | 7 => .cut 29 2683 44
  | 8 => .cut 48 80 893
  | 9 => .cut 49 2685 83
  | _ => default

def nodesPart2687 : ℕ → Node
  | 0 => .cut 50 2686 85
  | 1 => .cut 46 79 2687
  | 2 => .cut 5 2688 3
  | 3 => .cut 29 2689 44
  | 4 => .cut 48 80 894
  | 5 => .cut 49 2691 83
  | 6 => .cut 50 2692 85
  | 7 => .cut 46 79 2693
  | 8 => .cut 5 2694 3
  | 9 => .cut 29 2695 44
  | _ => default

def nodesPart2697 : ℕ → Node
  | 0 => .cut 48 80 895
  | 1 => .cut 49 2697 83
  | 2 => .cut 50 2698 85
  | 3 => .cut 46 79 2699
  | 4 => .cut 5 2700 3
  | 5 => .cut 29 2701 44
  | 6 => .cut 48 80 896
  | 7 => .cut 49 2703 83
  | 8 => .cut 50 2704 85
  | 9 => .cut 46 79 2705
  | _ => default

def nodesPart2707 : ℕ → Node
  | 0 => .cut 5 2706 3
  | 1 => .cut 29 2707 44
  | 2 => .cut 48 80 898
  | 3 => .cut 49 2709 83
  | 4 => .cut 50 2710 85
  | 5 => .cut 46 79 2711
  | 6 => .cut 5 2712 3
  | 7 => .cut 29 2713 44
  | 8 => .cut 48 80 899
  | _ => default

def nodesPart2716 : ℕ → Node
  | 0 => .cut 49 2715 83
  | 1 => .cut 50 2716 85
  | 2 => .cut 46 79 2717
  | 3 => .cut 5 2718 3
  | 4 => .cut 29 2719 44
  | 5 => .cut 48 80 900
  | 6 => .cut 49 2721 83
  | 7 => .cut 50 2722 85
  | 8 => .cut 46 79 2723
  | 9 => .cut 5 2724 3
  | _ => default

def nodesPart2726 : ℕ → Node
  | 0 => .cut 29 2725 44
  | 1 => .cut 48 80 901
  | 2 => .cut 49 2727 83
  | 3 => .cut 50 2728 85
  | 4 => .cut 46 79 2729
  | 5 => .cut 5 2730 3
  | 6 => .cut 29 2731 44
  | 7 => .cut 48 80 902
  | 8 => .cut 49 2733 83
  | 9 => .cut 50 2734 85
  | _ => default

def nodesPart2736 : ℕ → Node
  | 0 => .cut 46 79 2735
  | 1 => .cut 5 2736 3
  | 2 => .cut 29 2737 44
  | 3 => .cut 48 80 903
  | 4 => .cut 49 2739 83
  | 5 => .cut 50 2740 85
  | 6 => .cut 46 79 2741
  | 7 => .cut 5 2742 3
  | 8 => .cut 29 2743 44
  | 9 => .cut 48 80 904
  | _ => default

def nodesPart2746 : ℕ → Node
  | 0 => .cut 49 2745 83
  | 1 => .cut 50 2746 85
  | 2 => .cut 46 79 2747
  | 3 => .cut 5 2748 3
  | 4 => .cut 29 2749 44
  | 5 => .cut 48 80 905
  | 6 => .cut 49 2751 83
  | 7 => .cut 50 2752 85
  | 8 => .cut 46 79 2753
  | _ => default

def nodesPart2755 : ℕ → Node
  | 0 => .cut 5 2754 3
  | 1 => .cut 29 2755 44
  | 2 => .cut 48 80 906
  | 3 => .cut 49 2757 83
  | 4 => .cut 50 2758 85
  | 5 => .cut 46 79 2759
  | 6 => .cut 5 2760 3
  | 7 => .cut 29 2761 44
  | 8 => .cut 48 80 907
  | 9 => .cut 49 2763 83
  | _ => default

def nodesPart2765 : ℕ → Node
  | 0 => .cut 50 2764 85
  | 1 => .cut 46 79 2765
  | 2 => .cut 5 2766 3
  | 3 => .cut 29 2767 44
  | 4 => .cut 48 80 913
  | 5 => .cut 49 2769 83
  | 6 => .cut 50 2770 85
  | 7 => .cut 46 79 2771
  | 8 => .cut 5 2772 3
  | 9 => .cut 29 2773 44
  | _ => default

def nodesPart2775 : ℕ → Node
  | 0 => .cut 48 80 914
  | 1 => .cut 49 2775 83
  | 2 => .cut 50 2776 85
  | 3 => .cut 46 79 2777
  | 4 => .cut 5 2778 3
  | 5 => .cut 29 2779 44
  | 6 => .cut 48 80 915
  | 7 => .cut 49 2781 83
  | 8 => .cut 50 2782 85
  | 9 => .cut 46 79 2783
  | _ => default

def nodesPart2785 : ℕ → Node
  | 0 => .cut 5 2784 3
  | 1 => .cut 29 2785 44
  | 2 => .cut 48 80 916
  | 3 => .cut 49 2787 83
  | 4 => .cut 50 2788 85
  | 5 => .cut 46 79 2789
  | 6 => .cut 5 2790 3
  | 7 => .cut 29 2791 44
  | 8 => .cut 48 80 921
  | _ => default

def nodesPart2794 : ℕ → Node
  | 0 => .cut 49 2793 83
  | 1 => .cut 50 2794 85
  | 2 => .cut 46 79 2795
  | 3 => .cut 5 2796 3
  | 4 => .cut 29 2797 44
  | 5 => .cut 48 80 926
  | 6 => .cut 49 2799 83
  | 7 => .cut 50 2800 85
  | 8 => .cut 46 79 2801
  | 9 => .cut 5 2802 3
  | _ => default

def nodesPart2804 : ℕ → Node
  | 0 => .cut 29 2803 44
  | 1 => .cut 48 80 927
  | 2 => .cut 49 2805 83
  | 3 => .cut 50 2806 85
  | 4 => .cut 46 79 2807
  | 5 => .cut 5 2808 3
  | 6 => .cut 29 2809 44
  | 7 => .cut 48 80 928
  | 8 => .cut 49 2811 83
  | _ => default

def nodesPart2813 : ℕ → Node
  | 0 => .cut 50 2812 85
  | 1 => .cut 46 79 2813
  | 2 => .cut 5 2814 3
  | 3 => .cut 29 2815 44
  | 4 => .cut 48 80 929
  | 5 => .cut 49 2817 83
  | 6 => .cut 50 2818 85
  | 7 => .cut 46 79 2819
  | 8 => .cut 5 2820 3
  | 9 => .cut 29 2821 44
  | _ => default

def nodesPart2823 : ℕ → Node
  | 0 => .cut 48 80 930
  | 1 => .cut 49 2823 83
  | 2 => .cut 50 2824 85
  | 3 => .cut 46 79 2825
  | 4 => .cut 5 2826 3
  | 5 => .cut 29 2827 44
  | 6 => .cut 48 80 931
  | 7 => .cut 49 2829 83
  | 8 => .cut 50 2830 85
  | _ => default

def nodesPart2832 : ℕ → Node
  | 0 => .cut 46 79 2831
  | 1 => .cut 5 2832 3
  | 2 => .cut 29 2833 44
  | 3 => .cut 48 80 932
  | 4 => .cut 49 2835 83
  | 5 => .cut 50 2836 85
  | 6 => .cut 46 79 2837
  | 7 => .cut 5 2838 3
  | 8 => .cut 29 2839 44
  | 9 => .cut 48 80 933
  | _ => default

def nodesPart2842 : ℕ → Node
  | 0 => .cut 49 2841 83
  | 1 => .cut 50 2842 85
  | 2 => .cut 46 79 2843
  | 3 => .cut 5 2844 3
  | 4 => .cut 29 2845 44
  | 5 => .cut 48 80 934
  | 6 => .cut 49 2847 83
  | 7 => .cut 50 2848 85
  | 8 => .cut 46 79 2849
  | 9 => .cut 5 2850 3
  | _ => default

def nodesPart2852 : ℕ → Node
  | 0 => .cut 29 2851 44
  | 1 => .cut 48 80 936
  | 2 => .cut 49 2853 83
  | 3 => .cut 50 2854 85
  | 4 => .cut 46 79 2855
  | 5 => .cut 5 2856 3
  | 6 => .cut 29 2857 44
  | 7 => .cut 48 80 937
  | 8 => .cut 49 2859 83
  | 9 => .cut 50 2860 85
  | _ => default

def nodesPart2862 : ℕ → Node
  | 0 => .cut 46 79 2861
  | 1 => .cut 5 2862 3
  | 2 => .cut 29 2863 44
  | 3 => .cut 48 80 938
  | 4 => .cut 49 2865 83
  | 5 => .cut 50 2866 85
  | 6 => .cut 46 79 2867
  | 7 => .cut 5 2868 3
  | 8 => .cut 29 2869 44
  | _ => default

def nodesPart2871 : ℕ → Node
  | 0 => .cut 48 80 940
  | 1 => .cut 49 2871 83
  | 2 => .cut 50 2872 85
  | 3 => .cut 46 79 2873
  | 4 => .cut 5 2874 3
  | 5 => .cut 29 2875 44
  | 6 => .cut 48 80 941
  | 7 => .cut 49 2877 83
  | 8 => .cut 50 2878 85
  | 9 => .cut 46 79 2879
  | _ => default

def nodesPart2881 : ℕ → Node
  | 0 => .cut 5 2880 3
  | 1 => .cut 29 2881 44
  | 2 => .cut 48 80 942
  | 3 => .cut 49 2883 83
  | 4 => .cut 50 2884 85
  | 5 => .cut 46 79 2885
  | 6 => .cut 5 2886 3
  | 7 => .cut 29 2887 44
  | 8 => .cut 48 80 943
  | 9 => .cut 49 2889 83
  | _ => default

def nodesPart2891 : ℕ → Node
  | 0 => .cut 50 2890 85
  | 1 => .cut 46 79 2891
  | 2 => .cut 5 2892 3
  | 3 => .cut 29 2893 44
  | 4 => .cut 48 80 944
  | 5 => .cut 49 2895 83
  | 6 => .cut 50 2896 85
  | 7 => .cut 46 79 2897
  | 8 => .cut 5 2898 3
  | 9 => .cut 29 2899 44
  | _ => default

def nodesPart2901 : ℕ → Node
  | 0 => .cut 48 80 945
  | 1 => .cut 49 2901 83
  | 2 => .cut 50 2902 85
  | 3 => .cut 46 79 2903
  | 4 => .cut 5 2904 3
  | 5 => .cut 29 2905 44
  | 6 => .cut 48 80 946
  | 7 => .cut 49 2907 83
  | 8 => .cut 50 2908 85
  | _ => default

def nodesPart2910 : ℕ → Node
  | 0 => .cut 46 79 2909
  | 1 => .cut 5 2910 3
  | 2 => .cut 29 2911 44
  | 3 => .cut 48 80 954
  | 4 => .cut 49 2913 83
  | 5 => .cut 50 2914 85
  | 6 => .cut 46 79 2915
  | 7 => .cut 5 2916 3
  | 8 => .cut 29 2917 44
  | 9 => .cut 48 80 955
  | _ => default

def nodesPart2920 : ℕ → Node
  | 0 => .cut 49 2919 83
  | 1 => .cut 50 2920 85
  | 2 => .cut 46 79 2921
  | 3 => .cut 5 2922 3
  | 4 => .cut 29 2923 44
  | 5 => .cut 48 80 578
  | 6 => .cut 49 2925 83
  | 7 => .cut 50 2926 85
  | 8 => .cut 46 79 2927
  | 9 => .cut 5 2928 3
  | _ => default

def nodesPart2930 : ℕ → Node
  | 0 => .cut 29 2929 44
  | 1 => .cut 48 80 956
  | 2 => .cut 49 2931 83
  | 3 => .cut 50 2932 85
  | 4 => .cut 46 79 2933
  | 5 => .cut 5 2934 3
  | 6 => .cut 29 2935 44
  | 7 => .cut 48 80 957
  | 8 => .cut 49 2937 83
  | 9 => .cut 50 2938 85
  | _ => default

def nodesPart2940 : ℕ → Node
  | 0 => .cut 46 79 2939
  | 1 => .cut 5 2940 3
  | 2 => .cut 29 2941 44
  | 3 => .cut 48 80 958
  | 4 => .cut 49 2943 83
  | 5 => .cut 50 2944 85
  | 6 => .cut 46 79 2945
  | 7 => .cut 5 2946 3
  | 8 => .cut 29 2947 44
  | _ => default

def nodesPart2949 : ℕ → Node
  | 0 => .cut 48 80 962
  | 1 => .cut 49 2949 83
  | 2 => .cut 50 2950 85
  | 3 => .cut 46 79 2951
  | 4 => .cut 5 2952 3
  | 5 => .cut 29 2953 44
  | 6 => .cut 48 80 967
  | 7 => .cut 49 2955 83
  | 8 => .cut 50 2956 85
  | 9 => .cut 46 79 2957
  | _ => default

def nodesPart2959 : ℕ → Node
  | 0 => .cut 5 2958 3
  | 1 => .cut 29 2959 44
  | 2 => .cut 48 80 968
  | 3 => .cut 49 2961 83
  | 4 => .cut 50 2962 85
  | 5 => .cut 46 79 2963
  | 6 => .cut 5 2964 3
  | 7 => .cut 29 2965 44
  | 8 => .cut 48 80 969
  | _ => default

def nodesPart2968 : ℕ → Node
  | 0 => .cut 49 2967 83
  | 1 => .cut 50 2968 85
  | 2 => .cut 46 79 2969
  | 3 => .cut 5 2970 3
  | 4 => .cut 29 2971 44
  | 5 => .cut 48 80 970
  | 6 => .cut 49 2973 83
  | 7 => .cut 50 2974 85
  | 8 => .cut 46 79 2975
  | 9 => .cut 5 2976 3
  | _ => default

def nodesPart2978 : ℕ → Node
  | 0 => .cut 29 2977 44
  | 1 => .cut 48 80 971
  | 2 => .cut 49 2979 83
  | 3 => .cut 50 2980 85
  | 4 => .cut 46 79 2981
  | 5 => .cut 5 2982 3
  | 6 => .cut 29 2983 44
  | 7 => .cut 48 80 973
  | 8 => .cut 49 2985 83
  | _ => default

def nodesPart2987 : ℕ → Node
  | 0 => .cut 50 2986 85
  | 1 => .cut 46 79 2987
  | 2 => .cut 5 2988 3
  | 3 => .cut 29 2989 44
  | 4 => .cut 48 80 977
  | 5 => .cut 49 2991 83
  | 6 => .cut 50 2992 85
  | 7 => .cut 46 79 2993
  | 8 => .cut 5 2994 3
  | 9 => .cut 29 2995 44
  | _ => default

def nodesPart2997 : ℕ → Node
  | 0 => .cut 48 80 978
  | 1 => .cut 49 2997 83
  | 2 => .cut 50 2998 85
  | 3 => .cut 46 79 2999
  | 4 => .cut 5 3000 3
  | 5 => .cut 29 3001 44
  | 6 => .cut 48 80 979
  | 7 => .cut 49 3003 83
  | 8 => .cut 50 3004 85
  | 9 => .cut 46 79 3005
  | _ => default

def nodesPart3007 : ℕ → Node
  | 0 => .cut 5 3006 3
  | 1 => .cut 29 3007 44
  | 2 => .cut 48 80 980
  | 3 => .cut 49 3009 83
  | 4 => .cut 50 3010 85
  | 5 => .cut 46 79 3011
  | 6 => .cut 5 3012 3
  | 7 => .cut 29 3013 44
  | 8 => .cut 48 80 984
  | 9 => .cut 49 3015 83
  | _ => default

def nodesPart3017 : ℕ → Node
  | 0 => .cut 50 3016 85
  | 1 => .cut 46 79 3017
  | 2 => .cut 5 3018 3
  | 3 => .cut 29 3019 44
  | 4 => .cut 48 80 985
  | 5 => .cut 49 3021 83
  | 6 => .cut 50 3022 85
  | 7 => .cut 46 79 3023
  | 8 => .cut 5 3024 3
  | _ => default

def nodesPart3026 : ℕ → Node
  | 0 => .cut 29 3025 44
  | 1 => .cut 48 80 986
  | 2 => .cut 49 3027 83
  | 3 => .cut 50 3028 85
  | 4 => .cut 46 79 3029
  | 5 => .cut 5 3030 3
  | 6 => .cut 29 3031 44
  | 7 => .cut 48 80 987
  | 8 => .cut 49 3033 83
  | 9 => .cut 50 3034 85
  | _ => default

def nodesPart3036 : ℕ → Node
  | 0 => .cut 46 79 3035
  | 1 => .cut 5 3036 3
  | 2 => .cut 29 3037 44
  | 3 => .cut 48 80 989
  | 4 => .cut 49 3039 83
  | 5 => .cut 50 3040 85
  | 6 => .cut 46 79 3041
  | 7 => .cut 5 3042 3
  | 8 => .cut 29 3043 44
  | 9 => .cut 48 80 990
  | _ => default

def nodesPart3046 : ℕ → Node
  | 0 => .cut 49 3045 83
  | 1 => .cut 50 3046 85
  | 2 => .cut 46 79 3047
  | 3 => .cut 5 3048 3
  | 4 => .cut 29 3049 44
  | 5 => .cut 48 80 991
  | 6 => .cut 49 3051 83
  | 7 => .cut 50 3052 85
  | 8 => .cut 46 79 3053
  | 9 => .cut 5 3054 3
  | _ => default

def nodesPart3056 : ℕ → Node
  | 0 => .cut 29 3055 44
  | 1 => .cut 48 80 992
  | 2 => .cut 49 3057 83
  | 3 => .cut 50 3058 85
  | 4 => .cut 46 79 3059
  | 5 => .cut 5 3060 3
  | 6 => .cut 29 3061 44
  | 7 => .cut 48 80 993
  | 8 => .cut 49 3063 83
  | _ => default

def nodesPart3065 : ℕ → Node
  | 0 => .cut 50 3064 85
  | 1 => .cut 46 79 3065
  | 2 => .cut 5 3066 3
  | 3 => .cut 29 3067 44
  | 4 => .cut 48 80 995
  | 5 => .cut 49 3069 83
  | 6 => .cut 50 3070 85
  | 7 => .cut 46 79 3071
  | 8 => .cut 5 3072 3
  | 9 => .cut 29 3073 44
  | _ => default

def nodesPart3075 : ℕ → Node
  | 0 => .cut 48 80 996
  | 1 => .cut 49 3075 83
  | 2 => .cut 50 3076 85
  | 3 => .cut 46 79 3077
  | 4 => .cut 5 3078 3
  | 5 => .cut 29 3079 44
  | 6 => .cut 48 80 997
  | 7 => .cut 49 3081 83
  | 8 => .cut 50 3082 85
  | 9 => .cut 46 79 3083
  | _ => default

def nodesPart3085 : ℕ → Node
  | 0 => .cut 5 3084 3
  | 1 => .cut 29 3085 44
  | 2 => .cut 48 80 998
  | 3 => .cut 49 3087 83
  | 4 => .cut 50 3088 85
  | 5 => .cut 46 79 3089
  | 6 => .cut 5 3090 3
  | 7 => .cut 29 3091 44
  | 8 => .cut 48 80 999
  | 9 => .cut 49 3093 83
  | _ => default

def nodesPart3095 : ℕ → Node
  | 0 => .cut 50 3094 85
  | 1 => .cut 46 79 3095
  | 2 => .cut 5 3096 3
  | 3 => .cut 29 3097 44
  | 4 => .cut 48 80 1000
  | 5 => .cut 49 3099 83
  | 6 => .cut 50 3100 85
  | 7 => .cut 46 79 3101
  | 8 => .cut 5 3102 3
  | _ => default

def nodesPart3104 : ℕ → Node
  | 0 => .cut 29 3103 44
  | 1 => .cut 48 80 1001
  | 2 => .cut 49 3105 83
  | 3 => .cut 50 3106 85
  | 4 => .cut 46 79 3107
  | 5 => .cut 5 3108 3
  | 6 => .cut 29 3109 44
  | 7 => .cut 48 80 1004
  | 8 => .cut 49 3111 83
  | 9 => .cut 50 3112 85
  | _ => default

def nodesPart3114 : ℕ → Node
  | 0 => .cut 46 79 3113
  | 1 => .cut 5 3114 3
  | 2 => .cut 29 3115 44
  | 3 => .cut 48 80 1005
  | 4 => .cut 49 3117 83
  | 5 => .cut 50 3118 85
  | 6 => .cut 46 79 3119
  | 7 => .cut 5 3120 3
  | 8 => .cut 29 3121 44
  | _ => default

def nodesPart3123 : ℕ → Node
  | 0 => .cut 48 80 1006
  | 1 => .cut 49 3123 83
  | 2 => .cut 50 3124 85
  | 3 => .cut 46 79 3125
  | 4 => .cut 5 3126 3
  | 5 => .cut 29 3127 44
  | 6 => .cut 48 80 1007
  | 7 => .cut 49 3129 83
  | 8 => .cut 50 3130 85
  | 9 => .cut 46 79 3131
  | _ => default

def nodesPart3133 : ℕ → Node
  | 0 => .cut 5 3132 3
  | 1 => .cut 29 3133 44
  | 2 => .cut 48 80 1009
  | 3 => .cut 49 3135 83
  | 4 => .cut 50 3136 85
  | 5 => .cut 46 79 3137
  | 6 => .cut 5 3138 3
  | 7 => .cut 29 3139 44
  | 8 => .cut 48 80 1011
  | _ => default

def nodesPart3142 : ℕ → Node
  | 0 => .cut 49 3141 83
  | 1 => .cut 50 3142 85
  | 2 => .cut 46 79 3143
  | 3 => .cut 5 3144 3
  | 4 => .cut 29 3145 44
  | 5 => .cut 48 80 1012
  | 6 => .cut 49 3147 83
  | 7 => .cut 50 3148 85
  | 8 => .cut 46 79 3149
  | 9 => .cut 5 3150 3
  | _ => default

def nodesPart3152 : ℕ → Node
  | 0 => .cut 29 3151 44
  | 1 => .cut 48 80 1013
  | 2 => .cut 49 3153 83
  | 3 => .cut 50 3154 85
  | 4 => .cut 46 79 3155
  | 5 => .cut 5 3156 3
  | 6 => .cut 29 3157 44
  | 7 => .cut 48 80 1014
  | 8 => .cut 49 3159 83
  | 9 => .cut 50 3160 85
  | _ => default

def nodesPart3162 : ℕ → Node
  | 0 => .cut 46 79 3161
  | 1 => .cut 5 3162 3
  | 2 => .cut 29 3163 44
  | 3 => .cut 48 80 1015
  | 4 => .cut 49 3165 83
  | 5 => .cut 50 3166 85
  | 6 => .cut 46 79 3167
  | 7 => .cut 5 3168 3
  | 8 => .cut 29 3169 44
  | 9 => .cut 48 80 1016
  | _ => default

def nodesPart3172 : ℕ → Node
  | 0 => .cut 49 3171 83
  | 1 => .cut 50 3172 85
  | 2 => .cut 46 79 3173
  | 3 => .cut 5 3174 3
  | 4 => .cut 29 3175 44
  | 5 => .cut 48 80 1017
  | 6 => .cut 49 3177 83
  | 7 => .cut 50 3178 85
  | 8 => .cut 46 79 3179
  | _ => default

def nodesPart3181 : ℕ → Node
  | 0 => .cut 5 3180 3
  | 1 => .cut 29 3181 44
  | 2 => .cut 48 80 1018
  | 3 => .cut 49 3183 83
  | 4 => .cut 50 3184 85
  | 5 => .cut 46 79 3185
  | 6 => .cut 5 3186 3
  | 7 => .cut 29 3187 44
  | 8 => .cut 48 80 1019
  | 9 => .cut 49 3189 83
  | _ => default

def nodesPart3191 : ℕ → Node
  | 0 => .cut 50 3190 85
  | 1 => .cut 46 79 3191
  | 2 => .cut 5 3192 3
  | 3 => .cut 29 3193 44
  | 4 => .cut 48 80 1020
  | 5 => .cut 49 3195 83
  | 6 => .cut 50 3196 85
  | 7 => .cut 46 79 3197
  | 8 => .cut 5 3198 3
  | _ => default

def nodesPart3200 : ℕ → Node
  | 0 => .cut 29 3199 44
  | 1 => .cut 48 80 1021
  | 2 => .cut 49 3201 83
  | 3 => .cut 50 3202 85
  | 4 => .cut 46 79 3203
  | 5 => .cut 5 3204 3
  | 6 => .cut 29 3205 44
  | 7 => .cut 48 80 1022
  | 8 => .cut 49 3207 83
  | 9 => .cut 50 3208 85
  | _ => default

def nodesPart3210 : ℕ → Node
  | 0 => .cut 46 79 3209
  | 1 => .cut 5 3210 3
  | 2 => .cut 29 3211 44
  | 3 => .cut 48 80 1023
  | 4 => .cut 49 3213 83
  | 5 => .cut 50 3214 85
  | 6 => .cut 46 79 3215
  | 7 => .cut 5 3216 3
  | 8 => .cut 29 3217 44
  | _ => default

def nodesPart3219 : ℕ → Node
  | 0 => .cut 48 80 1028
  | 1 => .cut 49 3219 83
  | 2 => .cut 50 3220 85
  | 3 => .cut 46 79 3221
  | 4 => .cut 5 3222 3
  | 5 => .cut 29 3223 44
  | 6 => .cut 48 80 1029
  | 7 => .cut 49 3225 83
  | 8 => .cut 50 3226 85
  | 9 => .cut 46 79 3227
  | _ => default

def nodesPart3229 : ℕ → Node
  | 0 => .cut 5 3228 3
  | 1 => .cut 29 3229 44
  | 2 => .cut 48 80 1030
  | 3 => .cut 49 3231 83
  | 4 => .cut 50 3232 85
  | 5 => .cut 46 79 3233
  | 6 => .cut 5 3234 3
  | 7 => .cut 29 3235 44
  | 8 => .cut 48 80 1031
  | 9 => .cut 49 3237 83
  | _ => default

def nodesPart3239 : ℕ → Node
  | 0 => .cut 50 3238 85
  | 1 => .cut 46 79 3239
  | 2 => .cut 5 3240 3
  | 3 => .cut 29 3241 44
  | 4 => .cut 48 80 1032
  | 5 => .cut 49 3243 83
  | 6 => .cut 50 3244 85
  | 7 => .cut 46 79 3245
  | 8 => .cut 5 3246 3
  | 9 => .cut 29 3247 44
  | _ => default

def nodesPart3249 : ℕ → Node
  | 0 => .cut 48 80 1038
  | 1 => .cut 49 3249 83
  | 2 => .cut 50 3250 85
  | 3 => .cut 46 79 3251
  | 4 => .cut 5 3252 3
  | 5 => .cut 29 3253 44
  | 6 => .cut 48 80 1040
  | 7 => .cut 49 3255 83
  | 8 => .cut 50 3256 85
  | _ => default

def nodesPart3258 : ℕ → Node
  | 0 => .cut 46 79 3257
  | 1 => .cut 5 3258 3
  | 2 => .cut 29 3259 44
  | 3 => .cut 48 80 1041
  | 4 => .cut 49 3261 83
  | 5 => .cut 50 3262 85
  | 6 => .cut 46 79 3263
  | 7 => .cut 5 3264 3
  | 8 => .cut 29 3265 44
  | 9 => .cut 48 80 1047
  | _ => default

def nodesPart3268 : ℕ → Node
  | 0 => .cut 49 3267 83
  | 1 => .cut 50 3268 85
  | 2 => .cut 46 79 3269
  | 3 => .cut 5 3270 3
  | 4 => .cut 29 3271 44
  | 5 => .cut 48 80 1051
  | 6 => .cut 49 3273 83
  | 7 => .cut 50 3274 85
  | 8 => .cut 46 79 3275
  | _ => default

def nodesPart3277 : ℕ → Node
  | 0 => .cut 5 3276 3
  | 1 => .cut 29 3277 44
  | 2 => .cut 48 80 1052
  | 3 => .cut 49 3279 83
  | 4 => .cut 50 3280 85
  | 5 => .cut 46 79 3281
  | 6 => .cut 5 3282 3
  | 7 => .cut 29 3283 44
  | 8 => .cut 48 80 1053
  | 9 => .cut 49 3285 83
  | _ => default

def nodesPart3287 : ℕ → Node
  | 0 => .cut 50 3286 85
  | 1 => .cut 46 79 3287
  | 2 => .cut 5 3288 3
  | 3 => .cut 29 3289 44
  | 4 => .cut 48 80 1062
  | 5 => .cut 49 3291 83
  | 6 => .cut 50 3292 85
  | 7 => .cut 46 79 3293
  | 8 => .cut 5 3294 3
  | _ => default

def nodesPart3296 : ℕ → Node
  | 0 => .cut 29 3295 44
  | 1 => .cut 48 80 1063
  | 2 => .cut 49 3297 83
  | 3 => .cut 50 3298 85
  | 4 => .cut 46 79 3299
  | 5 => .cut 5 3300 3
  | 6 => .cut 29 3301 44
  | 7 => .cut 48 80 1064
  | 8 => .cut 49 3303 83
  | 9 => .cut 50 3304 85
  | _ => default

def nodesPart3306 : ℕ → Node
  | 0 => .cut 46 79 3305
  | 1 => .cut 5 3306 3
  | 2 => .cut 29 3307 44
  | 3 => .cut 48 80 1065
  | 4 => .cut 49 3309 83
  | 5 => .cut 50 3310 85
  | 6 => .cut 46 79 3311
  | 7 => .cut 5 3312 3
  | 8 => .cut 29 3313 44
  | 9 => .cut 48 80 1066
  | _ => default

def nodesPart3316 : ℕ → Node
  | 0 => .cut 49 3315 83
  | 1 => .cut 50 3316 85
  | 2 => .cut 46 79 3317
  | 3 => .cut 5 3318 3
  | 4 => .cut 29 3319 44
  | 5 => .cut 48 80 1067
  | 6 => .cut 49 3321 83
  | 7 => .cut 50 3322 85
  | 8 => .cut 46 79 3323
  | 9 => .cut 5 3324 3
  | _ => default

def nodesPart3326 : ℕ → Node
  | 0 => .cut 29 3325 44
  | 1 => .cut 48 80 1069
  | 2 => .cut 49 3327 83
  | 3 => .cut 50 3328 85
  | 4 => .cut 46 79 3329
  | 5 => .cut 5 3330 3
  | 6 => .cut 29 3331 44
  | 7 => .cut 48 80 1070
  | 8 => .cut 49 3333 83
  | _ => default

def nodesPart3335 : ℕ → Node
  | 0 => .cut 50 3334 85
  | 1 => .cut 46 79 3335
  | 2 => .cut 5 3336 3
  | 3 => .cut 29 3337 44
  | 4 => .cut 48 80 1071
  | 5 => .cut 49 3339 83
  | 6 => .cut 50 3340 85
  | 7 => .cut 46 79 3341
  | 8 => .cut 5 3342 3
  | 9 => .cut 29 3343 44
  | _ => default

def nodesPart3345 : ℕ → Node
  | 0 => .cut 48 80 1072
  | 1 => .cut 49 3345 83
  | 2 => .cut 50 3346 85
  | 3 => .cut 46 79 3347
  | 4 => .cut 5 3348 3
  | 5 => .cut 29 3349 44
  | 6 => .cut 48 80 1073
  | 7 => .cut 49 3351 83
  | 8 => .cut 50 3352 85
  | 9 => .cut 46 79 3353
  | _ => default

def nodesPart3355 : ℕ → Node
  | 0 => .cut 5 3354 3
  | 1 => .cut 29 3355 44
  | 2 => .cut 48 80 1074
  | 3 => .cut 49 3357 83
  | 4 => .cut 50 3358 85
  | 5 => .cut 46 79 3359
  | 6 => .cut 5 3360 3
  | 7 => .cut 29 3361 44
  | 8 => .cut 48 80 1075
  | 9 => .cut 49 3363 83
  | _ => default

def nodesPart3365 : ℕ → Node
  | 0 => .cut 50 3364 85
  | 1 => .cut 46 79 3365
  | 2 => .cut 5 3366 3
  | 3 => .cut 29 3367 44
  | 4 => .cut 48 80 1076
  | 5 => .cut 49 3369 83
  | 6 => .cut 50 3370 85
  | 7 => .cut 46 79 3371
  | 8 => .cut 5 3372 3
  | _ => default

def nodesPart3374 : ℕ → Node
  | 0 => .cut 29 3373 44
  | 1 => .cut 48 80 1077
  | 2 => .cut 49 3375 83
  | 3 => .cut 50 3376 85
  | 4 => .cut 46 79 3377
  | 5 => .cut 5 3378 3
  | 6 => .cut 29 3379 44
  | 7 => .cut 48 80 1078
  | 8 => .cut 49 3381 83
  | 9 => .cut 50 3382 85
  | _ => default

def nodesPart3384 : ℕ → Node
  | 0 => .cut 46 79 3383
  | 1 => .cut 5 3384 3
  | 2 => .cut 29 3385 44
  | 3 => .cut 48 80 1079
  | 4 => .cut 49 3387 83
  | 5 => .cut 50 3388 85
  | 6 => .cut 46 79 3389
  | 7 => .cut 5 3390 3
  | 8 => .cut 29 3391 44
  | 9 => .cut 48 80 1082
  | _ => default

def nodesPart3394 : ℕ → Node
  | 0 => .cut 49 3393 83
  | 1 => .cut 50 3394 85
  | 2 => .cut 46 79 3395
  | 3 => .cut 5 3396 3
  | 4 => .cut 29 3397 44
  | 5 => .cut 48 80 1083
  | 6 => .cut 49 3399 83
  | 7 => .cut 50 3400 85
  | 8 => .cut 46 79 3401
  | 9 => .cut 5 3402 3
  | _ => default

def nodesPart3404 : ℕ → Node
  | 0 => .cut 29 3403 44
  | 1 => .cut 48 80 1084
  | 2 => .cut 49 3405 83
  | 3 => .cut 50 3406 85
  | 4 => .cut 46 79 3407
  | 5 => .cut 5 3408 3
  | 6 => .cut 29 3409 44
  | 7 => .cut 48 80 1090
  | 8 => .cut 49 3411 83
  | _ => default

def nodesPart3413 : ℕ → Node
  | 0 => .cut 50 3412 85
  | 1 => .cut 46 79 3413
  | 2 => .cut 5 3414 3
  | 3 => .cut 29 3415 44
  | 4 => .cut 48 80 1091
  | 5 => .cut 49 3417 83
  | 6 => .cut 50 3418 85
  | 7 => .cut 46 79 3419
  | 8 => .cut 5 3420 3
  | 9 => .cut 29 3421 44
  | _ => default

def nodesPart3423 : ℕ → Node
  | 0 => .cut 48 80 1092
  | 1 => .cut 49 3423 83
  | 2 => .cut 50 3424 85
  | 3 => .cut 46 79 3425
  | 4 => .cut 5 3426 3
  | 5 => .cut 29 3427 44
  | 6 => .cut 48 80 1096
  | 7 => .cut 49 3429 83
  | 8 => .cut 50 3430 85
  | _ => default

def nodesPart3432 : ℕ → Node
  | 0 => .cut 46 79 3431
  | 1 => .cut 5 3432 3
  | 2 => .cut 29 3433 44
  | 3 => .cut 48 80 1099
  | 4 => .cut 49 3435 83
  | 5 => .cut 50 3436 85
  | 6 => .cut 46 79 3437
  | 7 => .cut 5 3438 3
  | 8 => .cut 29 3439 44
  | 9 => .cut 48 80 1102
  | _ => default

def nodesPart3442 : ℕ → Node
  | 0 => .cut 49 3441 83
  | 1 => .cut 50 3442 85
  | 2 => .cut 46 79 3443
  | 3 => .cut 5 3444 3
  | 4 => .cut 29 3445 44
  | 5 => .cut 48 80 1103
  | 6 => .cut 49 3447 83
  | 7 => .cut 50 3448 85
  | 8 => .cut 46 79 3449
  | _ => default

def nodesPart3451 : ℕ → Node
  | 0 => .cut 5 3450 3
  | 1 => .cut 29 3451 44
  | 2 => .cut 48 80 1104
  | 3 => .cut 49 3453 83
  | 4 => .cut 50 3454 85
  | 5 => .cut 46 79 3455
  | 6 => .cut 5 3456 3
  | 7 => .cut 29 3457 44
  | 8 => .cut 48 80 1105
  | 9 => .cut 49 3459 83
  | _ => default

def nodesPart3461 : ℕ → Node
  | 0 => .cut 50 3460 85
  | 1 => .cut 46 79 3461
  | 2 => .cut 5 3462 3
  | 3 => .cut 29 3463 44
  | 4 => .cut 48 80 1106
  | 5 => .cut 49 3465 83
  | 6 => .cut 50 3466 85
  | 7 => .cut 46 79 3467
  | 8 => .cut 5 3468 3
  | 9 => .cut 29 3469 44
  | _ => default

def nodesPart3471 : ℕ → Node
  | 0 => .cut 48 80 1107
  | 1 => .cut 49 3471 83
  | 2 => .cut 50 3472 85
  | 3 => .cut 46 79 3473
  | 4 => .cut 5 3474 3
  | 5 => .cut 29 3475 44
  | 6 => .cut 80 1110 302
  | 7 => .cut 50 3477 304
  | 8 => .cut 73 300 3478
  | 9 => .cut 46 79 3479
  | _ => default

def nodesPart3481 : ℕ → Node
  | 0 => .cut 5 3480 3
  | 1 => .cut 16 3481 22
  | 2 => .cut 80 1113 302
  | 3 => .cut 50 3483 304
  | 4 => .cut 73 300 3484
  | 5 => .cut 46 79 3485
  | 6 => .cut 5 3486 3
  | 7 => .cut 16 3487 22
  | 8 => .cut 80 1115 302
  | _ => default

def nodesPart3490 : ℕ → Node
  | 0 => .cut 50 3489 304
  | 1 => .cut 73 300 3490
  | 2 => .cut 46 79 3491
  | 3 => .cut 5 3492 3
  | 4 => .cut 16 3493 22
  | 5 => .cut 80 1125 302
  | 6 => .cut 50 3495 304
  | 7 => .cut 73 300 3496
  | 8 => .cut 46 79 3497
  | 9 => .cut 5 3498 3
  | _ => default

def nodesPart3500 : ℕ → Node
  | 0 => .cut 16 3499 22
  | 1 => .cut 80 1127 302
  | 2 => .cut 50 3501 304
  | 3 => .cut 73 300 3502
  | 4 => .cut 46 79 3503
  | 5 => .cut 5 3504 3
  | 6 => .cut 16 3505 22
  | 7 => .cut 80 1130 302
  | 8 => .cut 50 3507 304
  | 9 => .cut 73 300 3508
  | _ => default

def nodesPart3510 : ℕ → Node
  | 0 => .cut 46 79 3509
  | 1 => .cut 5 3510 3
  | 2 => .cut 16 3511 22
  | 3 => .cut 80 1134 302
  | 4 => .cut 50 3513 304
  | 5 => .cut 73 300 3514
  | 6 => .cut 46 79 3515
  | 7 => .cut 5 3516 3
  | 8 => .cut 16 3517 22
  | 9 => .cut 80 1137 302
  | _ => default

def nodesPart3520 : ℕ → Node
  | 0 => .cut 50 3519 304
  | 1 => .cut 73 300 3520
  | 2 => .cut 46 79 3521
  | 3 => .cut 5 3522 3
  | 4 => .cut 16 3523 22
  | 5 => .cut 80 641 302
  | 6 => .cut 50 3525 304
  | 7 => .cut 73 300 3526
  | 8 => .cut 46 79 3527
  | _ => default

def nodesPart3529 : ℕ → Node
  | 0 => .cut 5 3528 3
  | 1 => .cut 16 3529 22
  | 2 => .cut 80 1143 302
  | 3 => .cut 50 3531 304
  | 4 => .cut 73 300 3532
  | 5 => .cut 46 79 3533
  | 6 => .cut 5 3534 3
  | 7 => .cut 16 3535 22
  | 8 => .cut 80 1146 302
  | 9 => .cut 50 3537 304
  | _ => default

def nodesPart3539 : ℕ → Node
  | 0 => .cut 73 300 3538
  | 1 => .cut 46 79 3539
  | 2 => .cut 5 3540 3
  | 3 => .cut 16 3541 22
  | 4 => .cut 80 557 302
  | 5 => .cut 50 3543 304
  | 6 => .cut 73 300 3544
  | 7 => .cut 46 79 3545
  | 8 => .cut 5 3546 3
  | 9 => .cut 16 3547 22
  | _ => default

def nodesPart3549 : ℕ → Node
  | 0 => .cut 80 1150 302
  | 1 => .cut 50 3549 304
  | 2 => .cut 73 300 3550
  | 3 => .cut 46 79 3551
  | 4 => .cut 5 3552 3
  | 5 => .cut 16 3553 22
  | 6 => .cut 80 1155 302
  | 7 => .cut 50 3555 304
  | 8 => .cut 73 300 3556
  | 9 => .cut 46 79 3557
  | _ => default

def nodesPart3559 : ℕ → Node
  | 0 => .cut 5 3558 3
  | 1 => .cut 16 3559 22
  | 2 => .cut 80 1159 302
  | 3 => .cut 50 3561 304
  | 4 => .cut 73 300 3562
  | 5 => .cut 46 79 3563
  | 6 => .cut 5 3564 3
  | 7 => .cut 16 3565 22
  | 8 => .cut 80 1161 302
  | _ => default

def nodesPart3568 : ℕ → Node
  | 0 => .cut 50 3567 304
  | 1 => .cut 73 300 3568
  | 2 => .cut 46 79 3569
  | 3 => .cut 5 3570 3
  | 4 => .cut 16 3571 22
  | 5 => .cut 80 1167 302
  | 6 => .cut 50 3573 304
  | 7 => .cut 73 300 3574
  | 8 => .cut 46 79 3575
  | 9 => .cut 5 3576 3
  | _ => default

def nodesPart3578 : ℕ → Node
  | 0 => .cut 16 3577 22
  | 1 => .cut 80 1170 302
  | 2 => .cut 50 3579 304
  | 3 => .cut 73 300 3580
  | 4 => .cut 46 79 3581
  | 5 => .cut 5 3582 3
  | 6 => .cut 16 3583 22
  | 7 => .cut 80 1173 302
  | 8 => .cut 50 3585 304
  | _ => default

def nodesPart3587 : ℕ → Node
  | 0 => .cut 73 300 3586
  | 1 => .cut 46 79 3587
  | 2 => .cut 5 3588 3
  | 3 => .cut 16 3589 22
  | 4 => .cut 80 1177 302
  | 5 => .cut 50 3591 304
  | 6 => .cut 73 300 3592
  | 7 => .cut 46 79 3593
  | 8 => .cut 5 3594 3
  | 9 => .cut 16 3595 22
  | _ => default

def nodesPart3597 : ℕ → Node
  | 0 => .cut 80 1180 302
  | 1 => .cut 50 3597 304
  | 2 => .cut 73 300 3598
  | 3 => .cut 46 79 3599
  | 4 => .cut 5 3600 3
  | 5 => .cut 16 3601 22
  | 6 => .cut 80 590 302
  | 7 => .cut 50 3603 304
  | 8 => .cut 73 300 3604
  | _ => default

def nodesPart3606 : ℕ → Node
  | 0 => .cut 46 79 3605
  | 1 => .cut 5 3606 3
  | 2 => .cut 16 3607 22
  | 3 => .cut 80 1183 302
  | 4 => .cut 50 3609 304
  | 5 => .cut 73 300 3610
  | 6 => .cut 46 79 3611
  | 7 => .cut 5 3612 3
  | 8 => .cut 16 3613 22
  | 9 => .cut 80 1188 302
  | _ => default

def nodesPart3616 : ℕ → Node
  | 0 => .cut 50 3615 304
  | 1 => .cut 73 300 3616
  | 2 => .cut 46 79 3617
  | 3 => .cut 5 3618 3
  | 4 => .cut 16 3619 22
  | 5 => .cut 80 540 302
  | 6 => .cut 50 3621 304
  | 7 => .cut 73 300 3622
  | 8 => .cut 46 79 3623
  | 9 => .cut 5 3624 3
  | _ => default

def nodesPart3626 : ℕ → Node
  | 0 => .cut 16 3625 22
  | 1 => .cut 80 1189 302
  | 2 => .cut 50 3627 304
  | 3 => .cut 73 300 3628
  | 4 => .cut 46 79 3629
  | 5 => .cut 5 3630 3
  | 6 => .cut 16 3631 22
  | 7 => .cut 80 1193 302
  | 8 => .cut 50 3633 304
  | 9 => .cut 73 300 3634
  | _ => default

def nodesPart3636 : ℕ → Node
  | 0 => .cut 46 79 3635
  | 1 => .cut 5 3636 3
  | 2 => .cut 16 3637 22
  | 3 => .cut 80 1197 302
  | 4 => .cut 50 3639 304
  | 5 => .cut 73 300 3640
  | 6 => .cut 46 79 3641
  | 7 => .cut 5 3642 3
  | 8 => .cut 16 3643 22
  | _ => default

def nodesPart3645 : ℕ → Node
  | 0 => .cut 80 1200 302
  | 1 => .cut 50 3645 304
  | 2 => .cut 73 300 3646
  | 3 => .cut 46 79 3647
  | 4 => .cut 5 3648 3
  | 5 => .cut 16 3649 22
  | 6 => .cut 80 1149 302
  | 7 => .cut 50 3651 304
  | 8 => .cut 73 300 3652
  | 9 => .cut 46 79 3653
  | _ => default

def nodesPart3655 : ℕ → Node
  | 0 => .cut 5 3654 3
  | 1 => .cut 16 3655 22
  | 2 => .cut 80 1201 302
  | 3 => .cut 50 3657 304
  | 4 => .cut 73 300 3658
  | 5 => .cut 46 79 3659
  | 6 => .cut 5 3660 3
  | 7 => .cut 16 3661 22
  | 8 => .cut 80 1175 302
  | 9 => .cut 50 3663 304
  | _ => default

def nodesPart3665 : ℕ → Node
  | 0 => .cut 73 300 3664
  | 1 => .cut 46 79 3665
  | 2 => .cut 5 3666 3
  | 3 => .cut 16 3667 22
  | 4 => .cut 80 1204 302
  | 5 => .cut 50 3669 304
  | 6 => .cut 73 300 3670
  | 7 => .cut 46 79 3671
  | 8 => .cut 5 3672 3
  | 9 => .cut 16 3673 22
  | _ => default

def nodesPart3675 : ℕ → Node
  | 0 => .cut 80 1206 302
  | 1 => .cut 50 3675 304
  | 2 => .cut 73 300 3676
  | 3 => .cut 46 79 3677
  | 4 => .cut 5 3678 3
  | 5 => .cut 16 3679 22
  | 6 => .cut 80 1212 302
  | 7 => .cut 50 3681 304
  | 8 => .cut 73 300 3682
  | _ => default

def nodesPart3684 : ℕ → Node
  | 0 => .cut 46 79 3683
  | 1 => .cut 5 3684 3
  | 2 => .cut 16 3685 22
  | 3 => .cut 80 1221 302
  | 4 => .cut 50 3687 304
  | 5 => .cut 73 300 3688
  | 6 => .cut 46 79 3689
  | 7 => .cut 5 3690 3
  | 8 => .cut 16 3691 22
  | 9 => .cut 80 1228 302
  | _ => default

def nodesPart3694 : ℕ → Node
  | 0 => .cut 50 3693 304
  | 1 => .cut 73 300 3694
  | 2 => .cut 46 79 3695
  | 3 => .cut 5 3696 3
  | 4 => .cut 16 3697 22
  | 5 => .cut 80 1229 302
  | 6 => .cut 50 3699 304
  | 7 => .cut 73 300 3700
  | 8 => .cut 46 79 3701
  | 9 => .cut 5 3702 3
  | _ => default

def nodesPart3704 : ℕ → Node
  | 0 => .cut 16 3703 22
  | 1 => .cut 80 1192 302
  | 2 => .cut 50 3705 304
  | 3 => .cut 73 300 3706
  | 4 => .cut 46 79 3707
  | 5 => .cut 5 3708 3
  | 6 => .cut 16 3709 22
  | 7 => .cut 80 1230 302
  | 8 => .cut 50 3711 304
  | 9 => .cut 73 300 3712
  | _ => default

def nodesPart3714 : ℕ → Node
  | 0 => .cut 46 79 3713
  | 1 => .cut 5 3714 3
  | 2 => .cut 16 3715 22
  | 3 => .cut 80 493 302
  | 4 => .cut 50 3717 304
  | 5 => .cut 73 300 3718
  | 6 => .cut 46 79 3719
  | 7 => .cut 5 3720 3
  | 8 => .cut 16 3721 22
  | _ => default

def nodesPart3723 : ℕ → Node
  | 0 => .cut 80 1231 302
  | 1 => .cut 50 3723 304
  | 2 => .cut 73 300 3724
  | 3 => .cut 46 79 3725
  | 4 => .cut 5 3726 3
  | 5 => .cut 16 3727 22
  | 6 => .cut 80 607 302
  | 7 => .cut 50 3729 304
  | 8 => .cut 73 300 3730
  | 9 => .cut 46 79 3731
  | _ => default

def nodesPart3733 : ℕ → Node
  | 0 => .cut 5 3732 3
  | 1 => .cut 16 3733 22
  | 2 => .cut 80 1233 302
  | 3 => .cut 50 3735 304
  | 4 => .cut 73 300 3736
  | 5 => .cut 46 79 3737
  | 6 => .cut 5 3738 3
  | 7 => .cut 16 3739 22
  | 8 => .cut 80 1234 302
  | _ => default

def nodesPart3742 : ℕ → Node
  | 0 => .cut 50 3741 304
  | 1 => .cut 73 300 3742
  | 2 => .cut 46 79 3743
  | 3 => .cut 5 3744 3
  | 4 => .cut 16 3745 22
  | 5 => .cut 80 1239 302
  | 6 => .cut 50 3747 304
  | 7 => .cut 73 300 3748
  | 8 => .cut 46 79 3749
  | 9 => .cut 5 3750 3
  | _ => default

def nodesPart3752 : ℕ → Node
  | 0 => .cut 16 3751 22
  | 1 => .cut 80 1243 302
  | 2 => .cut 50 3753 304
  | 3 => .cut 73 300 3754
  | 4 => .cut 46 79 3755
  | 5 => .cut 5 3756 3
  | 6 => .cut 16 3757 22
  | 7 => .cut 80 1246 302
  | 8 => .cut 50 3759 304
  | _ => default

def nodesPart3761 : ℕ → Node
  | 0 => .cut 73 300 3760
  | 1 => .cut 46 79 3761
  | 2 => .cut 5 3762 3
  | 3 => .cut 16 3763 22
  | 4 => .cut 80 1247 302
  | 5 => .cut 50 3765 304
  | 6 => .cut 73 300 3766
  | 7 => .cut 46 79 3767
  | 8 => .cut 5 3768 3
  | 9 => .cut 16 3769 22
  | _ => default

def nodesPart3771 : ℕ → Node
  | 0 => .cut 80 1254 302
  | 1 => .cut 50 3771 304
  | 2 => .cut 73 300 3772
  | 3 => .cut 46 79 3773
  | 4 => .cut 5 3774 3
  | 5 => .cut 16 3775 22
  | 6 => .cut 80 1255 302
  | 7 => .cut 50 3777 304
  | 8 => .cut 73 300 3778
  | 9 => .cut 46 79 3779
  | _ => default

def nodesPart3781 : ℕ → Node
  | 0 => .cut 5 3780 3
  | 1 => .cut 16 3781 22
  | 2 => .cut 80 565 302
  | 3 => .cut 50 3783 304
  | 4 => .cut 73 300 3784
  | 5 => .cut 46 79 3785
  | 6 => .cut 5 3786 3
  | 7 => .cut 16 3787 22
  | 8 => .cut 80 1256 302
  | 9 => .cut 50 3789 304
  | _ => default

def nodesPart3791 : ℕ → Node
  | 0 => .cut 73 300 3790
  | 1 => .cut 46 79 3791
  | 2 => .cut 5 3792 3
  | 3 => .cut 16 3793 22
  | 4 => .cut 80 1257 302
  | 5 => .cut 50 3795 304
  | 6 => .cut 73 300 3796
  | 7 => .cut 46 79 3797
  | 8 => .cut 5 3798 3
  | _ => default

def nodesPart3800 : ℕ → Node
  | 0 => .cut 16 3799 22
  | 1 => .cut 80 1258 302
  | 2 => .cut 50 3801 304
  | 3 => .cut 73 300 3802
  | 4 => .cut 46 79 3803
  | 5 => .cut 5 3804 3
  | 6 => .cut 16 3805 22
  | 7 => .cut 80 1259 302
  | 8 => .cut 50 3807 304
  | 9 => .cut 73 300 3808
  | _ => default

def nodesPart3810 : ℕ → Node
  | 0 => .cut 46 79 3809
  | 1 => .cut 5 3810 3
  | 2 => .cut 16 3811 22
  | 3 => .cut 80 1262 302
  | 4 => .cut 50 3813 304
  | 5 => .cut 73 300 3814
  | 6 => .cut 46 79 3815
  | 7 => .cut 5 3816 3
  | 8 => .cut 16 3817 22
  | _ => default

def nodesPart3819 : ℕ → Node
  | 0 => .cut 80 1263 302
  | 1 => .cut 50 3819 304
  | 2 => .cut 73 300 3820
  | 3 => .cut 46 79 3821
  | 4 => .cut 5 3822 3
  | 5 => .cut 16 3823 22
  | 6 => .cut 80 1264 302
  | 7 => .cut 50 3825 304
  | 8 => .cut 73 300 3826
  | 9 => .cut 46 79 3827
  | _ => default

def nodesPart3829 : ℕ → Node
  | 0 => .cut 5 3828 3
  | 1 => .cut 16 3829 22
  | 2 => .cut 80 1265 302
  | 3 => .cut 50 3831 304
  | 4 => .cut 73 300 3832
  | 5 => .cut 46 79 3833
  | 6 => .cut 5 3834 3
  | 7 => .cut 16 3835 22
  | 8 => .cut 80 1266 302
  | _ => default

def nodesPart3838 : ℕ → Node
  | 0 => .cut 50 3837 304
  | 1 => .cut 73 300 3838
  | 2 => .cut 46 79 3839
  | 3 => .cut 5 3840 3
  | 4 => .cut 16 3841 22
  | 5 => .cut 80 1267 302
  | 6 => .cut 50 3843 304
  | 7 => .cut 73 300 3844
  | 8 => .cut 46 79 3845
  | 9 => .cut 5 3846 3
  | _ => default

def nodesPart3848 : ℕ → Node
  | 0 => .cut 16 3847 22
  | 1 => .cut 80 1268 302
  | 2 => .cut 50 3849 304
  | 3 => .cut 73 300 3850
  | 4 => .cut 46 79 3851
  | 5 => .cut 5 3852 3
  | 6 => .cut 16 3853 22
  | 7 => .cut 80 1269 302
  | 8 => .cut 50 3855 304
  | 9 => .cut 73 300 3856
  | _ => default

def nodesPart3858 : ℕ → Node
  | 0 => .cut 46 79 3857
  | 1 => .cut 5 3858 3
  | 2 => .cut 16 3859 22
  | 3 => .cut 80 1270 302
  | 4 => .cut 50 3861 304
  | 5 => .cut 73 300 3862
  | 6 => .cut 46 79 3863
  | 7 => .cut 5 3864 3
  | 8 => .cut 16 3865 22
  | 9 => .cut 80 1275 302
  | _ => default

def nodesPart3868 : ℕ → Node
  | 0 => .cut 50 3867 304
  | 1 => .cut 73 300 3868
  | 2 => .cut 46 79 3869
  | 3 => .cut 5 3870 3
  | 4 => .cut 16 3871 22
  | 5 => .cut 80 1277 302
  | 6 => .cut 50 3873 304
  | 7 => .cut 73 300 3874
  | 8 => .cut 46 79 3875
  | _ => default

def nodesPart3877 : ℕ → Node
  | 0 => .cut 5 3876 3
  | 1 => .cut 16 3877 22
  | 2 => .cut 80 1278 302
  | 3 => .cut 50 3879 304
  | 4 => .cut 73 300 3880
  | 5 => .cut 46 79 3881
  | 6 => .cut 5 3882 3
  | 7 => .cut 16 3883 22
  | 8 => .cut 80 1281 302
  | 9 => .cut 50 3885 304
  | _ => default

def nodesPart3887 : ℕ → Node
  | 0 => .cut 73 300 3886
  | 1 => .cut 46 79 3887
  | 2 => .cut 5 3888 3
  | 3 => .cut 16 3889 22
  | 4 => .cut 80 1282 302
  | 5 => .cut 50 3891 304
  | 6 => .cut 73 300 3892
  | 7 => .cut 46 79 3893
  | 8 => .cut 5 3894 3
  | _ => default

def nodesPart3896 : ℕ → Node
  | 0 => .cut 16 3895 22
  | 1 => .cut 80 1283 302
  | 2 => .cut 50 3897 304
  | 3 => .cut 73 300 3898
  | 4 => .cut 46 79 3899
  | 5 => .cut 5 3900 3
  | 6 => .cut 16 3901 22
  | 7 => .cut 80 603 302
  | 8 => .cut 50 3903 304
  | 9 => .cut 73 300 3904
  | _ => default

def nodesPart3906 : ℕ → Node
  | 0 => .cut 46 79 3905
  | 1 => .cut 5 3906 3
  | 2 => .cut 16 3907 22
  | 3 => .cut 80 1284 302
  | 4 => .cut 50 3909 304
  | 5 => .cut 73 300 3910
  | 6 => .cut 46 79 3911
  | 7 => .cut 5 3912 3
  | 8 => .cut 16 3913 22
  | _ => default

def nodesPart3915 : ℕ → Node
  | 0 => .cut 80 1288 302
  | 1 => .cut 50 3915 304
  | 2 => .cut 73 300 3916
  | 3 => .cut 46 79 3917
  | 4 => .cut 5 3918 3
  | 5 => .cut 16 3919 22
  | 6 => .cut 80 1289 302
  | 7 => .cut 50 3921 304
  | 8 => .cut 73 300 3922
  | 9 => .cut 46 79 3923
  | _ => default

def nodesPart3925 : ℕ → Node
  | 0 => .cut 5 3924 3
  | 1 => .cut 16 3925 22
  | 2 => .cut 80 1290 302
  | 3 => .cut 50 3927 304
  | 4 => .cut 73 300 3928
  | 5 => .cut 46 79 3929
  | 6 => .cut 5 3930 3
  | 7 => .cut 16 3931 22
  | 8 => .cut 80 1291 302
  | 9 => .cut 50 3933 304
  | _ => default

def nodesPart3935 : ℕ → Node
  | 0 => .cut 73 300 3934
  | 1 => .cut 46 79 3935
  | 2 => .cut 5 3936 3
  | 3 => .cut 16 3937 22
  | 4 => .cut 80 1293 302
  | 5 => .cut 50 3939 304
  | 6 => .cut 73 300 3940
  | 7 => .cut 46 79 3941
  | 8 => .cut 5 3942 3
  | 9 => .cut 16 3943 22
  | _ => default

def nodesPart3945 : ℕ → Node
  | 0 => .cut 80 1294 302
  | 1 => .cut 50 3945 304
  | 2 => .cut 73 300 3946
  | 3 => .cut 46 79 3947
  | 4 => .cut 5 3948 3
  | 5 => .cut 16 3949 22
  | 6 => .cut 80 1295 302
  | 7 => .cut 50 3951 304
  | 8 => .cut 73 300 3952
  | _ => default

def nodesPart3954 : ℕ → Node
  | 0 => .cut 46 79 3953
  | 1 => .cut 5 3954 3
  | 2 => .cut 16 3955 22
  | 3 => .cut 80 1296 302
  | 4 => .cut 50 3957 304
  | 5 => .cut 73 300 3958
  | 6 => .cut 46 79 3959
  | 7 => .cut 5 3960 3
  | 8 => .cut 16 3961 22
  | 9 => .cut 80 1297 302
  | _ => default

def nodesPart3964 : ℕ → Node
  | 0 => .cut 50 3963 304
  | 1 => .cut 73 300 3964
  | 2 => .cut 46 79 3965
  | 3 => .cut 5 3966 3
  | 4 => .cut 16 3967 22
  | 5 => .cut 80 1300 302
  | 6 => .cut 50 3969 304
  | 7 => .cut 73 300 3970
  | 8 => .cut 46 79 3971
  | 9 => .cut 5 3972 3
  | _ => default

def nodesPart3974 : ℕ → Node
  | 0 => .cut 16 3973 22
  | 1 => .cut 80 1301 302
  | 2 => .cut 50 3975 304
  | 3 => .cut 73 300 3976
  | 4 => .cut 46 79 3977
  | 5 => .cut 5 3978 3
  | 6 => .cut 16 3979 22
  | 7 => .cut 80 1302 302
  | 8 => .cut 50 3981 304
  | 9 => .cut 73 300 3982
  | _ => default

def nodesPart3984 : ℕ → Node
  | 0 => .cut 46 79 3983
  | 1 => .cut 5 3984 3
  | 2 => .cut 16 3985 22
  | 3 => .cut 80 1303 302
  | 4 => .cut 50 3987 304
  | 5 => .cut 73 300 3988
  | 6 => .cut 46 79 3989
  | 7 => .cut 5 3990 3
  | 8 => .cut 16 3991 22
  | _ => default

def nodesPart3993 : ℕ → Node
  | 0 => .cut 80 1304 302
  | 1 => .cut 50 3993 304
  | 2 => .cut 73 300 3994
  | 3 => .cut 46 79 3995
  | 4 => .cut 5 3996 3
  | 5 => .cut 16 3997 22
  | 6 => .cut 80 1305 302
  | 7 => .cut 50 3999 304
  | 8 => .cut 73 300 4000
  | 9 => .cut 46 79 4001
  | _ => default

def nodesPart4003 : ℕ → Node
  | 0 => .cut 5 4002 3
  | 1 => .cut 16 4003 22
  | 2 => .cut 80 1306 302
  | 3 => .cut 50 4005 304
  | 4 => .cut 73 300 4006
  | 5 => .cut 46 79 4007
  | 6 => .cut 5 4008 3
  | 7 => .cut 16 4009 22
  | 8 => .cut 80 1307 302
  | 9 => .cut 50 4011 304
  | _ => default

def nodesPart4013 : ℕ → Node
  | 0 => .cut 73 300 4012
  | 1 => .cut 46 79 4013
  | 2 => .cut 5 4014 3
  | 3 => .cut 16 4015 22
  | 4 => .cut 80 1311 302
  | 5 => .cut 50 4017 304
  | 6 => .cut 73 300 4018
  | 7 => .cut 46 79 4019
  | 8 => .cut 5 4020 3
  | 9 => .cut 16 4021 22
  | _ => default

def nodesPart4023 : ℕ → Node
  | 0 => .cut 80 1312 302
  | 1 => .cut 50 4023 304
  | 2 => .cut 73 300 4024
  | 3 => .cut 46 79 4025
  | 4 => .cut 5 4026 3
  | 5 => .cut 16 4027 22
  | 6 => .cut 80 1313 302
  | 7 => .cut 50 4029 304
  | 8 => .cut 73 300 4030
  | _ => default

def nodesPart4032 : ℕ → Node
  | 0 => .cut 46 79 4031
  | 1 => .cut 5 4032 3
  | 2 => .cut 16 4033 22
  | 3 => .cut 80 1314 302
  | 4 => .cut 50 4035 304
  | 5 => .cut 73 300 4036
  | 6 => .cut 46 79 4037
  | 7 => .cut 5 4038 3
  | 8 => .cut 16 4039 22
  | 9 => .cut 80 1315 302
  | _ => default

def nodesPart4042 : ℕ → Node
  | 0 => .cut 50 4041 304
  | 1 => .cut 73 300 4042
  | 2 => .cut 46 79 4043
  | 3 => .cut 5 4044 3
  | 4 => .cut 16 4045 22
  | 5 => .cut 80 1316 302
  | 6 => .cut 50 4047 304
  | 7 => .cut 73 300 4048
  | 8 => .cut 46 79 4049
  | _ => default

def nodesPart4051 : ℕ → Node
  | 0 => .cut 5 4050 3
  | 1 => .cut 16 4051 22
  | 2 => .cut 80 1317 302
  | 3 => .cut 50 4053 304
  | 4 => .cut 73 300 4054
  | 5 => .cut 46 79 4055
  | 6 => .cut 5 4056 3
  | 7 => .cut 16 4057 22
  | 8 => .cut 80 1325 302
  | 9 => .cut 50 4059 304
  | _ => default

def nodesPart4061 : ℕ → Node
  | 0 => .cut 73 300 4060
  | 1 => .cut 46 79 4061
  | 2 => .cut 5 4062 3
  | 3 => .cut 16 4063 22
  | 4 => .cut 80 1326 302
  | 5 => .cut 50 4065 304
  | 6 => .cut 73 300 4066
  | 7 => .cut 46 79 4067
  | 8 => .cut 5 4068 3
  | _ => default

def nodesPart4070 : ℕ → Node
  | 0 => .cut 16 4069 22
  | 1 => .cut 80 1327 302
  | 2 => .cut 50 4071 304
  | 3 => .cut 73 300 4072
  | 4 => .cut 46 79 4073
  | 5 => .cut 5 4074 3
  | 6 => .cut 16 4075 22
  | 7 => .cut 80 1335 302
  | 8 => .cut 50 4077 304
  | 9 => .cut 73 300 4078
  | _ => default

def nodesPart4080 : ℕ → Node
  | 0 => .cut 46 79 4079
  | 1 => .cut 5 4080 3
  | 2 => .cut 16 4081 22
  | 3 => .cut 80 1343 302
  | 4 => .cut 50 4083 304
  | 5 => .cut 73 300 4084
  | 6 => .cut 46 79 4085
  | 7 => .cut 5 4086 3
  | 8 => .cut 16 4087 22
  | 9 => .cut 80 1344 302
  | _ => default

def nodesPart4090 : ℕ → Node
  | 0 => .cut 50 4089 304
  | 1 => .cut 73 300 4090
  | 2 => .cut 46 79 4091
  | 3 => .cut 5 4092 3
  | 4 => .cut 16 4093 22
  | 5 => .cut 80 1345 302
  | 6 => .cut 50 4095 304
  | 7 => .cut 73 300 4096
  | 8 => .cut 46 79 4097
  | 9 => .cut 5 4098 3
  | _ => default

def nodesPart4100 : ℕ → Node
  | 0 => .cut 16 4099 22
  | 1 => .cut 80 1350 302
  | 2 => .cut 50 4101 304
  | 3 => .cut 73 300 4102
  | 4 => .cut 46 79 4103
  | 5 => .cut 5 4104 3
  | 6 => .cut 16 4105 22
  | 7 => .cut 80 1351 302
  | 8 => .cut 50 4107 304
  | _ => default

def nodesPart4109 : ℕ → Node
  | 0 => .cut 73 300 4108
  | 1 => .cut 46 79 4109
  | 2 => .cut 5 4110 3
  | 3 => .cut 16 4111 22
  | 4 => .cut 80 1352 302
  | 5 => .cut 50 4113 304
  | 6 => .cut 73 300 4114
  | 7 => .cut 46 79 4115
  | 8 => .cut 5 4116 3
  | 9 => .cut 16 4117 22
  | _ => default

def nodesPart4119 : ℕ → Node
  | 0 => .cut 80 1353 302
  | 1 => .cut 50 4119 304
  | 2 => .cut 73 300 4120
  | 3 => .cut 46 79 4121
  | 4 => .cut 5 4122 3
  | 5 => .cut 16 4123 22
  | 6 => .cut 80 1133 302
  | 7 => .cut 50 4125 304
  | 8 => .cut 73 300 4126
  | 9 => .cut 46 79 4127
  | _ => default

def nodesPart4129 : ℕ → Node
  | 0 => .cut 5 4128 3
  | 1 => .cut 16 4129 22
  | 2 => .cut 80 1355 302
  | 3 => .cut 50 4131 304
  | 4 => .cut 73 300 4132
  | 5 => .cut 46 79 4133
  | 6 => .cut 5 4134 3
  | 7 => .cut 16 4135 22
  | 8 => .cut 80 1356 302
  | 9 => .cut 50 4137 304
  | _ => default

def nodesPart4139 : ℕ → Node
  | 0 => .cut 73 300 4138
  | 1 => .cut 46 79 4139
  | 2 => .cut 5 4140 3
  | 3 => .cut 16 4141 22
  | 4 => .cut 80 1357 302
  | 5 => .cut 50 4143 304
  | 6 => .cut 73 300 4144
  | 7 => .cut 46 79 4145
  | 8 => .cut 5 4146 3
  | _ => default

def nodesPart4148 : ℕ → Node
  | 0 => .cut 16 4147 22
  | 1 => .cut 80 1358 302
  | 2 => .cut 50 4149 304
  | 3 => .cut 73 300 4150
  | 4 => .cut 46 79 4151
  | 5 => .cut 5 4152 3
  | 6 => .cut 16 4153 22
  | 7 => .cut 80 1359 302
  | 8 => .cut 50 4155 304
  | 9 => .cut 73 300 4156
  | _ => default

def nodesPart4158 : ℕ → Node
  | 0 => .cut 46 79 4157
  | 1 => .cut 5 4158 3
  | 2 => .cut 16 4159 22
  | 3 => .cut 80 1360 302
  | 4 => .cut 50 4161 304
  | 5 => .cut 73 300 4162
  | 6 => .cut 46 79 4163
  | 7 => .cut 5 4164 3
  | 8 => .cut 16 4165 22
  | 9 => .cut 80 1363 302
  | _ => default

def nodesPart4168 : ℕ → Node
  | 0 => .cut 50 4167 304
  | 1 => .cut 73 300 4168
  | 2 => .cut 46 79 4169
  | 3 => .cut 5 4170 3
  | 4 => .cut 16 4171 22
  | 5 => .cut 80 1364 302
  | 6 => .cut 50 4173 304
  | 7 => .cut 73 300 4174
  | 8 => .cut 46 79 4175
  | 9 => .cut 5 4176 3
  | _ => default

def nodesPart4178 : ℕ → Node
  | 0 => .cut 16 4177 22
  | 1 => .cut 80 1365 302
  | 2 => .cut 50 4179 304
  | 3 => .cut 73 300 4180
  | 4 => .cut 46 79 4181
  | 5 => .cut 5 4182 3
  | 6 => .cut 16 4183 22
  | 7 => .cut 80 1366 302
  | 8 => .cut 50 4185 304
  | _ => default

def nodesPart4187 : ℕ → Node
  | 0 => .cut 73 300 4186
  | 1 => .cut 46 79 4187
  | 2 => .cut 5 4188 3
  | 3 => .cut 16 4189 22
  | 4 => .cut 80 1367 302
  | 5 => .cut 50 4191 304
  | 6 => .cut 73 300 4192
  | 7 => .cut 46 79 4193
  | 8 => .cut 5 4194 3
  | 9 => .cut 16 4195 22
  | _ => default

def nodesPart4197 : ℕ → Node
  | 0 => .cut 80 1368 302
  | 1 => .cut 50 4197 304
  | 2 => .cut 73 300 4198
  | 3 => .cut 46 79 4199
  | 4 => .cut 5 4200 3
  | 5 => .cut 16 4201 22
  | 6 => .cut 80 610 302
  | 7 => .cut 50 4203 304
  | 8 => .cut 73 300 4204
  | _ => default

def nodesPart4206 : ℕ → Node
  | 0 => .cut 46 79 4205
  | 1 => .cut 5 4206 3
  | 2 => .cut 16 4207 22
  | 3 => .cut 80 1369 302
  | 4 => .cut 50 4209 304
  | 5 => .cut 73 300 4210
  | 6 => .cut 46 79 4211
  | 7 => .cut 5 4212 3
  | 8 => .cut 16 4213 22
  | 9 => .cut 80 1370 302
  | _ => default

def nodesPart4216 : ℕ → Node
  | 0 => .cut 50 4215 304
  | 1 => .cut 73 300 4216
  | 2 => .cut 46 79 4217
  | 3 => .cut 5 4218 3
  | 4 => .cut 16 4219 22
  | 5 => .cut 80 1371 302
  | 6 => .cut 50 4221 304
  | 7 => .cut 73 300 4222
  | 8 => .cut 46 79 4223
  | _ => default

def nodesPart4225 : ℕ → Node
  | 0 => .cut 5 4224 3
  | 1 => .cut 16 4225 22
  | 2 => .cut 80 1377 302
  | 3 => .cut 50 4227 304
  | 4 => .cut 73 300 4228
  | 5 => .cut 46 79 4229
  | 6 => .cut 5 4230 3
  | 7 => .cut 16 4231 22
  | 8 => .cut 80 1378 302
  | 9 => .cut 50 4233 304
  | _ => default

def nodesPart4235 : ℕ → Node
  | 0 => .cut 73 300 4234
  | 1 => .cut 46 79 4235
  | 2 => .cut 5 4236 3
  | 3 => .cut 16 4237 22
  | 4 => .cut 80 1379 302
  | 5 => .cut 50 4239 304
  | 6 => .cut 73 300 4240
  | 7 => .cut 46 79 4241
  | 8 => .cut 5 4242 3
  | 9 => .cut 16 4243 22
  | _ => default

def nodesPart4245 : ℕ → Node
  | 0 => .cut 80 1380 302
  | 1 => .cut 50 4245 304
  | 2 => .cut 73 300 4246
  | 3 => .cut 46 79 4247
  | 4 => .cut 5 4248 3
  | 5 => .cut 16 4249 22
  | 6 => .cut 80 1381 302
  | 7 => .cut 50 4251 304
  | 8 => .cut 73 300 4252
  | 9 => .cut 46 79 4253
  | _ => default

def nodesPart4255 : ℕ → Node
  | 0 => .cut 5 4254 3
  | 1 => .cut 16 4255 22
  | 2 => .cut 80 1382 302
  | 3 => .cut 50 4257 304
  | 4 => .cut 73 300 4258
  | 5 => .cut 46 79 4259
  | 6 => .cut 5 4260 3
  | 7 => .cut 16 4261 22
  | 8 => .cut 80 1383 302
  | _ => default

def nodesPart4264 : ℕ → Node
  | 0 => .cut 50 4263 304
  | 1 => .cut 73 300 4264
  | 2 => .cut 46 79 4265
  | 3 => .cut 5 4266 3
  | 4 => .cut 16 4267 22
  | 5 => .cut 80 1390 302
  | 6 => .cut 50 4269 304
  | 7 => .cut 73 300 4270
  | 8 => .cut 46 79 4271
  | 9 => .cut 5 4272 3
  | _ => default

def nodesPart4274 : ℕ → Node
  | 0 => .cut 16 4273 22
  | 1 => .cut 80 1393 302
  | 2 => .cut 50 4275 304
  | 3 => .cut 73 300 4276
  | 4 => .cut 46 79 4277
  | 5 => .cut 5 4278 3
  | 6 => .cut 16 4279 22
  | 7 => .cut 80 1394 302
  | 8 => .cut 50 4281 304
  | 9 => .cut 73 300 4282
  | _ => default

def nodesPart4284 : ℕ → Node
  | 0 => .cut 46 79 4283
  | 1 => .cut 5 4284 3
  | 2 => .cut 16 4285 22
  | 3 => .cut 80 1395 302
  | 4 => .cut 50 4287 304
  | 5 => .cut 73 300 4288
  | 6 => .cut 46 79 4289
  | 7 => .cut 5 4290 3
  | 8 => .cut 16 4291 22
  | 9 => .cut 80 1396 302
  | _ => default

def nodesPart4294 : ℕ → Node
  | 0 => .cut 50 4293 304
  | 1 => .cut 73 300 4294
  | 2 => .cut 46 79 4295
  | 3 => .cut 5 4296 3
  | 4 => .cut 16 4297 22
  | 5 => .cut 80 1397 302
  | 6 => .cut 50 4299 304
  | 7 => .cut 73 300 4300
  | 8 => .cut 46 79 4301
  | _ => default

def nodesPart4303 : ℕ → Node
  | 0 => .cut 5 4302 3
  | 1 => .cut 16 4303 22
  | 2 => .cut 80 1398 302
  | 3 => .cut 50 4305 304
  | 4 => .cut 73 300 4306
  | 5 => .cut 46 79 4307
  | 6 => .cut 5 4308 3
  | 7 => .cut 16 4309 22
  | 8 => .cut 80 578 302
  | 9 => .cut 50 4311 304
  | _ => default

def nodesPart4313 : ℕ → Node
  | 0 => .cut 73 300 4312
  | 1 => .cut 46 79 4313
  | 2 => .cut 5 4314 3
  | 3 => .cut 16 4315 22
  | 4 => .cut 80 1399 302
  | 5 => .cut 50 4317 304
  | 6 => .cut 73 300 4318
  | 7 => .cut 46 79 4319
  | 8 => .cut 5 4320 3
  | 9 => .cut 16 4321 22
  | _ => default

def nodesPart4323 : ℕ → Node
  | 0 => .cut 80 1402 302
  | 1 => .cut 50 4323 304
  | 2 => .cut 73 300 4324
  | 3 => .cut 46 79 4325
  | 4 => .cut 5 4326 3
  | 5 => .cut 16 4327 22
  | 6 => .cut 80 1404 302
  | 7 => .cut 50 4329 304
  | 8 => .cut 73 300 4330
  | 9 => .cut 46 79 4331
  | _ => default

def nodesPart4333 : ℕ → Node
  | 0 => .cut 5 4332 3
  | 1 => .cut 16 4333 22
  | 2 => .cut 80 1405 302
  | 3 => .cut 50 4335 304
  | 4 => .cut 73 300 4336
  | 5 => .cut 46 79 4337
  | 6 => .cut 5 4338 3
  | 7 => .cut 16 4339 22
  | 8 => .cut 80 1410 302
  | _ => default

def nodesPart4342 : ℕ → Node
  | 0 => .cut 50 4341 304
  | 1 => .cut 73 300 4342
  | 2 => .cut 46 79 4343
  | 3 => .cut 5 4344 3
  | 4 => .cut 16 4345 22
  | 5 => .cut 80 1411 302
  | 6 => .cut 50 4347 304
  | 7 => .cut 73 300 4348
  | 8 => .cut 46 79 4349
  | 9 => .cut 5 4350 3
  | _ => default

def nodesPart4352 : ℕ → Node
  | 0 => .cut 16 4351 22
  | 1 => .cut 80 1412 302
  | 2 => .cut 50 4353 304
  | 3 => .cut 73 300 4354
  | 4 => .cut 46 79 4355
  | 5 => .cut 5 4356 3
  | 6 => .cut 16 4357 22
  | 7 => .cut 80 1413 302
  | 8 => .cut 50 4359 304
  | _ => default

def nodesPart4361 : ℕ → Node
  | 0 => .cut 73 300 4360
  | 1 => .cut 46 79 4361
  | 2 => .cut 5 4362 3
  | 3 => .cut 16 4363 22
  | 4 => .cut 80 1414 302
  | 5 => .cut 50 4365 304
  | 6 => .cut 73 300 4366
  | 7 => .cut 46 79 4367
  | 8 => .cut 5 4368 3
  | 9 => .cut 16 4369 22
  | _ => default

def nodesPart4371 : ℕ → Node
  | 0 => .cut 80 1415 302
  | 1 => .cut 50 4371 304
  | 2 => .cut 73 300 4372
  | 3 => .cut 46 79 4373
  | 4 => .cut 5 4374 3
  | 5 => .cut 16 4375 22
  | 6 => .cut 80 1416 302
  | 7 => .cut 50 4377 304
  | 8 => .cut 73 300 4378
  | _ => default

def nodesPart4380 : ℕ → Node
  | 0 => .cut 46 79 4379
  | 1 => .cut 5 4380 3
  | 2 => .cut 16 4381 22
  | 3 => .cut 80 1417 302
  | 4 => .cut 50 4383 304
  | 5 => .cut 73 300 4384
  | 6 => .cut 46 79 4385
  | 7 => .cut 5 4386 3
  | 8 => .cut 16 4387 22
  | 9 => .cut 80 1418 302
  | _ => default

def nodesPart4390 : ℕ → Node
  | 0 => .cut 50 4389 304
  | 1 => .cut 73 300 4390
  | 2 => .cut 46 79 4391
  | 3 => .cut 5 4392 3
  | 4 => .cut 16 4393 22
  | 5 => .cut 80 1419 302
  | 6 => .cut 50 4395 304
  | 7 => .cut 73 300 4396
  | 8 => .cut 46 79 4397
  | 9 => .cut 5 4398 3
  | _ => default

def nodesPart4400 : ℕ → Node
  | 0 => .cut 16 4399 22
  | 1 => .cut 80 1420 302
  | 2 => .cut 50 4401 304
  | 3 => .cut 73 300 4402
  | 4 => .cut 46 79 4403
  | 5 => .cut 5 4404 3
  | 6 => .cut 16 4405 22
  | 7 => .cut 80 1421 302
  | 8 => .cut 50 4407 304
  | 9 => .cut 73 300 4408
  | _ => default

def nodesPart4410 : ℕ → Node
  | 0 => .cut 46 79 4409
  | 1 => .cut 5 4410 3
  | 2 => .cut 16 4411 22
  | 3 => .cut 80 1422 302
  | 4 => .cut 50 4413 304
  | 5 => .cut 73 300 4414
  | 6 => .cut 46 79 4415
  | 7 => .cut 5 4416 3
  | 8 => .cut 16 4417 22
  | _ => default

def nodesPart4419 : ℕ → Node
  | 0 => .cut 80 1423 302
  | 1 => .cut 50 4419 304
  | 2 => .cut 73 300 4420
  | 3 => .cut 46 79 4421
  | 4 => .cut 5 4422 3
  | 5 => .cut 16 4423 22
  | 6 => .cut 80 1424 302
  | 7 => .cut 50 4425 304
  | 8 => .cut 73 300 4426
  | 9 => .cut 46 79 4427
  | _ => default

def nodesPart4429 : ℕ → Node
  | 0 => .cut 5 4428 3
  | 1 => .cut 16 4429 22
  | 2 => .cut 80 1425 302
  | 3 => .cut 50 4431 304
  | 4 => .cut 73 300 4432
  | 5 => .cut 46 79 4433
  | 6 => .cut 5 4434 3
  | 7 => .cut 16 4435 22
  | 8 => .cut 80 1426 302
  | 9 => .cut 50 4437 304
  | _ => default

def nodesPart4439 : ℕ → Node
  | 0 => .cut 73 300 4438
  | 1 => .cut 46 79 4439
  | 2 => .cut 5 4440 3
  | 3 => .cut 16 4441 22
  | 4 => .cut 80 1427 302
  | 5 => .cut 50 4443 304
  | 6 => .cut 73 300 4444
  | 7 => .cut 46 79 4445
  | 8 => .cut 5 4446 3
  | 9 => .cut 16 4447 22
  | _ => default

def nodesPart4449 : ℕ → Node
  | 0 => .cut 80 1428 302
  | 1 => .cut 50 4449 304
  | 2 => .cut 73 300 4450
  | 3 => .cut 46 79 4451
  | 4 => .cut 5 4452 3
  | 5 => .cut 16 4453 22
  | 6 => .cut 80 1429 302
  | 7 => .cut 50 4455 304
  | 8 => .cut 73 300 4456
  | _ => default

def nodesPart4458 : ℕ → Node
  | 0 => .cut 46 79 4457
  | 1 => .cut 5 4458 3
  | 2 => .cut 16 4459 22
  | 3 => .cut 80 1430 302
  | 4 => .cut 50 4461 304
  | 5 => .cut 73 300 4462
  | 6 => .cut 46 79 4463
  | 7 => .cut 5 4464 3
  | 8 => .cut 16 4465 22
  | 9 => .cut 80 1431 302
  | _ => default

def nodesPart4468 : ℕ → Node
  | 0 => .cut 50 4467 304
  | 1 => .cut 73 300 4468
  | 2 => .cut 46 79 4469
  | 3 => .cut 5 4470 3
  | 4 => .cut 16 4471 22
  | 5 => .cut 80 1432 302
  | 6 => .cut 50 4473 304
  | 7 => .cut 73 300 4474
  | 8 => .cut 46 79 4475
  | 9 => .cut 5 4476 3
  | _ => default

def nodesPart4478 : ℕ → Node
  | 0 => .cut 16 4477 22
  | 1 => .cut 80 1436 302
  | 2 => .cut 50 4479 304
  | 3 => .cut 73 300 4480
  | 4 => .cut 46 79 4481
  | 5 => .cut 5 4482 3
  | 6 => .cut 16 4483 22
  | 7 => .cut 80 1437 302
  | 8 => .cut 50 4485 304
  | 9 => .cut 73 300 4486
  | _ => default

def nodesPart4488 : ℕ → Node
  | 0 => .cut 46 79 4487
  | 1 => .cut 5 4488 3
  | 2 => .cut 16 4489 22
  | 3 => .cut 80 1438 302
  | 4 => .cut 50 4491 304
  | 5 => .cut 73 300 4492
  | 6 => .cut 46 79 4493
  | 7 => .cut 5 4494 3
  | 8 => .cut 16 4495 22
  | _ => default

def nodesPart4497 : ℕ → Node
  | 0 => .cut 80 1441 302
  | 1 => .cut 50 4497 304
  | 2 => .cut 73 300 4498
  | 3 => .cut 46 79 4499
  | 4 => .cut 5 4500 3
  | 5 => .cut 16 4501 22
  | 6 => .cut 80 1442 302
  | 7 => .cut 50 4503 304
  | 8 => .cut 73 300 4504
  | 9 => .cut 46 79 4505
  | _ => default

def nodesPart4507 : ℕ → Node
  | 0 => .cut 5 4506 3
  | 1 => .cut 16 4507 22
  | 2 => .cut 80 1443 302
  | 3 => .cut 50 4509 304
  | 4 => .cut 73 300 4510
  | 5 => .cut 46 79 4511
  | 6 => .cut 5 4512 3
  | 7 => .cut 16 4513 22
  | 8 => .cut 80 1444 302
  | _ => default

def nodesPart4516 : ℕ → Node
  | 0 => .cut 50 4515 304
  | 1 => .cut 73 300 4516
  | 2 => .cut 46 79 4517
  | 3 => .cut 5 4518 3
  | 4 => .cut 16 4519 22
  | 5 => .cut 80 1445 302
  | 6 => .cut 50 4521 304
  | 7 => .cut 73 300 4522
  | 8 => .cut 46 79 4523
  | 9 => .cut 5 4524 3
  | _ => default

def nodesPart4526 : ℕ → Node
  | 0 => .cut 16 4525 22
  | 1 => .cut 80 1158 302
  | 2 => .cut 50 4527 304
  | 3 => .cut 73 300 4528
  | 4 => .cut 46 79 4529
  | 5 => .cut 5 4530 3
  | 6 => .cut 16 4531 22
  | 7 => .cut 80 1446 302
  | 8 => .cut 50 4533 304
  | _ => default

def nodesPart4535 : ℕ → Node
  | 0 => .cut 73 300 4534
  | 1 => .cut 46 79 4535
  | 2 => .cut 5 4536 3
  | 3 => .cut 16 4537 22
  | 4 => .cut 80 1451 302
  | 5 => .cut 50 4539 304
  | 6 => .cut 73 300 4540
  | 7 => .cut 46 79 4541
  | 8 => .cut 5 4542 3
  | 9 => .cut 16 4543 22
  | _ => default

def nodesPart4545 : ℕ → Node
  | 0 => .cut 80 1452 302
  | 1 => .cut 50 4545 304
  | 2 => .cut 73 300 4546
  | 3 => .cut 46 79 4547
  | 4 => .cut 5 4548 3
  | 5 => .cut 16 4549 22
  | 6 => .cut 80 1453 302
  | 7 => .cut 50 4551 304
  | 8 => .cut 73 300 4552
  | 9 => .cut 46 79 4553
  | _ => default

def nodesPart4555 : ℕ → Node
  | 0 => .cut 5 4554 3
  | 1 => .cut 16 4555 22
  | 2 => .cut 80 1455 302
  | 3 => .cut 50 4557 304
  | 4 => .cut 73 300 4558
  | 5 => .cut 46 79 4559
  | 6 => .cut 5 4560 3
  | 7 => .cut 16 4561 22
  | 8 => .cut 80 1458 302
  | 9 => .cut 50 4563 304
  | _ => default

def nodesPart4565 : ℕ → Node
  | 0 => .cut 73 300 4564
  | 1 => .cut 46 79 4565
  | 2 => .cut 5 4566 3
  | 3 => .cut 16 4567 22
  | 4 => .cut 80 1459 302
  | 5 => .cut 50 4569 304
  | 6 => .cut 73 300 4570
  | 7 => .cut 46 79 4571
  | 8 => .cut 5 4572 3
  | _ => default

def nodesPart4574 : ℕ → Node
  | 0 => .cut 16 4573 22
  | 1 => .cut 80 1460 302
  | 2 => .cut 50 4575 304
  | 3 => .cut 73 300 4576
  | 4 => .cut 46 79 4577
  | 5 => .cut 5 4578 3
  | 6 => .cut 16 4579 22
  | 7 => .cut 80 1463 302
  | 8 => .cut 50 4581 304
  | 9 => .cut 73 300 4582
  | _ => default

def nodesPart4584 : ℕ → Node
  | 0 => .cut 46 79 4583
  | 1 => .cut 5 4584 3
  | 2 => .cut 16 4585 22
  | 3 => .cut 80 1464 302
  | 4 => .cut 50 4587 304
  | 5 => .cut 73 300 4588
  | 6 => .cut 46 79 4589
  | 7 => .cut 5 4590 3
  | 8 => .cut 16 4591 22
  | 9 => .cut 80 1465 302
  | _ => default

def nodesPart4594 : ℕ → Node
  | 0 => .cut 50 4593 304
  | 1 => .cut 73 300 4594
  | 2 => .cut 46 79 4595
  | 3 => .cut 5 4596 3
  | 4 => .cut 16 4597 22
  | 5 => .cut 80 1472 302
  | 6 => .cut 50 4599 304
  | 7 => .cut 73 300 4600
  | 8 => .cut 46 79 4601
  | 9 => .cut 5 4602 3
  | _ => default

def nodesPart4604 : ℕ → Node
  | 0 => .cut 16 4603 22
  | 1 => .cut 80 1476 302
  | 2 => .cut 50 4605 304
  | 3 => .cut 73 300 4606
  | 4 => .cut 46 79 4607
  | 5 => .cut 5 4608 3
  | 6 => .cut 16 4609 22
  | 7 => .cut 80 1479 302
  | 8 => .cut 50 4611 304
  | _ => default

def nodesPart4613 : ℕ → Node
  | 0 => .cut 73 300 4612
  | 1 => .cut 46 79 4613
  | 2 => .cut 5 4614 3
  | 3 => .cut 16 4615 22
  | 4 => .cut 80 1480 302
  | 5 => .cut 50 4617 304
  | 6 => .cut 73 300 4618
  | 7 => .cut 46 79 4619
  | 8 => .cut 5 4620 3
  | 9 => .cut 16 4621 22
  | _ => default

def nodesPart4623 : ℕ → Node
  | 0 => .cut 80 1481 302
  | 1 => .cut 50 4623 304
  | 2 => .cut 73 300 4624
  | 3 => .cut 46 79 4625
  | 4 => .cut 5 4626 3
  | 5 => .cut 16 4627 22
  | 6 => .cut 80 1482 302
  | 7 => .cut 50 4629 304
  | 8 => .cut 73 300 4630
  | 9 => .cut 46 79 4631
  | _ => default

def nodesPart4633 : ℕ → Node
  | 0 => .cut 5 4632 3
  | 1 => .cut 16 4633 22
  | 2 => .cut 80 1483 302
  | 3 => .cut 50 4635 304
  | 4 => .cut 73 300 4636
  | 5 => .cut 46 79 4637
  | 6 => .cut 5 4638 3
  | 7 => .cut 16 4639 22
  | 8 => .cut 80 1484 302
  | 9 => .cut 50 4641 304
  | _ => default

def nodesPart4643 : ℕ → Node
  | 0 => .cut 73 300 4642
  | 1 => .cut 46 79 4643
  | 2 => .cut 5 4644 3
  | 3 => .cut 16 4645 22
  | 4 => .cut 80 1485 302
  | 5 => .cut 50 4647 304
  | 6 => .cut 73 300 4648
  | 7 => .cut 46 79 4649
  | 8 => .cut 5 4650 3
  | _ => default

def nodesPart4652 : ℕ → Node
  | 0 => .cut 16 4651 22
  | 1 => .cut 80 1486 302
  | 2 => .cut 50 4653 304
  | 3 => .cut 73 300 4654
  | 4 => .cut 46 79 4655
  | 5 => .cut 5 4656 3
  | 6 => .cut 16 4657 22
  | 7 => .cut 80 1490 302
  | 8 => .cut 50 4659 304
  | 9 => .cut 73 300 4660
  | _ => default

def nodesPart4662 : ℕ → Node
  | 0 => .cut 46 79 4661
  | 1 => .cut 5 4662 3
  | 2 => .cut 16 4663 22
  | 3 => .cut 80 1491 302
  | 4 => .cut 50 4665 304
  | 5 => .cut 73 300 4666
  | 6 => .cut 46 79 4667
  | 7 => .cut 5 4668 3
  | 8 => .cut 16 4669 22
  | _ => default

def nodesPart4671 : ℕ → Node
  | 0 => .cut 80 1492 302
  | 1 => .cut 50 4671 304
  | 2 => .cut 73 300 4672
  | 3 => .cut 46 79 4673
  | 4 => .cut 5 4674 3
  | 5 => .cut 16 4675 22
  | 6 => .cut 80 1498 302
  | 7 => .cut 50 4677 304
  | 8 => .cut 73 300 4678
  | 9 => .cut 46 79 4679
  | _ => default

def nodesPart4681 : ℕ → Node
  | 0 => .cut 5 4680 3
  | 1 => .cut 16 4681 22
  | 2 => .cut 80 1499 302
  | 3 => .cut 50 4683 304
  | 4 => .cut 73 300 4684
  | 5 => .cut 46 79 4685
  | 6 => .cut 5 4686 3
  | 7 => .cut 16 4687 22
  | 8 => .cut 80 1500 302
  | _ => default

def nodesPart4690 : ℕ → Node
  | 0 => .cut 50 4689 304
  | 1 => .cut 73 300 4690
  | 2 => .cut 46 79 4691
  | 3 => .cut 5 4692 3
  | 4 => .cut 16 4693 22
  | 5 => .cut 80 1501 302
  | 6 => .cut 50 4695 304
  | 7 => .cut 73 300 4696
  | 8 => .cut 46 79 4697
  | 9 => .cut 5 4698 3
  | _ => default

def nodesPart4700 : ℕ → Node
  | 0 => .cut 16 4699 22
  | 1 => .cut 80 1502 302
  | 2 => .cut 50 4701 304
  | 3 => .cut 73 300 4702
  | 4 => .cut 46 79 4703
  | 5 => .cut 5 4704 3
  | 6 => .cut 16 4705 22
  | 7 => .cut 80 1503 302
  | 8 => .cut 50 4707 304
  | 9 => .cut 73 300 4708
  | _ => default

def nodesPart4710 : ℕ → Node
  | 0 => .cut 46 79 4709
  | 1 => .cut 5 4710 3
  | 2 => .cut 16 4711 22
  | 3 => .cut 80 1508 302
  | 4 => .cut 50 4713 304
  | 5 => .cut 73 300 4714
  | 6 => .cut 46 79 4715
  | 7 => .cut 5 4716 3
  | 8 => .cut 16 4717 22
  | 9 => .cut 80 1509 302
  | _ => default

def nodesPart4720 : ℕ → Node
  | 0 => .cut 50 4719 304
  | 1 => .cut 73 300 4720
  | 2 => .cut 46 79 4721
  | 3 => .cut 5 4722 3
  | 4 => .cut 16 4723 22
  | 5 => .cut 80 1510 302
  | 6 => .cut 50 4725 304
  | 7 => .cut 73 300 4726
  | 8 => .cut 46 79 4727
  | _ => default

def nodesPart4729 : ℕ → Node
  | 0 => .cut 5 4728 3
  | 1 => .cut 16 4729 22
  | 2 => .cut 80 1511 302
  | 3 => .cut 50 4731 304
  | 4 => .cut 73 300 4732
  | 5 => .cut 46 79 4733
  | 6 => .cut 5 4734 3
  | 7 => .cut 16 4735 22
  | 8 => .cut 80 1513 302
  | 9 => .cut 50 4737 304
  | _ => default

def nodesPart4739 : ℕ → Node
  | 0 => .cut 73 300 4738
  | 1 => .cut 46 79 4739
  | 2 => .cut 5 4740 3
  | 3 => .cut 16 4741 22
  | 4 => .cut 80 1514 302
  | 5 => .cut 50 4743 304
  | 6 => .cut 73 300 4744
  | 7 => .cut 46 79 4745
  | 8 => .cut 5 4746 3
  | 9 => .cut 16 4747 22
  | _ => default

def nodesPart4749 : ℕ → Node
  | 0 => .cut 80 1515 302
  | 1 => .cut 50 4749 304
  | 2 => .cut 73 300 4750
  | 3 => .cut 46 79 4751
  | 4 => .cut 5 4752 3
  | 5 => .cut 16 4753 22
  | 6 => .cut 80 1521 302
  | 7 => .cut 50 4755 304
  | 8 => .cut 73 300 4756
  | 9 => .cut 46 79 4757
  | _ => default

def nodesPart4759 : ℕ → Node
  | 0 => .cut 5 4758 3
  | 1 => .cut 16 4759 22
  | 2 => .cut 80 1522 302
  | 3 => .cut 50 4761 304
  | 4 => .cut 73 300 4762
  | 5 => .cut 46 79 4763
  | 6 => .cut 5 4764 3
  | 7 => .cut 16 4765 22
  | 8 => .cut 80 1529 302
  | _ => default

def nodesPart4768 : ℕ → Node
  | 0 => .cut 50 4767 304
  | 1 => .cut 73 300 4768
  | 2 => .cut 46 79 4769
  | 3 => .cut 5 4770 3
  | 4 => .cut 16 4771 22
  | 5 => .cut 80 1532 302
  | 6 => .cut 50 4773 304
  | 7 => .cut 73 300 4774
  | 8 => .cut 46 79 4775
  | 9 => .cut 5 4776 3
  | _ => default

def nodesPart4778 : ℕ → Node
  | 0 => .cut 16 4777 22
  | 1 => .cut 80 1533 302
  | 2 => .cut 50 4779 304
  | 3 => .cut 73 300 4780
  | 4 => .cut 46 79 4781
  | 5 => .cut 5 4782 3
  | 6 => .cut 16 4783 22
  | 7 => .cut 80 1534 302
  | 8 => .cut 50 4785 304
  | 9 => .cut 73 300 4786
  | _ => default

def nodesPart4788 : ℕ → Node
  | 0 => .cut 46 79 4787
  | 1 => .cut 5 4788 3
  | 2 => .cut 16 4789 22
  | 3 => .cut 80 1537 302
  | 4 => .cut 50 4791 304
  | 5 => .cut 73 300 4792
  | 6 => .cut 46 79 4793
  | 7 => .cut 5 4794 3
  | 8 => .cut 16 4795 22
  | 9 => .cut 80 1538 302
  | _ => default

def nodesPart4798 : ℕ → Node
  | 0 => .cut 50 4797 304
  | 1 => .cut 73 300 4798
  | 2 => .cut 46 79 4799
  | 3 => .cut 5 4800 3
  | 4 => .cut 16 4801 22
  | 5 => .cut 80 1539 302
  | 6 => .cut 50 4803 304
  | 7 => .cut 73 300 4804
  | 8 => .cut 46 79 4805
  | _ => default

def nodesPart4807 : ℕ → Node
  | 0 => .cut 5 4806 3
  | 1 => .cut 16 4807 22
  | 2 => .cut 80 1542 302
  | 3 => .cut 50 4809 304
  | 4 => .cut 73 300 4810
  | 5 => .cut 46 79 4811
  | 6 => .cut 5 4812 3
  | 7 => .cut 16 4813 22
  | 8 => .cut 80 1543 302
  | 9 => .cut 50 4815 304
  | _ => default

def nodesPart4817 : ℕ → Node
  | 0 => .cut 73 300 4816
  | 1 => .cut 46 79 4817
  | 2 => .cut 5 4818 3
  | 3 => .cut 16 4819 22
  | 4 => .cut 80 1544 302
  | 5 => .cut 50 4821 304
  | 6 => .cut 73 300 4822
  | 7 => .cut 46 79 4823
  | 8 => .cut 5 4824 3
  | _ => default

def nodesPart4826 : ℕ → Node
  | 0 => .cut 16 4825 22
  | 1 => .cut 80 1545 302
  | 2 => .cut 50 4827 304
  | 3 => .cut 73 300 4828
  | 4 => .cut 46 79 4829
  | 5 => .cut 5 4830 3
  | 6 => .cut 16 4831 22
  | 7 => .cut 80 1546 302
  | 8 => .cut 50 4833 304
  | 9 => .cut 73 300 4834
  | _ => default

def nodesPart4836 : ℕ → Node
  | 0 => .cut 46 79 4835
  | 1 => .cut 5 4836 3
  | 2 => .cut 16 4837 22
  | 3 => .cut 80 1547 302
  | 4 => .cut 50 4839 304
  | 5 => .cut 73 300 4840
  | 6 => .cut 46 79 4841
  | 7 => .cut 5 4842 3
  | 8 => .cut 16 4843 22
  | _ => default

def nodesPart4845 : ℕ → Node
  | 0 => .cut 80 1548 302
  | 1 => .cut 50 4845 304
  | 2 => .cut 73 300 4846
  | 3 => .cut 46 79 4847
  | 4 => .cut 5 4848 3
  | 5 => .cut 16 4849 22
  | 6 => .cut 80 1549 302
  | 7 => .cut 50 4851 304
  | 8 => .cut 73 300 4852
  | 9 => .cut 46 79 4853
  | _ => default

def nodesPart4855 : ℕ → Node
  | 0 => .cut 5 4854 3
  | 1 => .cut 16 4855 22
  | 2 => .cut 80 1550 302
  | 3 => .cut 50 4857 304
  | 4 => .cut 73 300 4858
  | 5 => .cut 46 79 4859
  | 6 => .cut 5 4860 3
  | 7 => .cut 16 4861 22
  | 8 => .cut 80 1553 302
  | 9 => .cut 50 4863 304
  | _ => default

def nodesPart4865 : ℕ → Node
  | 0 => .cut 73 300 4864
  | 1 => .cut 46 79 4865
  | 2 => .cut 5 4866 3
  | 3 => .cut 16 4867 22
  | 4 => .cut 80 1554 302
  | 5 => .cut 50 4869 304
  | 6 => .cut 73 300 4870
  | 7 => .cut 46 79 4871
  | 8 => .cut 5 4872 3
  | 9 => .cut 16 4873 22
  | _ => default

def nodesPart4875 : ℕ → Node
  | 0 => .cut 80 1555 302
  | 1 => .cut 50 4875 304
  | 2 => .cut 73 300 4876
  | 3 => .cut 46 79 4877
  | 4 => .cut 5 4878 3
  | 5 => .cut 16 4879 22
  | 6 => .cut 80 1556 302
  | 7 => .cut 50 4881 304
  | 8 => .cut 73 300 4882
  | _ => default

def nodesPart4884 : ℕ → Node
  | 0 => .cut 46 79 4883
  | 1 => .cut 5 4884 3
  | 2 => .cut 16 4885 22
  | 3 => .cut 80 1557 302
  | 4 => .cut 50 4887 304
  | 5 => .cut 73 300 4888
  | 6 => .cut 46 79 4889
  | 7 => .cut 5 4890 3
  | 8 => .cut 16 4891 22
  | 9 => .cut 80 1559 302
  | _ => default

def nodesPart4894 : ℕ → Node
  | 0 => .cut 50 4893 304
  | 1 => .cut 73 300 4894
  | 2 => .cut 46 79 4895
  | 3 => .cut 5 4896 3
  | 4 => .cut 16 4897 22
  | 5 => .cut 80 1565 302
  | 6 => .cut 50 4899 304
  | 7 => .cut 73 300 4900
  | 8 => .cut 46 79 4901
  | 9 => .cut 5 4902 3
  | _ => default

def nodesPart4904 : ℕ → Node
  | 0 => .cut 16 4903 22
  | 1 => .cut 80 1566 302
  | 2 => .cut 50 4905 304
  | 3 => .cut 73 300 4906
  | 4 => .cut 46 79 4907
  | 5 => .cut 5 4908 3
  | 6 => .cut 16 4909 22
  | 7 => .cut 80 1567 302
  | 8 => .cut 50 4911 304
  | 9 => .cut 73 300 4912
  | _ => default

def nodesPart4914 : ℕ → Node
  | 0 => .cut 46 79 4913
  | 1 => .cut 5 4914 3
  | 2 => .cut 16 4915 22
  | 3 => .cut 80 1568 302
  | 4 => .cut 50 4917 304
  | 5 => .cut 73 300 4918
  | 6 => .cut 46 79 4919
  | 7 => .cut 5 4920 3
  | 8 => .cut 16 4921 22
  | _ => default

def nodesPart4923 : ℕ → Node
  | 0 => .cut 80 1569 302
  | 1 => .cut 50 4923 304
  | 2 => .cut 73 300 4924
  | 3 => .cut 46 79 4925
  | 4 => .cut 5 4926 3
  | 5 => .cut 16 4927 22
  | 6 => .cut 80 1570 302
  | 7 => .cut 50 4929 304
  | 8 => .cut 73 300 4930
  | 9 => .cut 46 79 4931
  | _ => default

def nodesPart4933 : ℕ → Node
  | 0 => .cut 5 4932 3
  | 1 => .cut 16 4933 22
  | 2 => .cut 80 1571 302
  | 3 => .cut 50 4935 304
  | 4 => .cut 73 300 4936
  | 5 => .cut 46 79 4937
  | 6 => .cut 5 4938 3
  | 7 => .cut 16 4939 22
  | 8 => .cut 80 1573 302
  | 9 => .cut 50 4941 304
  | _ => default

def nodesPart4943 : ℕ → Node
  | 0 => .cut 73 300 4942
  | 1 => .cut 46 79 4943
  | 2 => .cut 5 4944 3
  | 3 => .cut 16 4945 22
  | 4 => .cut 80 1574 302
  | 5 => .cut 50 4947 304
  | 6 => .cut 73 300 4948
  | 7 => .cut 46 79 4949
  | 8 => .cut 5 4950 3
  | 9 => .cut 16 4951 22
  | _ => default

def nodes (i : ℕ) : Node := if i<2476 then (if i<1238 then (if i<619 then (if i<309 then (if i<154 then (if i<77 then (if i<38 then (if i<19 then (if i<9 then (nodesPart0 (i-0)) else (nodesPart9 (i-9))) else (if i<28 then (nodesPart19 (i-19)) else (nodesPart28 (i-28)))) else (if i<57 then (if i<47 then (nodesPart38 (i-38)) else (nodesPart47 (i-47))) else (if i<67 then (nodesPart57 (i-57)) else (nodesPart67 (i-67))))) else (if i<115 then (if i<96 then (if i<86 then (nodesPart77 (i-77)) else (nodesPart86 (i-86))) else (if i<105 then (nodesPart96 (i-96)) else (nodesPart105 (i-105)))) else (if i<134 then (if i<124 then (nodesPart115 (i-115)) else (nodesPart124 (i-124))) else (if i<144 then (nodesPart134 (i-134)) else (nodesPart144 (i-144)))))) else (if i<231 then (if i<192 then (if i<173 then (if i<163 then (nodesPart154 (i-154)) else (nodesPart163 (i-163))) else (if i<182 then (nodesPart173 (i-173)) else (nodesPart182 (i-182)))) else (if i<211 then (if i<201 then (nodesPart192 (i-192)) else (nodesPart201 (i-201))) else (if i<221 then (nodesPart211 (i-211)) else (nodesPart221 (i-221))))) else (if i<270 then (if i<250 then (if i<240 then (nodesPart231 (i-231)) else (nodesPart240 (i-240))) else (if i<260 then (nodesPart250 (i-250)) else (nodesPart260 (i-260)))) else (if i<289 then (if i<279 then (nodesPart270 (i-270)) else (nodesPart279 (i-279))) else (if i<299 then (nodesPart289 (i-289)) else (nodesPart299 (i-299))))))) else (if i<464 then (if i<386 then (if i<347 then (if i<328 then (if i<318 then (nodesPart309 (i-309)) else (nodesPart318 (i-318))) else (if i<337 then (nodesPart328 (i-328)) else (nodesPart337 (i-337)))) else (if i<366 then (if i<356 then (nodesPart347 (i-347)) else (nodesPart356 (i-356))) else (if i<376 then (nodesPart366 (i-366)) else (nodesPart376 (i-376))))) else (if i<425 then (if i<405 then (if i<395 then (nodesPart386 (i-386)) else (nodesPart395 (i-395))) else (if i<415 then (nodesPart405 (i-405)) else (nodesPart415 (i-415)))) else (if i<444 then (if i<434 then (nodesPart425 (i-425)) else (nodesPart434 (i-434))) else (if i<454 then (nodesPart444 (i-444)) else (nodesPart454 (i-454)))))) else (if i<541 then (if i<502 then (if i<483 then (if i<473 then (nodesPart464 (i-464)) else (nodesPart473 (i-473))) else (if i<492 then (nodesPart483 (i-483)) else (nodesPart492 (i-492)))) else (if i<521 then (if i<511 then (nodesPart502 (i-502)) else (nodesPart511 (i-511))) else (if i<531 then (nodesPart521 (i-521)) else (nodesPart531 (i-531))))) else (if i<580 then (if i<560 then (if i<550 then (nodesPart541 (i-541)) else (nodesPart550 (i-550))) else (if i<570 then (nodesPart560 (i-560)) else (nodesPart570 (i-570)))) else (if i<599 then (if i<589 then (nodesPart580 (i-580)) else (nodesPart589 (i-589))) else (if i<609 then (nodesPart599 (i-599)) else (nodesPart609 (i-609)))))))) else (if i<928 then (if i<773 then (if i<696 then (if i<657 then (if i<638 then (if i<628 then (nodesPart619 (i-619)) else (nodesPart628 (i-628))) else (if i<647 then (nodesPart638 (i-638)) else (nodesPart647 (i-647)))) else (if i<676 then (if i<666 then (nodesPart657 (i-657)) else (nodesPart666 (i-666))) else (if i<686 then (nodesPart676 (i-676)) else (nodesPart686 (i-686))))) else (if i<734 then (if i<715 then (if i<705 then (nodesPart696 (i-696)) else (nodesPart705 (i-705))) else (if i<724 then (nodesPart715 (i-715)) else (nodesPart724 (i-724)))) else (if i<753 then (if i<743 then (nodesPart734 (i-734)) else (nodesPart743 (i-743))) else (if i<763 then (nodesPart753 (i-753)) else (nodesPart763 (i-763)))))) else (if i<850 then (if i<811 then (if i<792 then (if i<782 then (nodesPart773 (i-773)) else (nodesPart782 (i-782))) else (if i<801 then (nodesPart792 (i-792)) else (nodesPart801 (i-801)))) else (if i<830 then (if i<820 then (nodesPart811 (i-811)) else (nodesPart820 (i-820))) else (if i<840 then (nodesPart830 (i-830)) else (nodesPart840 (i-840))))) else (if i<889 then (if i<869 then (if i<859 then (nodesPart850 (i-850)) else (nodesPart859 (i-859))) else (if i<879 then (nodesPart869 (i-869)) else (nodesPart879 (i-879)))) else (if i<908 then (if i<898 then (nodesPart889 (i-889)) else (nodesPart898 (i-898))) else (if i<918 then (nodesPart908 (i-908)) else (nodesPart918 (i-918))))))) else (if i<1083 then (if i<1005 then (if i<966 then (if i<947 then (if i<937 then (nodesPart928 (i-928)) else (nodesPart937 (i-937))) else (if i<956 then (nodesPart947 (i-947)) else (nodesPart956 (i-956)))) else (if i<985 then (if i<975 then (nodesPart966 (i-966)) else (nodesPart975 (i-975))) else (if i<995 then (nodesPart985 (i-985)) else (nodesPart995 (i-995))))) else (if i<1044 then (if i<1024 then (if i<1014 then (nodesPart1005 (i-1005)) else (nodesPart1014 (i-1014))) else (if i<1034 then (nodesPart1024 (i-1024)) else (nodesPart1034 (i-1034)))) else (if i<1063 then (if i<1053 then (nodesPart1044 (i-1044)) else (nodesPart1053 (i-1053))) else (if i<1073 then (nodesPart1063 (i-1063)) else (nodesPart1073 (i-1073)))))) else (if i<1160 then (if i<1121 then (if i<1102 then (if i<1092 then (nodesPart1083 (i-1083)) else (nodesPart1092 (i-1092))) else (if i<1111 then (nodesPart1102 (i-1102)) else (nodesPart1111 (i-1111)))) else (if i<1140 then (if i<1130 then (nodesPart1121 (i-1121)) else (nodesPart1130 (i-1130))) else (if i<1150 then (nodesPart1140 (i-1140)) else (nodesPart1150 (i-1150))))) else (if i<1199 then (if i<1179 then (if i<1169 then (nodesPart1160 (i-1160)) else (nodesPart1169 (i-1169))) else (if i<1189 then (nodesPart1179 (i-1179)) else (nodesPart1189 (i-1189)))) else (if i<1218 then (if i<1208 then (nodesPart1199 (i-1199)) else (nodesPart1208 (i-1208))) else (if i<1228 then (nodesPart1218 (i-1218)) else (nodesPart1228 (i-1228))))))))) else (if i<1857 then (if i<1547 then (if i<1392 then (if i<1315 then (if i<1276 then (if i<1257 then (if i<1247 then (nodesPart1238 (i-1238)) else (nodesPart1247 (i-1247))) else (if i<1266 then (nodesPart1257 (i-1257)) else (nodesPart1266 (i-1266)))) else (if i<1295 then (if i<1285 then (nodesPart1276 (i-1276)) else (nodesPart1285 (i-1285))) else (if i<1305 then (nodesPart1295 (i-1295)) else (nodesPart1305 (i-1305))))) else (if i<1353 then (if i<1334 then (if i<1324 then (nodesPart1315 (i-1315)) else (nodesPart1324 (i-1324))) else (if i<1343 then (nodesPart1334 (i-1334)) else (nodesPart1343 (i-1343)))) else (if i<1372 then (if i<1362 then (nodesPart1353 (i-1353)) else (nodesPart1362 (i-1362))) else (if i<1382 then (nodesPart1372 (i-1372)) else (nodesPart1382 (i-1382)))))) else (if i<1469 then (if i<1430 then (if i<1411 then (if i<1401 then (nodesPart1392 (i-1392)) else (nodesPart1401 (i-1401))) else (if i<1420 then (nodesPart1411 (i-1411)) else (nodesPart1420 (i-1420)))) else (if i<1449 then (if i<1439 then (nodesPart1430 (i-1430)) else (nodesPart1439 (i-1439))) else (if i<1459 then (nodesPart1449 (i-1449)) else (nodesPart1459 (i-1459))))) else (if i<1508 then (if i<1488 then (if i<1478 then (nodesPart1469 (i-1469)) else (nodesPart1478 (i-1478))) else (if i<1498 then (nodesPart1488 (i-1488)) else (nodesPart1498 (i-1498)))) else (if i<1527 then (if i<1517 then (nodesPart1508 (i-1508)) else (nodesPart1517 (i-1517))) else (if i<1537 then (nodesPart1527 (i-1527)) else (nodesPart1537 (i-1537))))))) else (if i<1702 then (if i<1624 then (if i<1585 then (if i<1566 then (if i<1556 then (nodesPart1547 (i-1547)) else (nodesPart1556 (i-1556))) else (if i<1575 then (nodesPart1566 (i-1566)) else (nodesPart1575 (i-1575)))) else (if i<1604 then (if i<1594 then (nodesPart1585 (i-1585)) else (nodesPart1594 (i-1594))) else (if i<1614 then (nodesPart1604 (i-1604)) else (nodesPart1614 (i-1614))))) else (if i<1663 then (if i<1643 then (if i<1633 then (nodesPart1624 (i-1624)) else (nodesPart1633 (i-1633))) else (if i<1653 then (nodesPart1643 (i-1643)) else (nodesPart1653 (i-1653)))) else (if i<1682 then (if i<1672 then (nodesPart1663 (i-1663)) else (nodesPart1672 (i-1672))) else (if i<1692 then (nodesPart1682 (i-1682)) else (nodesPart1692 (i-1692)))))) else (if i<1779 then (if i<1740 then (if i<1721 then (if i<1711 then (nodesPart1702 (i-1702)) else (nodesPart1711 (i-1711))) else (if i<1730 then (nodesPart1721 (i-1721)) else (nodesPart1730 (i-1730)))) else (if i<1759 then (if i<1749 then (nodesPart1740 (i-1740)) else (nodesPart1749 (i-1749))) else (if i<1769 then (nodesPart1759 (i-1759)) else (nodesPart1769 (i-1769))))) else (if i<1818 then (if i<1798 then (if i<1788 then (nodesPart1779 (i-1779)) else (nodesPart1788 (i-1788))) else (if i<1808 then (nodesPart1798 (i-1798)) else (nodesPart1808 (i-1808)))) else (if i<1837 then (if i<1827 then (nodesPart1818 (i-1818)) else (nodesPart1827 (i-1827))) else (if i<1847 then (nodesPart1837 (i-1837)) else (nodesPart1847 (i-1847)))))))) else (if i<2166 then (if i<2011 then (if i<1934 then (if i<1895 then (if i<1876 then (if i<1866 then (nodesPart1857 (i-1857)) else (nodesPart1866 (i-1866))) else (if i<1885 then (nodesPart1876 (i-1876)) else (nodesPart1885 (i-1885)))) else (if i<1914 then (if i<1904 then (nodesPart1895 (i-1895)) else (nodesPart1904 (i-1904))) else (if i<1924 then (nodesPart1914 (i-1914)) else (nodesPart1924 (i-1924))))) else (if i<1972 then (if i<1953 then (if i<1943 then (nodesPart1934 (i-1934)) else (nodesPart1943 (i-1943))) else (if i<1962 then (nodesPart1953 (i-1953)) else (nodesPart1962 (i-1962)))) else (if i<1991 then (if i<1981 then (nodesPart1972 (i-1972)) else (nodesPart1981 (i-1981))) else (if i<2001 then (nodesPart1991 (i-1991)) else (nodesPart2001 (i-2001)))))) else (if i<2088 then (if i<2049 then (if i<2030 then (if i<2020 then (nodesPart2011 (i-2011)) else (nodesPart2020 (i-2020))) else (if i<2039 then (nodesPart2030 (i-2030)) else (nodesPart2039 (i-2039)))) else (if i<2068 then (if i<2058 then (nodesPart2049 (i-2049)) else (nodesPart2058 (i-2058))) else (if i<2078 then (nodesPart2068 (i-2068)) else (nodesPart2078 (i-2078))))) else (if i<2127 then (if i<2107 then (if i<2097 then (nodesPart2088 (i-2088)) else (nodesPart2097 (i-2097))) else (if i<2117 then (nodesPart2107 (i-2107)) else (nodesPart2117 (i-2117)))) else (if i<2146 then (if i<2136 then (nodesPart2127 (i-2127)) else (nodesPart2136 (i-2136))) else (if i<2156 then (nodesPart2146 (i-2146)) else (nodesPart2156 (i-2156))))))) else (if i<2321 then (if i<2243 then (if i<2204 then (if i<2185 then (if i<2175 then (nodesPart2166 (i-2166)) else (nodesPart2175 (i-2175))) else (if i<2194 then (nodesPart2185 (i-2185)) else (nodesPart2194 (i-2194)))) else (if i<2223 then (if i<2213 then (nodesPart2204 (i-2204)) else (nodesPart2213 (i-2213))) else (if i<2233 then (nodesPart2223 (i-2223)) else (nodesPart2233 (i-2233))))) else (if i<2282 then (if i<2262 then (if i<2252 then (nodesPart2243 (i-2243)) else (nodesPart2252 (i-2252))) else (if i<2272 then (nodesPart2262 (i-2262)) else (nodesPart2272 (i-2272)))) else (if i<2301 then (if i<2291 then (nodesPart2282 (i-2282)) else (nodesPart2291 (i-2291))) else (if i<2311 then (nodesPart2301 (i-2301)) else (nodesPart2311 (i-2311)))))) else (if i<2398 then (if i<2359 then (if i<2340 then (if i<2330 then (nodesPart2321 (i-2321)) else (nodesPart2330 (i-2330))) else (if i<2349 then (nodesPart2340 (i-2340)) else (nodesPart2349 (i-2349)))) else (if i<2378 then (if i<2368 then (nodesPart2359 (i-2359)) else (nodesPart2368 (i-2368))) else (if i<2388 then (nodesPart2378 (i-2378)) else (nodesPart2388 (i-2388))))) else (if i<2437 then (if i<2417 then (if i<2407 then (nodesPart2398 (i-2398)) else (nodesPart2407 (i-2407))) else (if i<2427 then (nodesPart2417 (i-2417)) else (nodesPart2427 (i-2427)))) else (if i<2456 then (if i<2446 then (nodesPart2437 (i-2437)) else (nodesPart2446 (i-2446))) else (if i<2466 then (nodesPart2456 (i-2456)) else (nodesPart2466 (i-2466)))))))))) else (if i<3714 then (if i<3095 then (if i<2785 then (if i<2630 then (if i<2553 then (if i<2514 then (if i<2495 then (if i<2485 then (nodesPart2476 (i-2476)) else (nodesPart2485 (i-2485))) else (if i<2504 then (nodesPart2495 (i-2495)) else (nodesPart2504 (i-2504)))) else (if i<2533 then (if i<2523 then (nodesPart2514 (i-2514)) else (nodesPart2523 (i-2523))) else (if i<2543 then (nodesPart2533 (i-2533)) else (nodesPart2543 (i-2543))))) else (if i<2591 then (if i<2572 then (if i<2562 then (nodesPart2553 (i-2553)) else (nodesPart2562 (i-2562))) else (if i<2581 then (nodesPart2572 (i-2572)) else (nodesPart2581 (i-2581)))) else (if i<2610 then (if i<2600 then (nodesPart2591 (i-2591)) else (nodesPart2600 (i-2600))) else (if i<2620 then (nodesPart2610 (i-2610)) else (nodesPart2620 (i-2620)))))) else (if i<2707 then (if i<2668 then (if i<2649 then (if i<2639 then (nodesPart2630 (i-2630)) else (nodesPart2639 (i-2639))) else (if i<2658 then (nodesPart2649 (i-2649)) else (nodesPart2658 (i-2658)))) else (if i<2687 then (if i<2677 then (nodesPart2668 (i-2668)) else (nodesPart2677 (i-2677))) else (if i<2697 then (nodesPart2687 (i-2687)) else (nodesPart2697 (i-2697))))) else (if i<2746 then (if i<2726 then (if i<2716 then (nodesPart2707 (i-2707)) else (nodesPart2716 (i-2716))) else (if i<2736 then (nodesPart2726 (i-2726)) else (nodesPart2736 (i-2736)))) else (if i<2765 then (if i<2755 then (nodesPart2746 (i-2746)) else (nodesPart2755 (i-2755))) else (if i<2775 then (nodesPart2765 (i-2765)) else (nodesPart2775 (i-2775))))))) else (if i<2940 then (if i<2862 then (if i<2823 then (if i<2804 then (if i<2794 then (nodesPart2785 (i-2785)) else (nodesPart2794 (i-2794))) else (if i<2813 then (nodesPart2804 (i-2804)) else (nodesPart2813 (i-2813)))) else (if i<2842 then (if i<2832 then (nodesPart2823 (i-2823)) else (nodesPart2832 (i-2832))) else (if i<2852 then (nodesPart2842 (i-2842)) else (nodesPart2852 (i-2852))))) else (if i<2901 then (if i<2881 then (if i<2871 then (nodesPart2862 (i-2862)) else (nodesPart2871 (i-2871))) else (if i<2891 then (nodesPart2881 (i-2881)) else (nodesPart2891 (i-2891)))) else (if i<2920 then (if i<2910 then (nodesPart2901 (i-2901)) else (nodesPart2910 (i-2910))) else (if i<2930 then (nodesPart2920 (i-2920)) else (nodesPart2930 (i-2930)))))) else (if i<3017 then (if i<2978 then (if i<2959 then (if i<2949 then (nodesPart2940 (i-2940)) else (nodesPart2949 (i-2949))) else (if i<2968 then (nodesPart2959 (i-2959)) else (nodesPart2968 (i-2968)))) else (if i<2997 then (if i<2987 then (nodesPart2978 (i-2978)) else (nodesPart2987 (i-2987))) else (if i<3007 then (nodesPart2997 (i-2997)) else (nodesPart3007 (i-3007))))) else (if i<3056 then (if i<3036 then (if i<3026 then (nodesPart3017 (i-3017)) else (nodesPart3026 (i-3026))) else (if i<3046 then (nodesPart3036 (i-3036)) else (nodesPart3046 (i-3046)))) else (if i<3075 then (if i<3065 then (nodesPart3056 (i-3056)) else (nodesPart3065 (i-3065))) else (if i<3085 then (nodesPart3075 (i-3075)) else (nodesPart3085 (i-3085)))))))) else (if i<3404 then (if i<3249 then (if i<3172 then (if i<3133 then (if i<3114 then (if i<3104 then (nodesPart3095 (i-3095)) else (nodesPart3104 (i-3104))) else (if i<3123 then (nodesPart3114 (i-3114)) else (nodesPart3123 (i-3123)))) else (if i<3152 then (if i<3142 then (nodesPart3133 (i-3133)) else (nodesPart3142 (i-3142))) else (if i<3162 then (nodesPart3152 (i-3152)) else (nodesPart3162 (i-3162))))) else (if i<3210 then (if i<3191 then (if i<3181 then (nodesPart3172 (i-3172)) else (nodesPart3181 (i-3181))) else (if i<3200 then (nodesPart3191 (i-3191)) else (nodesPart3200 (i-3200)))) else (if i<3229 then (if i<3219 then (nodesPart3210 (i-3210)) else (nodesPart3219 (i-3219))) else (if i<3239 then (nodesPart3229 (i-3229)) else (nodesPart3239 (i-3239)))))) else (if i<3326 then (if i<3287 then (if i<3268 then (if i<3258 then (nodesPart3249 (i-3249)) else (nodesPart3258 (i-3258))) else (if i<3277 then (nodesPart3268 (i-3268)) else (nodesPart3277 (i-3277)))) else (if i<3306 then (if i<3296 then (nodesPart3287 (i-3287)) else (nodesPart3296 (i-3296))) else (if i<3316 then (nodesPart3306 (i-3306)) else (nodesPart3316 (i-3316))))) else (if i<3365 then (if i<3345 then (if i<3335 then (nodesPart3326 (i-3326)) else (nodesPart3335 (i-3335))) else (if i<3355 then (nodesPart3345 (i-3345)) else (nodesPart3355 (i-3355)))) else (if i<3384 then (if i<3374 then (nodesPart3365 (i-3365)) else (nodesPart3374 (i-3374))) else (if i<3394 then (nodesPart3384 (i-3384)) else (nodesPart3394 (i-3394))))))) else (if i<3559 then (if i<3481 then (if i<3442 then (if i<3423 then (if i<3413 then (nodesPart3404 (i-3404)) else (nodesPart3413 (i-3413))) else (if i<3432 then (nodesPart3423 (i-3423)) else (nodesPart3432 (i-3432)))) else (if i<3461 then (if i<3451 then (nodesPart3442 (i-3442)) else (nodesPart3451 (i-3451))) else (if i<3471 then (nodesPart3461 (i-3461)) else (nodesPart3471 (i-3471))))) else (if i<3520 then (if i<3500 then (if i<3490 then (nodesPart3481 (i-3481)) else (nodesPart3490 (i-3490))) else (if i<3510 then (nodesPart3500 (i-3500)) else (nodesPart3510 (i-3510)))) else (if i<3539 then (if i<3529 then (nodesPart3520 (i-3520)) else (nodesPart3529 (i-3529))) else (if i<3549 then (nodesPart3539 (i-3539)) else (nodesPart3549 (i-3549)))))) else (if i<3636 then (if i<3597 then (if i<3578 then (if i<3568 then (nodesPart3559 (i-3559)) else (nodesPart3568 (i-3568))) else (if i<3587 then (nodesPart3578 (i-3578)) else (nodesPart3587 (i-3587)))) else (if i<3616 then (if i<3606 then (nodesPart3597 (i-3597)) else (nodesPart3606 (i-3606))) else (if i<3626 then (nodesPart3616 (i-3616)) else (nodesPart3626 (i-3626))))) else (if i<3675 then (if i<3655 then (if i<3645 then (nodesPart3636 (i-3636)) else (nodesPart3645 (i-3645))) else (if i<3665 then (nodesPart3655 (i-3655)) else (nodesPart3665 (i-3665)))) else (if i<3694 then (if i<3684 then (nodesPart3675 (i-3675)) else (nodesPart3684 (i-3684))) else (if i<3704 then (nodesPart3694 (i-3694)) else (nodesPart3704 (i-3704))))))))) else (if i<4333 then (if i<4023 then (if i<3868 then (if i<3791 then (if i<3752 then (if i<3733 then (if i<3723 then (nodesPart3714 (i-3714)) else (nodesPart3723 (i-3723))) else (if i<3742 then (nodesPart3733 (i-3733)) else (nodesPart3742 (i-3742)))) else (if i<3771 then (if i<3761 then (nodesPart3752 (i-3752)) else (nodesPart3761 (i-3761))) else (if i<3781 then (nodesPart3771 (i-3771)) else (nodesPart3781 (i-3781))))) else (if i<3829 then (if i<3810 then (if i<3800 then (nodesPart3791 (i-3791)) else (nodesPart3800 (i-3800))) else (if i<3819 then (nodesPart3810 (i-3810)) else (nodesPart3819 (i-3819)))) else (if i<3848 then (if i<3838 then (nodesPart3829 (i-3829)) else (nodesPart3838 (i-3838))) else (if i<3858 then (nodesPart3848 (i-3848)) else (nodesPart3858 (i-3858)))))) else (if i<3945 then (if i<3906 then (if i<3887 then (if i<3877 then (nodesPart3868 (i-3868)) else (nodesPart3877 (i-3877))) else (if i<3896 then (nodesPart3887 (i-3887)) else (nodesPart3896 (i-3896)))) else (if i<3925 then (if i<3915 then (nodesPart3906 (i-3906)) else (nodesPart3915 (i-3915))) else (if i<3935 then (nodesPart3925 (i-3925)) else (nodesPart3935 (i-3935))))) else (if i<3984 then (if i<3964 then (if i<3954 then (nodesPart3945 (i-3945)) else (nodesPart3954 (i-3954))) else (if i<3974 then (nodesPart3964 (i-3964)) else (nodesPart3974 (i-3974)))) else (if i<4003 then (if i<3993 then (nodesPart3984 (i-3984)) else (nodesPart3993 (i-3993))) else (if i<4013 then (nodesPart4003 (i-4003)) else (nodesPart4013 (i-4013))))))) else (if i<4178 then (if i<4100 then (if i<4061 then (if i<4042 then (if i<4032 then (nodesPart4023 (i-4023)) else (nodesPart4032 (i-4032))) else (if i<4051 then (nodesPart4042 (i-4042)) else (nodesPart4051 (i-4051)))) else (if i<4080 then (if i<4070 then (nodesPart4061 (i-4061)) else (nodesPart4070 (i-4070))) else (if i<4090 then (nodesPart4080 (i-4080)) else (nodesPart4090 (i-4090))))) else (if i<4139 then (if i<4119 then (if i<4109 then (nodesPart4100 (i-4100)) else (nodesPart4109 (i-4109))) else (if i<4129 then (nodesPart4119 (i-4119)) else (nodesPart4129 (i-4129)))) else (if i<4158 then (if i<4148 then (nodesPart4139 (i-4139)) else (nodesPart4148 (i-4148))) else (if i<4168 then (nodesPart4158 (i-4158)) else (nodesPart4168 (i-4168)))))) else (if i<4255 then (if i<4216 then (if i<4197 then (if i<4187 then (nodesPart4178 (i-4178)) else (nodesPart4187 (i-4187))) else (if i<4206 then (nodesPart4197 (i-4197)) else (nodesPart4206 (i-4206)))) else (if i<4235 then (if i<4225 then (nodesPart4216 (i-4216)) else (nodesPart4225 (i-4225))) else (if i<4245 then (nodesPart4235 (i-4235)) else (nodesPart4245 (i-4245))))) else (if i<4294 then (if i<4274 then (if i<4264 then (nodesPart4255 (i-4255)) else (nodesPart4264 (i-4264))) else (if i<4284 then (nodesPart4274 (i-4274)) else (nodesPart4284 (i-4284)))) else (if i<4313 then (if i<4303 then (nodesPart4294 (i-4294)) else (nodesPart4303 (i-4303))) else (if i<4323 then (nodesPart4313 (i-4313)) else (nodesPart4323 (i-4323)))))))) else (if i<4643 then (if i<4488 then (if i<4410 then (if i<4371 then (if i<4352 then (if i<4342 then (nodesPart4333 (i-4333)) else (nodesPart4342 (i-4342))) else (if i<4361 then (nodesPart4352 (i-4352)) else (nodesPart4361 (i-4361)))) else (if i<4390 then (if i<4380 then (nodesPart4371 (i-4371)) else (nodesPart4380 (i-4380))) else (if i<4400 then (nodesPart4390 (i-4390)) else (nodesPart4400 (i-4400))))) else (if i<4449 then (if i<4429 then (if i<4419 then (nodesPart4410 (i-4410)) else (nodesPart4419 (i-4419))) else (if i<4439 then (nodesPart4429 (i-4429)) else (nodesPart4439 (i-4439)))) else (if i<4468 then (if i<4458 then (nodesPart4449 (i-4449)) else (nodesPart4458 (i-4458))) else (if i<4478 then (nodesPart4468 (i-4468)) else (nodesPart4478 (i-4478)))))) else (if i<4565 then (if i<4526 then (if i<4507 then (if i<4497 then (nodesPart4488 (i-4488)) else (nodesPart4497 (i-4497))) else (if i<4516 then (nodesPart4507 (i-4507)) else (nodesPart4516 (i-4516)))) else (if i<4545 then (if i<4535 then (nodesPart4526 (i-4526)) else (nodesPart4535 (i-4535))) else (if i<4555 then (nodesPart4545 (i-4545)) else (nodesPart4555 (i-4555))))) else (if i<4604 then (if i<4584 then (if i<4574 then (nodesPart4565 (i-4565)) else (nodesPart4574 (i-4574))) else (if i<4594 then (nodesPart4584 (i-4584)) else (nodesPart4594 (i-4594)))) else (if i<4623 then (if i<4613 then (nodesPart4604 (i-4604)) else (nodesPart4613 (i-4613))) else (if i<4633 then (nodesPart4623 (i-4623)) else (nodesPart4633 (i-4633))))))) else (if i<4798 then (if i<4720 then (if i<4681 then (if i<4662 then (if i<4652 then (nodesPart4643 (i-4643)) else (nodesPart4652 (i-4652))) else (if i<4671 then (nodesPart4662 (i-4662)) else (nodesPart4671 (i-4671)))) else (if i<4700 then (if i<4690 then (nodesPart4681 (i-4681)) else (nodesPart4690 (i-4690))) else (if i<4710 then (nodesPart4700 (i-4700)) else (nodesPart4710 (i-4710))))) else (if i<4759 then (if i<4739 then (if i<4729 then (nodesPart4720 (i-4720)) else (nodesPart4729 (i-4729))) else (if i<4749 then (nodesPart4739 (i-4739)) else (nodesPart4749 (i-4749)))) else (if i<4778 then (if i<4768 then (nodesPart4759 (i-4759)) else (nodesPart4768 (i-4768))) else (if i<4788 then (nodesPart4778 (i-4778)) else (nodesPart4788 (i-4788)))))) else (if i<4875 then (if i<4836 then (if i<4817 then (if i<4807 then (nodesPart4798 (i-4798)) else (nodesPart4807 (i-4807))) else (if i<4826 then (nodesPart4817 (i-4817)) else (nodesPart4826 (i-4826)))) else (if i<4855 then (if i<4845 then (nodesPart4836 (i-4836)) else (nodesPart4845 (i-4845))) else (if i<4865 then (nodesPart4855 (i-4855)) else (nodesPart4865 (i-4865))))) else (if i<4914 then (if i<4894 then (if i<4884 then (nodesPart4875 (i-4875)) else (nodesPart4884 (i-4884))) else (if i<4904 then (nodesPart4894 (i-4894)) else (nodesPart4904 (i-4904)))) else (if i<4933 then (if i<4923 then (nodesPart4914 (i-4914)) else (nodesPart4923 (i-4923))) else (if i<4943 then (nodesPart4933 (i-4933)) else (nodesPart4943 (i-4943))))))))))
def roots1Part0 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 6
  | 3 => 11
  | 4 => 18
  | 5 => 0
  | 6 => 23
  | 7 => 0
  | _ => default

def roots1Part8 : ℕ → ℕ
  | 0 => 30
  | 1 => 0
  | 2 => 0
  | 3 => 37
  | 4 => 40
  | 5 => 0
  | 6 => 0
  | 7 => 45
  | 8 => 0
  | _ => default

def roots1Part17 : ℕ → ℕ
  | 0 => 50
  | 1 => 0
  | 2 => 55
  | 3 => 60
  | 4 => 63
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part25 : ℕ → ℕ
  | 0 => 0
  | 1 => 64
  | 2 => 0
  | 3 => 0
  | 4 => 68
  | 5 => 53
  | 6 => 72
  | 7 => 73
  | 8 => 75
  | _ => default

def roots1Part34 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 43
  | 3 => 76
  | 4 => 77
  | 5 => 78
  | 6 => 89
  | 7 => 0
  | _ => default

def roots1Part42 : ℕ → ℕ
  | 0 => 0
  | 1 => 90
  | 2 => 0
  | 3 => 0
  | 4 => 95
  | 5 => 0
  | 6 => 0
  | 7 => 104
  | 8 => 105
  | _ => default

def roots1Part51 : ℕ → ℕ
  | 0 => 106
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 107
  | 5 => 0
  | 6 => 43
  | 7 => 108
  | 8 => 0
  | _ => default

def roots1Part60 : ℕ → ℕ
  | 0 => 67
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 53
  | 5 => 112
  | 6 => 113
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part69 : ℕ → ℕ
  | 0 => 114
  | 1 => 40
  | 2 => 119
  | 3 => 120
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part77 : ℕ → ℕ
  | 0 => 9
  | 1 => 121
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 122
  | 7 => 58
  | 8 => 0
  | _ => default

def roots1Part86 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 123
  | 4 => 128
  | 5 => 129
  | 6 => 137
  | 7 => 0
  | _ => default

def roots1Part94 : ℕ → ℕ
  | 0 => 138
  | 1 => 0
  | 2 => 142
  | 3 => 40
  | 4 => 146
  | 5 => 43
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part103 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 152
  | 6 => 53
  | 7 => 153
  | _ => default

def roots1Part111 : ℕ → ℕ
  | 0 => 154
  | 1 => 0
  | 2 => 155
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 156
  | 7 => 0
  | 8 => 63
  | _ => default

def roots1Part120 : ℕ → ℕ
  | 0 => 53
  | 1 => 0
  | 2 => 0
  | 3 => 157
  | 4 => 158
  | 5 => 159
  | 6 => 0
  | 7 => 0
  | 8 => 160
  | _ => default

def roots1Part129 : ℕ → ℕ
  | 0 => 166
  | 1 => 67
  | 2 => 0
  | 3 => 0
  | 4 => 168
  | 5 => 169
  | 6 => 0
  | 7 => 170
  | 8 => 0
  | _ => default

def roots1Part138 : ℕ → ℕ
  | 0 => 171
  | 1 => 172
  | 2 => 0
  | 3 => 0
  | 4 => 176
  | 5 => 0
  | 6 => 0
  | 7 => 177
  | _ => default

def roots1Part146 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 178
  | 3 => 179
  | 4 => 180
  | 5 => 40
  | 6 => 0
  | 7 => 0
  | 8 => 53
  | _ => default

def roots1Part155 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 181
  | 3 => 0
  | 4 => 0
  | 5 => 182
  | 6 => 0
  | 7 => 43
  | _ => default

def roots1Part163 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 53
  | 3 => 0
  | 4 => 191
  | 5 => 71
  | 6 => 192
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part172 : ℕ → ℕ
  | 0 => 193
  | 1 => 194
  | 2 => 0
  | 3 => 0
  | 4 => 199
  | 5 => 200
  | 6 => 201
  | 7 => 0
  | _ => default

def roots1Part180 : ℕ → ℕ
  | 0 => 202
  | 1 => 0
  | 2 => 0
  | 3 => 206
  | 4 => 211
  | 5 => 212
  | 6 => 0
  | 7 => 63
  | 8 => 0
  | _ => default

def roots1Part189 : ℕ → ℕ
  | 0 => 213
  | 1 => 0
  | 2 => 214
  | 3 => 215
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part198 : ℕ → ℕ
  | 0 => 0
  | 1 => 216
  | 2 => 67
  | 3 => 0
  | 4 => 217
  | 5 => 0
  | 6 => 218
  | 7 => 0
  | 8 => 43
  | _ => default

def roots1Part207 : ℕ → ℕ
  | 0 => 0
  | 1 => 67
  | 2 => 219
  | 3 => 53
  | 4 => 0
  | 5 => 220
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part215 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 221
  | 3 => 222
  | 4 => 223
  | 5 => 224
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part224 : ℕ → ℕ
  | 0 => 0
  | 1 => 63
  | 2 => 0
  | 3 => 225
  | 4 => 230
  | 5 => 231
  | 6 => 0
  | 7 => 233
  | _ => default

def roots1Part232 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 234
  | 4 => 235
  | 5 => 0
  | 6 => 0
  | 7 => 236
  | 8 => 63
  | _ => default

def roots1Part241 : ℕ → ℕ
  | 0 => 237
  | 1 => 238
  | 2 => 239
  | 3 => 53
  | 4 => 0
  | 5 => 0
  | 6 => 244
  | 7 => 43
  | _ => default

def roots1Part249 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 253
  | 4 => 254
  | 5 => 0
  | 6 => 53
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part258 : ℕ → ℕ
  | 0 => 0
  | 1 => 255
  | 2 => 256
  | 3 => 0
  | 4 => 257
  | 5 => 258
  | 6 => 0
  | 7 => 0
  | 8 => 262
  | _ => default

def roots1Part267 : ℕ → ℕ
  | 0 => 263
  | 1 => 0
  | 2 => 43
  | 3 => 67
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 264
  | 8 => 0
  | _ => default

def roots1Part276 : ℕ → ℕ
  | 0 => 58
  | 1 => 0
  | 2 => 265
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 267
  | 7 => 268
  | _ => default

def roots1Part284 : ℕ → ℕ
  | 0 => 0
  | 1 => 272
  | 2 => 273
  | 3 => 0
  | 4 => 0
  | 5 => 53
  | 6 => 43
  | 7 => 0
  | 8 => 279
  | _ => default

def roots1Part293 : ℕ → ℕ
  | 0 => 280
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 288
  | 5 => 0
  | 6 => 0
  | 7 => 53
  | _ => default

def roots1Part301 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 293
  | 4 => 71
  | 5 => 0
  | 6 => 0
  | 7 => 294
  | 8 => 295
  | _ => default

def roots1Part310 : ℕ → ℕ
  | 0 => 299
  | 1 => 43
  | 2 => 309
  | 3 => 313
  | 4 => 0
  | 5 => 0
  | 6 => 314
  | 7 => 315
  | _ => default

def roots1Part318 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 316
  | 4 => 0
  | 5 => 317
  | 6 => 71
  | 7 => 321
  | 8 => 0
  | _ => default

def roots1Part327 : ℕ → ℕ
  | 0 => 323
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 43
  | 6 => 324
  | 7 => 53
  | 8 => 328
  | _ => default

def roots1Part336 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 329
  | 5 => 0
  | 6 => 334
  | 7 => 335
  | 8 => 40
  | _ => default

def roots1Part345 : ℕ → ℕ
  | 0 => 336
  | 1 => 337
  | 2 => 0
  | 3 => 40
  | 4 => 0
  | 5 => 9
  | 6 => 0
  | 7 => 341
  | _ => default

def roots1Part353 : ℕ → ℕ
  | 0 => 342
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 343
  | 8 => 344
  | _ => default

def roots1Part362 : ℕ → ℕ
  | 0 => 0
  | 1 => 58
  | 2 => 0
  | 3 => 354
  | 4 => 0
  | 5 => 355
  | 6 => 0
  | 7 => 356
  | _ => default

def roots1Part370 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 360
  | 3 => 0
  | 4 => 43
  | 5 => 361
  | 6 => 63
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part379 : ℕ → ℕ
  | 0 => 53
  | 1 => 367
  | 2 => 0
  | 3 => 0
  | 4 => 368
  | 5 => 373
  | 6 => 374
  | 7 => 0
  | _ => default

def roots1Part387 : ℕ → ℕ
  | 0 => 375
  | 1 => 0
  | 2 => 0
  | 3 => 376
  | 4 => 377
  | 5 => 382
  | 6 => 0
  | 7 => 0
  | 8 => 43
  | _ => default

def roots1Part396 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 383
  | 3 => 0
  | 4 => 0
  | 5 => 384
  | 6 => 40
  | 7 => 385
  | 8 => 386
  | _ => default

def roots1Part405 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 387
  | 3 => 0
  | 4 => 0
  | 5 => 388
  | 6 => 0
  | 7 => 0
  | 8 => 53
  | _ => default

def roots1Part414 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 43
  | 3 => 0
  | 4 => 389
  | 5 => 393
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part422 : ℕ → ℕ
  | 0 => 398
  | 1 => 71
  | 2 => 53
  | 3 => 0
  | 4 => 0
  | 5 => 399
  | 6 => 400
  | 7 => 40
  | 8 => 0
  | _ => default

def roots1Part431 : ℕ → ℕ
  | 0 => 0
  | 1 => 406
  | 2 => 408
  | 3 => 0
  | 4 => 412
  | 5 => 0
  | 6 => 413
  | 7 => 0
  | _ => default

def roots1Part439 : ℕ → ℕ
  | 0 => 417
  | 1 => 0
  | 2 => 418
  | 3 => 419
  | 4 => 420
  | 5 => 421
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part448 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 422
  | 6 => 423
  | 7 => 424
  | _ => default

def roots1Part456 : ℕ → ℕ
  | 0 => 40
  | 1 => 0
  | 2 => 53
  | 3 => 0
  | 4 => 425
  | 5 => 426
  | 6 => 427
  | 7 => 428
  | 8 => 0
  | _ => default

def roots1Part465 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 429
  | 4 => 430
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part474 : ℕ → ℕ
  | 0 => 431
  | 1 => 432
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 67
  | 7 => 43
  | 8 => 63
  | _ => default

def roots1Part483 : ℕ → ℕ
  | 0 => 48
  | 1 => 0
  | 2 => 0
  | 3 => 433
  | 4 => 434
  | 5 => 435
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part491 : ℕ → ℕ
  | 0 => 0
  | 1 => 437
  | 2 => 0
  | 3 => 438
  | 4 => 446
  | 5 => 0
  | 6 => 447
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part500 : ℕ → ℕ
  | 0 => 0
  | 1 => 451
  | 2 => 43
  | 3 => 53
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part509 : ℕ → ℕ
  | 0 => 452
  | 1 => 0
  | 2 => 0
  | 3 => 453
  | 4 => 457
  | 5 => 53
  | 6 => 458
  | 7 => 466
  | 8 => 0
  | _ => default

def roots1Part518 : ℕ → ℕ
  | 0 => 0
  | 1 => 467
  | 2 => 468
  | 3 => 471
  | 4 => 472
  | 5 => 43
  | 6 => 0
  | 7 => 0
  | _ => default

def roots1Part526 : ℕ → ℕ
  | 0 => 473
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 474
  | 6 => 475
  | 7 => 40
  | 8 => 0
  | _ => default

def roots1Part535 : ℕ → ℕ
  | 0 => 476
  | 1 => 0
  | 2 => 477
  | 3 => 0
  | 4 => 0
  | 5 => 478
  | 6 => 479
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1Part544 : ℕ → ℕ
  | 0 => 63
  | 1 => 0
  | 2 => 480
  | 3 => 0
  | 4 => 481
  | 5 => 482
  | 6 => 483
  | 7 => 0
  | 8 => 0
  | _ => default

def roots1 (i : ℕ) : ℕ := if i<276 then (if i<138 then (if i<69 then (if i<34 then (if i<17 then (if i<8 then (roots1Part0 (i-0)) else (roots1Part8 (i-8))) else (if i<25 then (roots1Part17 (i-17)) else (roots1Part25 (i-25)))) else (if i<51 then (if i<42 then (roots1Part34 (i-34)) else (roots1Part42 (i-42))) else (if i<60 then (roots1Part51 (i-51)) else (roots1Part60 (i-60))))) else (if i<103 then (if i<86 then (if i<77 then (roots1Part69 (i-69)) else (roots1Part77 (i-77))) else (if i<94 then (roots1Part86 (i-86)) else (roots1Part94 (i-94)))) else (if i<120 then (if i<111 then (roots1Part103 (i-103)) else (roots1Part111 (i-111))) else (if i<129 then (roots1Part120 (i-120)) else (roots1Part129 (i-129)))))) else (if i<207 then (if i<172 then (if i<155 then (if i<146 then (roots1Part138 (i-138)) else (roots1Part146 (i-146))) else (if i<163 then (roots1Part155 (i-155)) else (roots1Part163 (i-163)))) else (if i<189 then (if i<180 then (roots1Part172 (i-172)) else (roots1Part180 (i-180))) else (if i<198 then (roots1Part189 (i-189)) else (roots1Part198 (i-198))))) else (if i<241 then (if i<224 then (if i<215 then (roots1Part207 (i-207)) else (roots1Part215 (i-215))) else (if i<232 then (roots1Part224 (i-224)) else (roots1Part232 (i-232)))) else (if i<258 then (if i<249 then (roots1Part241 (i-241)) else (roots1Part249 (i-249))) else (if i<267 then (roots1Part258 (i-258)) else (roots1Part267 (i-267))))))) else (if i<414 then (if i<345 then (if i<310 then (if i<293 then (if i<284 then (roots1Part276 (i-276)) else (roots1Part284 (i-284))) else (if i<301 then (roots1Part293 (i-293)) else (roots1Part301 (i-301)))) else (if i<327 then (if i<318 then (roots1Part310 (i-310)) else (roots1Part318 (i-318))) else (if i<336 then (roots1Part327 (i-327)) else (roots1Part336 (i-336))))) else (if i<379 then (if i<362 then (if i<353 then (roots1Part345 (i-345)) else (roots1Part353 (i-353))) else (if i<370 then (roots1Part362 (i-362)) else (roots1Part370 (i-370)))) else (if i<396 then (if i<387 then (roots1Part379 (i-379)) else (roots1Part387 (i-387))) else (if i<405 then (roots1Part396 (i-396)) else (roots1Part405 (i-405)))))) else (if i<483 then (if i<448 then (if i<431 then (if i<422 then (roots1Part414 (i-414)) else (roots1Part422 (i-422))) else (if i<439 then (roots1Part431 (i-431)) else (roots1Part439 (i-439)))) else (if i<465 then (if i<456 then (roots1Part448 (i-448)) else (roots1Part456 (i-456))) else (if i<474 then (roots1Part465 (i-465)) else (roots1Part474 (i-474))))) else (if i<518 then (if i<500 then (if i<491 then (roots1Part483 (i-483)) else (roots1Part491 (i-491))) else (if i<509 then (roots1Part500 (i-500)) else (roots1Part509 (i-509)))) else (if i<535 then (if i<526 then (roots1Part518 (i-518)) else (roots1Part526 (i-526))) else (if i<544 then (roots1Part535 (i-535)) else (roots1Part544 (i-544)))))))
def roots2Part0 : ℕ → ℕ
  | 0 => 1580
  | 1 => 1586
  | 2 => 1592
  | 3 => 1598
  | 4 => 1604
  | 5 => 1610
  | 6 => 1616
  | 7 => 1622
  | 8 => 1628
  | 9 => 1634
  | 10 => 1640
  | 11 => 1646
  | 12 => 1652
  | 13 => 1658
  | 14 => 1664
  | 15 => 1670
  | _ => default

def roots2Part16 : ℕ → ℕ
  | 0 => 1676
  | 1 => 1682
  | 2 => 1688
  | 3 => 1694
  | 4 => 1700
  | 5 => 1706
  | 6 => 1712
  | 7 => 1718
  | _ => default

def roots2Part24 : ℕ → ℕ
  | 0 => 1724
  | 1 => 1730
  | 2 => 1736
  | 3 => 1742
  | 4 => 1748
  | 5 => 1754
  | 6 => 1610
  | 7 => 1616
  | 8 => 1760
  | _ => default

def roots2Part33 : ℕ → ℕ
  | 0 => 1766
  | 1 => 1634
  | 2 => 1772
  | 3 => 1706
  | 4 => 1778
  | 5 => 1784
  | 6 => 1790
  | 7 => 1796
  | 8 => 1598
  | 9 => 1802
  | 10 => 1808
  | 11 => 1814
  | 12 => 1820
  | 13 => 1826
  | 14 => 1832
  | 15 => 1718
  | _ => default

def roots2Part49 : ℕ → ℕ
  | 0 => 1838
  | 1 => 1844
  | 2 => 1850
  | 3 => 1856
  | 4 => 1862
  | 5 => 1868
  | 6 => 1610
  | 7 => 1598
  | _ => default

def roots2Part57 : ℕ → ℕ
  | 0 => 1874
  | 1 => 1808
  | 2 => 1880
  | 3 => 1640
  | 4 => 1886
  | 5 => 1892
  | 6 => 1898
  | 7 => 1904
  | 8 => 1910
  | _ => default

def roots2Part66 : ℕ → ℕ
  | 0 => 1916
  | 1 => 1754
  | 2 => 1670
  | 3 => 1922
  | 4 => 1928
  | 5 => 1934
  | 6 => 1940
  | 7 => 1808
  | 8 => 1946
  | 9 => 1952
  | 10 => 1958
  | 11 => 1964
  | 12 => 1970
  | 13 => 1868
  | 14 => 1610
  | 15 => 1976
  | _ => default

def roots2Part82 : ℕ → ℕ
  | 0 => 1754
  | 1 => 1670
  | 2 => 1676
  | 3 => 1982
  | 4 => 1988
  | 5 => 1994
  | 6 => 2000
  | 7 => 2006
  | _ => default

def roots2Part90 : ℕ → ℕ
  | 0 => 2012
  | 1 => 2018
  | 2 => 2024
  | 3 => 2030
  | 4 => 2036
  | 5 => 2042
  | 6 => 2048
  | 7 => 1754
  | 8 => 1718
  | _ => default

def roots2Part99 : ℕ → ℕ
  | 0 => 1676
  | 1 => 2054
  | 2 => 2060
  | 3 => 2066
  | 4 => 2072
  | 5 => 1868
  | 6 => 1610
  | 7 => 2078
  | 8 => 2084
  | 9 => 1928
  | 10 => 1598
  | 11 => 2090
  | 12 => 1808
  | 13 => 2096
  | 14 => 1898
  | 15 => 2102
  | _ => default

def roots2Part115 : ℕ → ℕ
  | 0 => 2108
  | 1 => 2114
  | 2 => 2120
  | 3 => 2126
  | 4 => 2132
  | 5 => 2138
  | 6 => 2144
  | 7 => 2150
  | _ => default

def roots2Part123 : ℕ → ℕ
  | 0 => 1718
  | 1 => 1598
  | 2 => 2156
  | 3 => 1808
  | 4 => 2162
  | 5 => 2168
  | 6 => 1868
  | 7 => 1610
  | 8 => 1616
  | _ => default

def roots2Part132 : ℕ → ℕ
  | 0 => 2174
  | 1 => 2180
  | 2 => 2186
  | 3 => 1754
  | 4 => 1670
  | 5 => 1676
  | 6 => 2192
  | 7 => 1598
  | 8 => 2198
  | 9 => 2204
  | 10 => 2210
  | 11 => 2216
  | 12 => 2222
  | 13 => 2228
  | 14 => 2234
  | 15 => 2240
  | _ => default

def roots2Part148 : ℕ → ℕ
  | 0 => 1718
  | 1 => 2246
  | 2 => 1754
  | 3 => 2252
  | 4 => 2258
  | 5 => 2264
  | 6 => 1868
  | 7 => 1610
  | _ => default

def roots2Part156 : ℕ → ℕ
  | 0 => 1616
  | 1 => 1706
  | 2 => 2270
  | 3 => 2276
  | 4 => 1640
  | 5 => 1634
  | 6 => 1640
  | 7 => 2282
  | 8 => 2288
  | _ => default

def roots2Part165 : ℕ → ℕ
  | 0 => 1754
  | 1 => 2294
  | 2 => 2300
  | 3 => 2306
  | 4 => 2312
  | 5 => 1688
  | 6 => 2318
  | 7 => 1706
  | 8 => 1718
  | 9 => 2324
  | 10 => 2084
  | 11 => 2330
  | 12 => 1598
  | 13 => 2336
  | 14 => 1808
  | 15 => 1610
  | _ => default

def roots2Part181 : ℕ → ℕ
  | 0 => 1616
  | 1 => 2342
  | 2 => 1766
  | 3 => 2348
  | 4 => 1766
  | 5 => 2354
  | 6 => 1706
  | 7 => 2360
  | _ => default

def roots2Part189 : ℕ → ℕ
  | 0 => 2366
  | 1 => 2084
  | 2 => 2372
  | 3 => 1598
  | 4 => 2378
  | 5 => 1808
  | 6 => 2384
  | 7 => 2390
  | 8 => 2396
  | _ => default

def roots2Part198 : ℕ → ℕ
  | 0 => 1718
  | 1 => 2402
  | 2 => 2174
  | 3 => 2408
  | 4 => 2414
  | 5 => 1754
  | 6 => 1868
  | 7 => 1610
  | 8 => 2420
  | 9 => 1610
  | 10 => 2426
  | 11 => 1808
  | 12 => 2432
  | 13 => 2438
  | 14 => 1640
  | 15 => 2444
  | _ => default

def roots2Part214 : ℕ → ℕ
  | 0 => 2450
  | 1 => 2174
  | 2 => 2456
  | 3 => 2462
  | 4 => 1754
  | 5 => 2468
  | 6 => 1676
  | 7 => 2474
  | _ => default

def roots2Part222 : ℕ → ℕ
  | 0 => 2480
  | 1 => 1718
  | 2 => 2486
  | 3 => 1706
  | 4 => 2492
  | 5 => 2498
  | 6 => 2504
  | 7 => 1868
  | 8 => 2510
  | _ => default

def roots2Part231 : ℕ → ℕ
  | 0 => 1868
  | 1 => 1610
  | 2 => 1754
  | 3 => 1670
  | 4 => 1676
  | 5 => 2516
  | 6 => 1640
  | 7 => 2522
  | 8 => 2528
  | 9 => 1706
  | 10 => 2534
  | 11 => 2540
  | 12 => 2084
  | 13 => 2546
  | 14 => 1598
  | 15 => 2552
  | _ => default

def roots2Part247 : ℕ → ℕ
  | 0 => 1808
  | 1 => 1718
  | 2 => 2558
  | 3 => 2564
  | 4 => 2570
  | 5 => 2576
  | 6 => 2582
  | 7 => 2588
  | _ => default

def roots2Part255 : ℕ → ℕ
  | 0 => 2594
  | 1 => 1868
  | 2 => 1610
  | 3 => 1616
  | 4 => 1928
  | 5 => 1598
  | 6 => 2600
  | 7 => 1808
  | 8 => 2606
  | _ => default

def roots2Part264 : ℕ → ℕ
  | 0 => 2612
  | 1 => 2618
  | 2 => 2624
  | 3 => 2630
  | 4 => 2174
  | 5 => 2636
  | 6 => 2642
  | 7 => 1754
  | 8 => 1670
  | 9 => 1718
  | 10 => 2648
  | 11 => 2654
  | 12 => 2660
  | 13 => 1808
  | 14 => 2666
  | 15 => 2672
  | _ => default

def roots2Part280 : ℕ → ℕ
  | 0 => 2678
  | 1 => 1868
  | 2 => 1610
  | 3 => 1616
  | 4 => 2684
  | 5 => 2690
  | 6 => 1754
  | 7 => 1670
  | _ => default

def roots2Part288 : ℕ → ℕ
  | 0 => 2696
  | 1 => 2702
  | 2 => 1898
  | 3 => 2708
  | 4 => 2714
  | 5 => 1706
  | 6 => 2720
  | 7 => 2726
  | 8 => 2732
  | _ => default

def roots2Part297 : ℕ → ℕ
  | 0 => 2738
  | 1 => 1598
  | 2 => 2744
  | 3 => 2750
  | 4 => 1754
  | 5 => 1670
  | 6 => 2756
  | 7 => 2762
  | 8 => 2768
  | 9 => 1868
  | 10 => 1610
  | 11 => 1616
  | 12 => 2774
  | 13 => 2780
  | 14 => 2084
  | 15 => 1640
  | _ => default

def roots2Part313 : ℕ → ℕ
  | 0 => 1598
  | 1 => 2786
  | 2 => 1808
  | 3 => 2792
  | 4 => 2798
  | 5 => 2804
  | 6 => 2810
  | 7 => 2450
  | _ => default

def roots2Part321 : ℕ → ℕ
  | 0 => 2816
  | 1 => 2822
  | 2 => 2828
  | 3 => 2834
  | 4 => 2840
  | 5 => 2084
  | 6 => 2846
  | 7 => 1598
  | 8 => 2852
  | _ => default

def roots2Part330 : ℕ → ℕ
  | 0 => 1808
  | 1 => 1868
  | 2 => 1610
  | 3 => 1616
  | 4 => 2228
  | 5 => 1766
  | 6 => 2174
  | 7 => 1640
  | 8 => 2858
  | 9 => 1754
  | 10 => 1670
  | 11 => 2864
  | 12 => 2870
  | 13 => 2876
  | 14 => 2882
  | 15 => 1808
  | _ => default

def roots2Part346 : ℕ → ℕ
  | 0 => 2888
  | 1 => 2894
  | 2 => 2900
  | 3 => 2906
  | 4 => 1718
  | 5 => 2174
  | 6 => 2912
  | 7 => 2918
  | _ => default

def roots2Part354 : ℕ → ℕ
  | 0 => 1754
  | 1 => 2924
  | 2 => 1868
  | 3 => 1610
  | 4 => 1616
  | 5 => 2930
  | 6 => 2936
  | 7 => 1706
  | 8 => 1640
  | _ => default

def roots2Part363 : ℕ → ℕ
  | 0 => 2942
  | 1 => 2084
  | 2 => 1898
  | 3 => 2948
  | 4 => 2954
  | 5 => 2960
  | 6 => 1754
  | 7 => 1670
  | 8 => 2966
  | 9 => 2972
  | 10 => 2978
  | 11 => 2984
  | 12 => 1718
  | 13 => 1706
  | 14 => 2990
  | 15 => 2996
  | _ => default

def roots2Part379 : ℕ → ℕ
  | 0 => 3002
  | 1 => 3008
  | 2 => 1598
  | 3 => 3014
  | 4 => 1808
  | 5 => 3020
  | 6 => 3026
  | 7 => 3032
  | _ => default

def roots2Part387 : ℕ → ℕ
  | 0 => 1640
  | 1 => 3038
  | 2 => 2174
  | 3 => 1898
  | 4 => 1706
  | 5 => 1898
  | 6 => 3044
  | 7 => 3050
  | 8 => 3056
  | _ => default

def roots2Part396 : ℕ → ℕ
  | 0 => 3062
  | 1 => 3068
  | 2 => 1808
  | 3 => 3074
  | 4 => 1718
  | 5 => 3080
  | 6 => 3086
  | 7 => 3092
  | 8 => 2174
  | 9 => 3098
  | 10 => 1868
  | 11 => 1610
  | 12 => 1616
  | 13 => 1676
  | 14 => 3104
  | 15 => 1634
  | _ => default

def roots2Part412 : ℕ → ℕ
  | 0 => 1640
  | 1 => 3110
  | 2 => 1640
  | 3 => 3116
  | 4 => 3122
  | 5 => 1898
  | 6 => 3128
  | 7 => 3134
  | _ => default

def roots2Part420 : ℕ → ℕ
  | 0 => 3140
  | 1 => 3146
  | 2 => 1754
  | 3 => 3152
  | 4 => 3158
  | 5 => 3164
  | 6 => 3170
  | 7 => 3176
  | 8 => 3182
  | _ => default

def roots2Part429 : ℕ → ℕ
  | 0 => 1706
  | 1 => 3188
  | 2 => 3194
  | 3 => 1610
  | 4 => 1616
  | 5 => 1598
  | 6 => 3200
  | 7 => 1808
  | 8 => 1754
  | 9 => 1670
  | 10 => 1640
  | 11 => 3206
  | 12 => 3212
  | 13 => 1898
  | 14 => 3218
  | 15 => 1706
  | _ => default

def roots2Part445 : ℕ → ℕ
  | 0 => 3224
  | 1 => 3230
  | 2 => 2084
  | 3 => 3236
  | 4 => 1598
  | 5 => 3242
  | 6 => 1808
  | 7 => 3248
  | _ => default

def roots2Part453 : ℕ → ℕ
  | 0 => 3254
  | 1 => 3260
  | 2 => 3266
  | 3 => 1868
  | 4 => 1610
  | 5 => 1616
  | 6 => 3272
  | 7 => 1616
  | 8 => 3278
  | _ => default

def roots2Part462 : ℕ → ℕ
  | 0 => 2084
  | 1 => 1634
  | 2 => 1598
  | 3 => 3284
  | 4 => 1808
  | 5 => 3290
  | 6 => 3296
  | 7 => 3302
  | 8 => 3308
  | 9 => 3314
  | 10 => 2174
  | 11 => 3320
  | 12 => 3326
  | 13 => 1754
  | 14 => 1670
  | 15 => 1676
  | _ => default

def roots2Part478 : ℕ → ℕ
  | 0 => 3332
  | 1 => 3338
  | 2 => 3344
  | 3 => 1868
  | 4 => 1610
  | 5 => 1868
  | 6 => 1610
  | 7 => 1616
  | _ => default

def roots2Part486 : ℕ → ℕ
  | 0 => 2450
  | 1 => 2174
  | 2 => 1634
  | 3 => 3350
  | 4 => 1754
  | 5 => 1670
  | 6 => 1898
  | 7 => 3356
  | 8 => 3362
  | _ => default

def roots2Part495 : ℕ → ℕ
  | 0 => 3368
  | 1 => 3374
  | 2 => 1706
  | 3 => 3380
  | 4 => 3386
  | 5 => 1718
  | 6 => 3392
  | 7 => 1598
  | _ => default

def roots2Part503 : ℕ → ℕ
  | 0 => 3398
  | 1 => 1808
  | 2 => 3404
  | 3 => 1670
  | 4 => 3410
  | 5 => 1868
  | 6 => 1610
  | 7 => 1616
  | 8 => 3416
  | _ => default

def roots2Part512 : ℕ → ℕ
  | 0 => 1706
  | 1 => 1634
  | 2 => 3422
  | 3 => 3428
  | 4 => 1928
  | 5 => 1598
  | 6 => 3434
  | 7 => 1808
  | _ => default

def roots2Part520 : ℕ → ℕ
  | 0 => 3440
  | 1 => 3446
  | 2 => 3452
  | 3 => 3458
  | 4 => 3464
  | 5 => 1718
  | 6 => 3470
  | 7 => 3476
  | 8 => 1754
  | _ => default

def roots2 (i : ℕ) : ℕ := if i<264 then (if i<132 then (if i<66 then (if i<33 then (if i<16 then (roots2Part0 (i-0)) else (if i<24 then (roots2Part16 (i-16)) else (roots2Part24 (i-24)))) else (if i<49 then (roots2Part33 (i-33)) else (if i<57 then (roots2Part49 (i-49)) else (roots2Part57 (i-57))))) else (if i<99 then (if i<82 then (roots2Part66 (i-66)) else (if i<90 then (roots2Part82 (i-82)) else (roots2Part90 (i-90)))) else (if i<115 then (roots2Part99 (i-99)) else (if i<123 then (roots2Part115 (i-115)) else (roots2Part123 (i-123)))))) else (if i<198 then (if i<165 then (if i<148 then (roots2Part132 (i-132)) else (if i<156 then (roots2Part148 (i-148)) else (roots2Part156 (i-156)))) else (if i<181 then (roots2Part165 (i-165)) else (if i<189 then (roots2Part181 (i-181)) else (roots2Part189 (i-189))))) else (if i<231 then (if i<214 then (roots2Part198 (i-198)) else (if i<222 then (roots2Part214 (i-214)) else (roots2Part222 (i-222)))) else (if i<247 then (roots2Part231 (i-231)) else (if i<255 then (roots2Part247 (i-247)) else (roots2Part255 (i-255))))))) else (if i<396 then (if i<330 then (if i<297 then (if i<280 then (roots2Part264 (i-264)) else (if i<288 then (roots2Part280 (i-280)) else (roots2Part288 (i-288)))) else (if i<313 then (roots2Part297 (i-297)) else (if i<321 then (roots2Part313 (i-313)) else (roots2Part321 (i-321))))) else (if i<363 then (if i<346 then (roots2Part330 (i-330)) else (if i<354 then (roots2Part346 (i-346)) else (roots2Part354 (i-354)))) else (if i<379 then (roots2Part363 (i-363)) else (if i<387 then (roots2Part379 (i-379)) else (roots2Part387 (i-387)))))) else (if i<462 then (if i<429 then (if i<412 then (roots2Part396 (i-396)) else (if i<420 then (roots2Part412 (i-412)) else (roots2Part420 (i-420)))) else (if i<445 then (roots2Part429 (i-429)) else (if i<453 then (roots2Part445 (i-445)) else (roots2Part453 (i-453))))) else (if i<495 then (if i<478 then (roots2Part462 (i-462)) else (if i<486 then (roots2Part478 (i-478)) else (roots2Part486 (i-486)))) else (if i<512 then (if i<503 then (roots2Part495 (i-495)) else (roots2Part503 (i-503))) else (if i<520 then (roots2Part512 (i-512)) else (roots2Part520 (i-520)))))))
def roots3Part0 : ℕ → ℕ
  | 0 => 3482
  | 1 => 3488
  | 2 => 3494
  | 3 => 3500
  | 4 => 3506
  | 5 => 3512
  | 6 => 3518
  | 7 => 3524
  | 8 => 3530
  | 9 => 3536
  | 10 => 3542
  | 11 => 3548
  | 12 => 3554
  | 13 => 3560
  | 14 => 3566
  | 15 => 3572
  | _ => default

def roots3Part16 : ℕ → ℕ
  | 0 => 3578
  | 1 => 3584
  | 2 => 3590
  | 3 => 3596
  | 4 => 3602
  | 5 => 3608
  | 6 => 3614
  | 7 => 3530
  | _ => default

def roots3Part24 : ℕ → ℕ
  | 0 => 3620
  | 1 => 3626
  | 2 => 3548
  | 3 => 3632
  | 4 => 3638
  | 5 => 3644
  | 6 => 3542
  | 7 => 3650
  | 8 => 3656
  | _ => default

def roots3Part33 : ℕ → ℕ
  | 0 => 3662
  | 1 => 3668
  | 2 => 3674
  | 3 => 3608
  | 4 => 3584
  | 5 => 3680
  | 6 => 3686
  | 7 => 3602
  | 8 => 3692
  | 9 => 3614
  | 10 => 3482
  | 11 => 3488
  | 12 => 3698
  | 13 => 3704
  | 14 => 3524
  | 15 => 3710
  | _ => default

def roots3Part49 : ℕ → ℕ
  | 0 => 3716
  | 1 => 3542
  | 2 => 3608
  | 3 => 3722
  | 4 => 3680
  | 5 => 3728
  | 6 => 3734
  | 7 => 3740
  | _ => default

def roots3Part57 : ℕ → ℕ
  | 0 => 3584
  | 1 => 3746
  | 2 => 3752
  | 3 => 3602
  | 4 => 3530
  | 5 => 3614
  | 6 => 3482
  | 7 => 3548
  | 8 => 3758
  | _ => default

def roots3Part66 : ℕ → ℕ
  | 0 => 3764
  | 1 => 3770
  | 2 => 3572
  | 3 => 3776
  | 4 => 3542
  | 5 => 3782
  | 6 => 3788
  | 7 => 3794
  | 8 => 3800
  | 9 => 3806
  | 10 => 3530
  | 11 => 3584
  | 12 => 3626
  | 13 => 3548
  | 14 => 3812
  | 15 => 3818
  | _ => default

def roots3Part82 : ℕ → ℕ
  | 0 => 3824
  | 1 => 3482
  | 2 => 3488
  | 3 => 3830
  | 4 => 3836
  | 5 => 3668
  | 6 => 3512
  | 7 => 3608
  | _ => default

def roots3Part90 : ℕ → ℕ
  | 0 => 3524
  | 1 => 3680
  | 2 => 3842
  | 3 => 3848
  | 4 => 3548
  | 5 => 3854
  | 6 => 3860
  | 7 => 3866
  | 8 => 3572
  | _ => default

def roots3Part99 : ℕ → ℕ
  | 0 => 3872
  | 1 => 3602
  | 2 => 3878
  | 3 => 3614
  | 4 => 3482
  | 5 => 3488
  | 6 => 3884
  | 7 => 3680
  | 8 => 3890
  | 9 => 3734
  | 10 => 3896
  | 11 => 3524
  | 12 => 3710
  | 13 => 3902
  | 14 => 3542
  | 15 => 3530
  | _ => default

def roots3Part115 : ℕ → ℕ
  | 0 => 3908
  | 1 => 3914
  | 2 => 3584
  | 3 => 3920
  | 4 => 3926
  | 5 => 3722
  | 6 => 3680
  | 7 => 3614
  | _ => default

def roots3Part123 : ℕ → ℕ
  | 0 => 3482
  | 1 => 3488
  | 2 => 3932
  | 3 => 3938
  | 4 => 3944
  | 5 => 3950
  | 6 => 3530
  | 7 => 3524
  | 8 => 3626
  | _ => default

def roots3Part132 : ℕ → ℕ
  | 0 => 3548
  | 1 => 3542
  | 2 => 3650
  | 3 => 3956
  | 4 => 3572
  | 5 => 3962
  | 6 => 3968
  | 7 => 3974
  | 8 => 3602
  | 9 => 3980
  | 10 => 3614
  | 11 => 3482
  | 12 => 3530
  | 13 => 3986
  | 14 => 3626
  | 15 => 3548
  | _ => default

def roots3Part148 : ℕ → ℕ
  | 0 => 3992
  | 1 => 3998
  | 2 => 4004
  | 3 => 3572
  | 4 => 4010
  | 5 => 3542
  | 6 => 3650
  | 7 => 3668
  | _ => default

def roots3Part156 : ℕ → ℕ
  | 0 => 4016
  | 1 => 3608
  | 2 => 3722
  | 3 => 3680
  | 4 => 3584
  | 5 => 3626
  | 6 => 3548
  | 7 => 3482
  | 8 => 3488
  | _ => default

def roots3Part165 : ℕ → ℕ
  | 0 => 4022
  | 1 => 3572
  | 2 => 4028
  | 3 => 3908
  | 4 => 4034
  | 5 => 3668
  | 6 => 3710
  | 7 => 4040
  | 8 => 3542
  | 9 => 3680
  | 10 => 3656
  | 11 => 4046
  | 12 => 4052
  | 13 => 3788
  | 14 => 4058
  | 15 => 3584
  | _ => default

def roots3Part181 : ℕ → ℕ
  | 0 => 4064
  | 1 => 3530
  | 2 => 4070
  | 3 => 3488
  | 4 => 3668
  | 5 => 4076
  | 6 => 3608
  | 7 => 3722
  | _ => default

def roots3Part189 : ℕ → ℕ
  | 0 => 3680
  | 1 => 3524
  | 2 => 3710
  | 3 => 4082
  | 4 => 3542
  | 5 => 3650
  | 6 => 3656
  | 7 => 4088
  | 8 => 3530
  | _ => default

def roots3Part198 : ℕ → ℕ
  | 0 => 4094
  | 1 => 4100
  | 2 => 3548
  | 3 => 4106
  | 4 => 4112
  | 5 => 4118
  | 6 => 3572
  | 7 => 3614
  | 8 => 3482
  | 9 => 4124
  | 10 => 3788
  | 11 => 4130
  | 12 => 3524
  | 13 => 3710
  | 14 => 3530
  | 15 => 3542
  | _ => default

def roots3Part214 : ℕ → ℕ
  | 0 => 3650
  | 1 => 3548
  | 2 => 4136
  | 3 => 4142
  | 4 => 4148
  | 5 => 3572
  | 6 => 3584
  | 7 => 4154
  | _ => default

def roots3Part222 : ℕ → ℕ
  | 0 => 4160
  | 1 => 3668
  | 2 => 4166
  | 3 => 3614
  | 4 => 3482
  | 5 => 3680
  | 6 => 4172
  | 7 => 4178
  | 8 => 3548
  | _ => default

def roots3Part231 : ℕ → ℕ
  | 0 => 4184
  | 1 => 4190
  | 2 => 3542
  | 3 => 3572
  | 4 => 4196
  | 5 => 4202
  | 6 => 4208
  | 7 => 3668
  | 8 => 4214
  | 9 => 3584
  | 10 => 3722
  | 11 => 3680
  | 12 => 3602
  | 13 => 4220
  | 14 => 3614
  | 15 => 3482
  | _ => default

def roots3Part247 : ℕ → ℕ
  | 0 => 3488
  | 1 => 4226
  | 2 => 4232
  | 3 => 3530
  | 4 => 4238
  | 5 => 3626
  | 6 => 3542
  | 7 => 3650
  | _ => default

def roots3Part255 : ℕ → ℕ
  | 0 => 3608
  | 1 => 4244
  | 2 => 3680
  | 3 => 4250
  | 4 => 4256
  | 5 => 4262
  | 6 => 3788
  | 7 => 4268
  | 8 => 3602
  | _ => default

def roots3Part264 : ℕ → ℕ
  | 0 => 4274
  | 1 => 3530
  | 2 => 3482
  | 3 => 3488
  | 4 => 3548
  | 5 => 4280
  | 6 => 4286
  | 7 => 4292
  | 8 => 3572
  | 9 => 4298
  | 10 => 3710
  | 11 => 4304
  | 12 => 4310
  | 13 => 4316
  | 14 => 4322
  | 15 => 4328
  | _ => default

def roots3Part280 : ℕ → ℕ
  | 0 => 3530
  | 1 => 4334
  | 2 => 4340
  | 3 => 3548
  | 4 => 4346
  | 5 => 3614
  | 6 => 3482
  | 7 => 3488
  | _ => default

def roots3Part288 : ℕ → ℕ
  | 0 => 4352
  | 1 => 4358
  | 2 => 4364
  | 3 => 3668
  | 4 => 4130
  | 5 => 3608
  | 6 => 3722
  | 7 => 3680
  | 8 => 3542
  | _ => default

def roots3Part297 : ℕ → ℕ
  | 0 => 3650
  | 1 => 4370
  | 2 => 4376
  | 3 => 3584
  | 4 => 4382
  | 5 => 4388
  | 6 => 4394
  | 7 => 4400
  | 8 => 3614
  | 9 => 3482
  | 10 => 3488
  | 11 => 3608
  | 12 => 3722
  | 13 => 3680
  | 14 => 4406
  | 15 => 3734
  | _ => default

def roots3Part313 : ℕ → ℕ
  | 0 => 4412
  | 1 => 3788
  | 2 => 4418
  | 3 => 3542
  | 4 => 3650
  | 5 => 3530
  | 6 => 4424
  | 7 => 3626
  | _ => default

def roots3Part321 : ℕ → ℕ
  | 0 => 3548
  | 1 => 4430
  | 2 => 3608
  | 3 => 3722
  | 4 => 3680
  | 5 => 3482
  | 6 => 3488
  | 7 => 4436
  | 8 => 3788
  | _ => default

def roots3Part330 : ℕ → ℕ
  | 0 => 4442
  | 1 => 4448
  | 2 => 4454
  | 3 => 3530
  | 4 => 4460
  | 5 => 4466
  | 6 => 3548
  | 7 => 4472
  | 8 => 4478
  | 9 => 4484
  | 10 => 3572
  | 11 => 4490
  | 12 => 4496
  | 13 => 3584
  | 14 => 3668
  | 15 => 3614
  | _ => default

def roots3Part346 : ℕ → ℕ
  | 0 => 3482
  | 1 => 3488
  | 2 => 3530
  | 3 => 4502
  | 4 => 3626
  | 5 => 3548
  | 6 => 4508
  | 7 => 4514
  | _ => default

def roots3Part354 : ℕ → ℕ
  | 0 => 4520
  | 1 => 3572
  | 2 => 3542
  | 3 => 3650
  | 4 => 3656
  | 5 => 4526
  | 6 => 4532
  | 7 => 3608
  | 8 => 4538
  | _ => default

def roots3Part363 : ℕ → ℕ
  | 0 => 3680
  | 1 => 4544
  | 2 => 4550
  | 3 => 4556
  | 4 => 3788
  | 5 => 4562
  | 6 => 4568
  | 7 => 3572
  | 8 => 4574
  | 9 => 3908
  | 10 => 3524
  | 11 => 3668
  | 12 => 4580
  | 13 => 3542
  | 14 => 3650
  | 15 => 3680
  | _ => default

def roots3Part379 : ℕ → ℕ
  | 0 => 4586
  | 1 => 3734
  | 2 => 4592
  | 3 => 4598
  | 4 => 3584
  | 5 => 4604
  | 6 => 4610
  | 7 => 3530
  | _ => default

def roots3Part387 : ℕ → ℕ
  | 0 => 4616
  | 1 => 3614
  | 2 => 3482
  | 3 => 3488
  | 4 => 3608
  | 5 => 3722
  | 6 => 3680
  | 7 => 4622
  | 8 => 4628
  | _ => default

def roots3Part396 : ℕ → ℕ
  | 0 => 3542
  | 1 => 3650
  | 2 => 3656
  | 3 => 4634
  | 4 => 4640
  | 5 => 3530
  | 6 => 4646
  | 7 => 3584
  | 8 => 3548
  | 9 => 4652
  | 10 => 4658
  | 11 => 4664
  | 12 => 3614
  | 13 => 3482
  | 14 => 3488
  | 15 => 4670
  | _ => default

def roots3Part412 : ℕ → ℕ
  | 0 => 3668
  | 1 => 4676
  | 2 => 3710
  | 3 => 4682
  | 4 => 3530
  | 5 => 3650
  | 6 => 3626
  | 7 => 3548
  | _ => default

def roots3Part420 : ℕ → ℕ
  | 0 => 4688
  | 1 => 4694
  | 2 => 4700
  | 3 => 3572
  | 4 => 4706
  | 5 => 4712
  | 6 => 3602
  | 7 => 3668
  | 8 => 3614
  | _ => default

def roots3Part429 : ℕ → ℕ
  | 0 => 3482
  | 1 => 3488
  | 2 => 3680
  | 3 => 4718
  | 4 => 4724
  | 5 => 4730
  | 6 => 3788
  | 7 => 3524
  | 8 => 4736
  | 9 => 3572
  | 10 => 4742
  | 11 => 3908
  | 12 => 4748
  | 13 => 3668
  | 14 => 3584
  | 15 => 3608
  | _ => default

def roots3Part445 : ℕ → ℕ
  | 0 => 4754
  | 1 => 3680
  | 2 => 4760
  | 3 => 3614
  | 4 => 3482
  | 5 => 3488
  | 6 => 4766
  | 7 => 4772
  | _ => default

def roots3Part453 : ℕ → ℕ
  | 0 => 4778
  | 1 => 3530
  | 2 => 4784
  | 3 => 3524
  | 4 => 3548
  | 5 => 4790
  | 6 => 3542
  | 7 => 3722
  | 8 => 3680
  | _ => default

def roots3Part462 : ℕ → ℕ
  | 0 => 4796
  | 1 => 3584
  | 2 => 4802
  | 3 => 4808
  | 4 => 3602
  | 5 => 4814
  | 6 => 3614
  | 7 => 3482
  | 8 => 3488
  | 9 => 4820
  | 10 => 3548
  | 11 => 4826
  | 12 => 4832
  | 13 => 4838
  | 14 => 3572
  | 15 => 4844
  | _ => default

def roots3Part478 : ℕ → ℕ
  | 0 => 4850
  | 1 => 3542
  | 2 => 3650
  | 3 => 3656
  | 4 => 4856
  | 5 => 3584
  | 6 => 3530
  | 7 => 4862
  | _ => default

def roots3Part486 : ℕ → ℕ
  | 0 => 3626
  | 1 => 3548
  | 2 => 3614
  | 3 => 3482
  | 4 => 3488
  | 5 => 3572
  | 6 => 4868
  | 7 => 4874
  | 8 => 4880
  | _ => default

def roots3Part495 : ℕ → ℕ
  | 0 => 3668
  | 1 => 3524
  | 2 => 3608
  | 3 => 4886
  | 4 => 3680
  | 5 => 3650
  | 6 => 3656
  | 7 => 4892
  | _ => default

def roots3Part503 : ℕ → ℕ
  | 0 => 3788
  | 1 => 4316
  | 2 => 4898
  | 3 => 3572
  | 4 => 4904
  | 5 => 3614
  | 6 => 3482
  | 7 => 3488
  | 8 => 4910
  | _ => default

def roots3Part512 : ℕ → ℕ
  | 0 => 3608
  | 1 => 3722
  | 2 => 3680
  | 3 => 4916
  | 4 => 3524
  | 5 => 4922
  | 6 => 4928
  | 7 => 3542
  | _ => default

def roots3Part520 : ℕ → ℕ
  | 0 => 3650
  | 1 => 3656
  | 2 => 3530
  | 3 => 4934
  | 4 => 3626
  | 5 => 3548
  | 6 => 4940
  | 7 => 4946
  | 8 => 4952
  | _ => default

def roots3 (i : ℕ) : ℕ := if i<264 then (if i<132 then (if i<66 then (if i<33 then (if i<16 then (roots3Part0 (i-0)) else (if i<24 then (roots3Part16 (i-16)) else (roots3Part24 (i-24)))) else (if i<49 then (roots3Part33 (i-33)) else (if i<57 then (roots3Part49 (i-49)) else (roots3Part57 (i-57))))) else (if i<99 then (if i<82 then (roots3Part66 (i-66)) else (if i<90 then (roots3Part82 (i-82)) else (roots3Part90 (i-90)))) else (if i<115 then (roots3Part99 (i-99)) else (if i<123 then (roots3Part115 (i-115)) else (roots3Part123 (i-123)))))) else (if i<198 then (if i<165 then (if i<148 then (roots3Part132 (i-132)) else (if i<156 then (roots3Part148 (i-148)) else (roots3Part156 (i-156)))) else (if i<181 then (roots3Part165 (i-165)) else (if i<189 then (roots3Part181 (i-181)) else (roots3Part189 (i-189))))) else (if i<231 then (if i<214 then (roots3Part198 (i-198)) else (if i<222 then (roots3Part214 (i-214)) else (roots3Part222 (i-222)))) else (if i<247 then (roots3Part231 (i-231)) else (if i<255 then (roots3Part247 (i-247)) else (roots3Part255 (i-255))))))) else (if i<396 then (if i<330 then (if i<297 then (if i<280 then (roots3Part264 (i-264)) else (if i<288 then (roots3Part280 (i-280)) else (roots3Part288 (i-288)))) else (if i<313 then (roots3Part297 (i-297)) else (if i<321 then (roots3Part313 (i-313)) else (roots3Part321 (i-321))))) else (if i<363 then (if i<346 then (roots3Part330 (i-330)) else (if i<354 then (roots3Part346 (i-346)) else (roots3Part354 (i-354)))) else (if i<379 then (roots3Part363 (i-363)) else (if i<387 then (roots3Part379 (i-379)) else (roots3Part387 (i-387)))))) else (if i<462 then (if i<429 then (if i<412 then (roots3Part396 (i-396)) else (if i<420 then (roots3Part412 (i-412)) else (roots3Part420 (i-420)))) else (if i<445 then (roots3Part429 (i-429)) else (if i<453 then (roots3Part445 (i-445)) else (roots3Part453 (i-453))))) else (if i<495 then (if i<478 then (roots3Part462 (i-462)) else (if i<486 then (roots3Part478 (i-478)) else (roots3Part486 (i-486)))) else (if i<512 then (if i<503 then (roots3Part495 (i-495)) else (roots3Part503 (i-503))) else (if i<520 then (roots3Part512 (i-512)) else (roots3Part520 (i-520)))))))
end OMA.Axis23Cert

namespace OMA.Axis23Cert

def baseRep (i : ℕ) : V := if i<529 then (1,↑(i/23),↑(i%23))
  else if i<552 then (0,1,↑(i-529)) else (0,0,1)
def liftRep (a : V) (j : ℕ) : V := (1,a.2.1+23*↑(j/23),a.2.2+23*↑(j%23))
def squareFlag (a : V) : Bool :=
  (List.range 23).any fun i => decide (norm2 a%23=(i:ℤ)^2%23)
def baseCheck (i : ℕ) : Bool :=
  (i==40 || i==312 || squareFlag (baseRep i)) ||
  walk rows completions nodes 23 (baseRep i) 20 (roots1 i) start
def liftACheck (j : ℕ) : Bool := j==7 ||
  walk rows completions nodes 529 (liftRep (baseRep 40) j) 20 (roots2 j) start
def liftBCheck (j : ℕ) : Bool := j==264 ||
  walk rows completions nodes 529 (liftRep (baseRep 312) j) 20 (roots3 j) start

theorem squareFlag_false (v : V)
    (h : ∀ t : ℕ, t<23 → norm2 v%23 ≠ (t:ℤ)^2%23) : squareFlag v=false := by
  simp [squareFlag] at *
  exact h

end OMA.Axis23Cert

namespace OMA.Axis23Cert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem base_table : ∀ i : Fin 553, baseCheck i=true := by decide +kernel

end OMA.Axis23Cert

namespace OMA.Axis23Cert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem liftA_table : ∀ i : Fin 529, liftACheck i=true := by decide +kernel

end OMA.Axis23Cert

namespace OMA.Axis23Cert

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem liftB_table : ∀ i : Fin 529, liftBCheck i=true := by decide +kernel

end OMA.Axis23Cert

namespace OMA.Axis23Cert

theorem base_cases {m : ℤ} {X : V} {i : ℕ} (hi : i<553) (hm : 0<m)
    (inside : norm2 X<6*m^2) (ord : m≤X.1 ∧ X.1≤X.2.1 ∧ X.2.1≤X.2.2)
    (safe : rotationSafe m X) (eq : normal 23 X (baseRep i))
    (nonsq : ∀ t : ℕ, t<23 → norm2 (baseRep i)%23 ≠ (t:ℤ)^2%23) :
    i=40 ∨ i=312 := by
  by_contra! bad
  have ok := base_table ⟨i,hi⟩
  change baseCheck i=true at ok
  simp [baseCheck,bad.1,bad.2,squareFlag_false _ nonsq] at ok
  exact walk_sound rows completions nodes eq safe hm inside _ _ _ ok (start_sound ord)

theorem liftA_cases {m : ℤ} {X : V} {j : ℕ} (hj : j<529) (hm : 0<m)
    (inside : norm2 X<6*m^2) (ord : m≤X.1 ∧ X.1≤X.2.1 ∧ X.2.1≤X.2.2)
    (safe : rotationSafe m X) (eq : normal 529 X (liftRep (baseRep 40) j)) :
    j=7 := by
  by_contra bad
  have ok := liftA_table ⟨j,hj⟩
  change liftACheck j=true at ok
  simp [liftACheck,bad] at ok
  exact walk_sound rows completions nodes eq safe hm inside _ _ _ ok (start_sound ord)

theorem liftB_cases {m : ℤ} {X : V} {j : ℕ} (hj : j<529) (hm : 0<m)
    (inside : norm2 X<6*m^2) (ord : m≤X.1 ∧ X.1≤X.2.1 ∧ X.2.1≤X.2.2)
    (safe : rotationSafe m X) (eq : normal 529 X (liftRep (baseRep 312) j)) :
    j=264 := by
  by_contra bad
  have ok := liftB_table ⟨j,hj⟩
  change liftBCheck j=true at ok
  simp [liftBCheck,bad] at ok
  exact walk_sound rows completions nodes eq safe hm inside _ _ _ ok (start_sound ord)

end OMA.Axis23Cert

namespace OMA.Axis23Cert

def scaledMod (k u : ℤ) (X r : V) : Prop :=
  X.1 ≡ u*r.1 [ZMOD k] ∧ X.2.1 ≡ u*r.2.1 [ZMOD k] ∧ X.2.2 ≡ u*r.2.2 [ZMOD k]

theorem safe_of_minimum {X : V} {m : ℤ}
    (least : ∀ a b c : ℤ, a^2+b^2+c^2=norm2 X → m≤|a|) : rotationSafe m X := by
  intro d A dp iso h1 h2 h3
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hc⟩ := h3
  have norm := iso X
  change dot A.1 X * dot A.1 X + dot A.2.1 X * dot A.2.1 X + dot A.2.2 X * dot A.2.2 X =
    d^2*norm2 X at norm
  rw [ha,hb,hc] at norm
  have fact : d^2*(a^2+b^2+c^2-norm2 X)=0 := by linarith only [norm]
  have eq := (mul_eq_zero.mp fact).resolve_left (pow_ne_zero _ dp.ne')
  rw [ha,abs_mul,abs_of_pos dp]
  exact Int.mul_le_mul_of_nonneg_left (least a b c (by linarith only [eq])) dp.le

theorem scaledMod_weaken {k l u : ℤ} {X r : V} (d : l∣k) (h : scaledMod k u X r) :
    scaledMod l u X r := ⟨h.1.of_dvd d,h.2.1.of_dvd d,h.2.2.of_dvd d⟩

private theorem unit_inverse (p : ℤ) (hp : p%23≠0) : ∃ t : ℤ, p*t ≡ 1 [ZMOD 529] := by
  let a := (p%529).toNat
  have repr : (a:ℤ)=p%529 := by dsimp [a]; omega
  have nod : ¬23∣a := by omega
  have cop : a.Coprime 529 := (Nat.coprime_pow_right_iff (n:=2) (by decide) a 23).2
    (((Nat.Prime.coprime_iff_not_dvd (by decide : (23:ℕ).Prime)).2 nod).symm)
  have bez := Nat.gcd_eq_gcd_ab a 529
  rw [cop.gcd_eq_one] at bez
  have e : p ≡ (a:ℤ) [ZMOD 529] := by change p%529=(a:ℤ)%529; omega
  refine ⟨a.gcdA 529,(e.mul_right _).trans ?_⟩
  apply Int.modEq_iff_dvd.mpr
  exact ⟨a.gcdB 529,by push_cast at bez;linarith only [bez]⟩

def chart529 (r : V) : Prop :=
  r.1=1 ∨ (r.1%23=0 ∧ r.2.1=1) ∨ (r.1%23=0 ∧ r.2.1%23=0 ∧ r.2.2=1)

def bounded529 (r : V) : Prop := 0≤r.1 ∧ r.1<529 ∧ 0≤r.2.1 ∧ r.2.1<529 ∧ 0≤r.2.2 ∧ r.2.2<529

theorem normalize (X : V) (nz : X.1%23≠0 ∨ X.2.1%23≠0 ∨ X.2.2%23≠0) :
    ∃ u r, u%23≠0 ∧ scaledMod 529 u X r ∧ bounded529 r ∧ chart529 r := by
  let p := if X.1%23≠0 then X.1 else if X.2.1%23≠0 then X.2.1 else X.2.2
  have pu : p%23≠0 := by
    by_cases x : X.1%23=0 <;> by_cases y : X.2.1%23=0 <;> simp [p,x,y]
    omega
  obtain ⟨t,inv⟩ := unit_inverse p pu
  let f := fun z : ℤ => (t*z)%529
  have compat (z : ℤ) : z ≡ p*f z [ZMOD 529] := by
    have h := inv.mul_right z
    have r : t*z ≡ f z [ZMOD 529] := by simp [f,Int.ModEq]
    simpa only [one_mul,mul_assoc] using (h.symm.trans (by simpa [mul_assoc] using r.mul_left p))
  have piv : f p=1 := by change (t*p)%529=1;simpa [Int.ModEq,mul_comm] using inv
  have van (z : ℤ) (h : z%23=0) : f z % 23 = 0 := by
    change (t*z)%529%23=0
    rw [Int.emod_emod_of_dvd _ (by decide : (23:ℤ)∣529), Int.mul_emod, h]
    simp
  refine ⟨p,(f X.1,f X.2.1,f X.2.2),pu,⟨compat _,compat _,compat _⟩,?_,?_⟩
  · dsimp [bounded529,f]; omega
  · unfold chart529
    by_cases hx : X.1%23≠0
    · exact Or.inl (by simpa [p,hx] using piv)
    · by_cases hy : X.2.1%23≠0
      · exact Or.inr (Or.inl ⟨van _ (by omega),by simpa [p,show X.1%23=0 by omega,hy] using piv⟩)
      · exact Or.inr (Or.inr ⟨van _ (by omega),van _ (by omega),by simpa [p,show X.1%23=0 by omega,hy] using piv⟩)

def residue23 (r : V) : V := (r.1%23,r.2.1%23,r.2.2%23)

def basePoint (i : ℕ) : V :=
  if i<529 then (1,↑(i/23),↑(i%23))
  else if i<552 then (0,1,↑(i-529)) else (0,0,1)

def liftPoint (p : V) (j : ℕ) : V := (1,p.2.1+23*(j/23:ℕ),p.2.2+23*(j%23:ℕ))

theorem enumerate_base (r : V) (hc : chart529 r) : ∃ i<553, residue23 r=basePoint i := by
  let b := (r.2.1%23).toNat
  let c := (r.2.2%23).toNat
  have hb : (b:ℤ)=r.2.1%23 := by dsimp [b];omega
  have hc' : (c:ℤ)=r.2.2%23 := by dsimp [c];omega
  rcases hc with x|⟨x,y⟩|⟨x,y,z⟩
  · have rank : b*23+c<529 := by omega
    refine ⟨b*23+c,by omega,?_⟩
    simp only [basePoint,if_pos rank,residue23,x,Prod.mk.injEq];omega
  · have rank : 529+c<552 := by omega
    refine ⟨529+c,by omega,?_⟩
    simp only [basePoint,if_pos rank,if_neg (show ¬529+c<529 by omega),residue23,x,y,Prod.mk.injEq]
    norm_num; omega
  · exact ⟨552,by decide,by simp [basePoint,residue23,x,y,z]⟩

theorem enumerate_lift (r : V) (bounds : bounded529 r) (ch : chart529 r)
    (unit : (residue23 r).1=1) : ∃ j<529, r=liftPoint (residue23 r) j := by
  let b := r.2.1.toNat/23
  let c := r.2.2.toNat/23
  rcases bounds with ⟨x0,x1,y0,y1,z0,z1⟩
  have bspec : (r.2.1.toNat:ℤ)=r.2.1 := by omega
  have cspec : (r.2.2.toNat:ℤ)=r.2.2 := by omega
  have xeq : r.1=1 := by
    change r.1%23=1 at unit
    rcases ch with x|⟨x,_⟩|⟨x,_⟩ <;> omega
  refine ⟨b*23+c,by dsimp [b,c];omega,?_⟩
  apply Prod.ext xeq
  apply Prod.ext <;> dsimp [liftPoint,residue23,b,c] <;> omega

theorem scaledMod_residue {u : ℤ} {X r : V} (h : scaledMod 529 u X r) :
    scaledMod 23 u X (residue23 r) := by
  obtain ⟨a,b,c⟩ := scaledMod_weaken (by decide : (23:ℤ)∣529) h
  have e (z : ℤ) : z ≡ z%23 [ZMOD 23] := by simp [Int.ModEq]
  exact ⟨a.trans ((e _).mul_left u),b.trans ((e _).mul_left u),c.trans ((e _).mul_left u)⟩

theorem norm_scaledMod {u d : ℤ} {X r : V} (h : scaledMod d u X r) :
    norm2 X ≡ u^2*norm2 r [ZMOD d] := by
  have a := ((h.1.mul h.1).add (h.2.1.mul h.2.1)).add (h.2.2.mul h.2.2)
  calc
    norm2 X ≡ u*r.1*(u*r.1)+u*r.2.1*(u*r.2.1)+u*r.2.2*(u*r.2.2) [ZMOD d] := a
    _ = u^2*norm2 r := by unfold norm2 dot;ring

theorem nz_of_nonsquare (X : V) (h : ∀ b : ℤ, ¬norm2 X ≡ b*b [ZMOD 23]) :
    X.1%23≠0 ∨ X.2.1%23≠0 ∨ X.2.2%23≠0 := by
  by_contra! hz
  apply h 0
  have g : scaledMod 23 0 X (0,0,0) := by simpa [scaledMod,Int.ModEq] using hz
  simpa [dot,norm2] using (norm_scaledMod g)

end OMA.Axis23Cert

namespace OMA.Axis23Cert
open OMA.S_oeis_a375204

private theorem normal_of_scaled {u d : ℤ} {X r : V} (h : scaledMod d u X r) : normal d X r :=
  ⟨u,Int.modEq_iff_dvd.mp h.1.symm,Int.modEq_iff_dvd.mp h.2.1.symm,Int.modEq_iff_dvd.mp h.2.2.symm⟩

private theorem scale_trans {u v : ℤ} {X a b : V}
    (h : scaledMod 529 u X a) (k : scaledMod 529 v a b) : scaledMod 529 (u*v) X b := by
  refine ⟨?_,?_,?_⟩
  · simpa only [mul_assoc] using h.1.trans (k.1.mul_left u)
  · simpa only [mul_assoc] using h.2.1.trans (k.2.1.mul_left u)
  · simpa only [mul_assoc] using h.2.2.trans (k.2.2.mul_left u)

theorem certified_axes (m : ℤ) (X : V) (hm : 0<m)
    (inside : norm2 X<6*m^2) (ord : m≤X.1 ∧ X.1≤X.2.1 ∧ X.2.1≤X.2.2)
    (safe : rotationSafe m X) (nonsq : ∀ b : ℤ, ¬norm2 X ≡ b*b [ZMOD 23]) :
    ∃ s : ℤ, s%23≠0 ∧ (scaledMod 529 s X (2,3,3) ∨ scaledMod 529 s X (3,3,5)) := by
  obtain ⟨u,r,unit,h,bounds,chart⟩ := normalize X (nz_of_nonsquare X nonsq)
  obtain ⟨i,hi,ei⟩ := enumerate_base r chart
  have eq : scaledMod 23 u X (baseRep i) := by
    change scaledMod 23 u X (basePoint i); rw [←ei]; exact scaledMod_residue h
  have non (t : ℕ) (_ : t<23) : norm2 (baseRep i)%23 ≠ (t:ℤ)^2%23 := by
    intro bad
    have et : norm2 (baseRep i) ≡ (t:ℤ)^2 [ZMOD 23] := bad
    apply nonsq (u*t)
    calc
      norm2 X ≡ u^2*(t:ℤ)^2 [ZMOD 23] := (norm_scaledMod eq).trans (et.mul_left _)
      _ = (u*t)*(u*t) := by ring
  have hcase := base_cases hi hm inside ord safe (normal_of_scaled eq) non
  have fst : (residue23 r).1=1 := by rw [ei];rcases hcase with h|h <;> rw [h] <;> decide
  obtain ⟨j,hj,ej⟩ := enumerate_lift r bounds chart fst
  rw [ei] at ej
  have last : scaledMod 529 u X (liftRep (baseRep i) j) := by
    change scaledMod 529 u X (liftPoint (basePoint i) j);rw [←ej];exact h
  rcases hcase with rfl|rfl
  · obtain rfl := liftA_cases hj hm inside ord safe (normal_of_scaled last)
    exact ⟨u*353,by omega,Or.inr (scale_trans last (by unfold scaledMod;decide : scaledMod 529 353 (liftRep (baseRep 40) 7) (3,3,5)))⟩
  · obtain rfl := liftB_cases hj hm inside ord safe (normal_of_scaled last)
    exact ⟨u*265,by omega,Or.inl (scale_trans last (by unfold scaledMod;decide : scaledMod 529 265 (liftRep (baseRep 312) 264) (2,3,3)))⟩

private theorem height_min (n : ℕ) 
    (x y z : ℤ) (eq : (n:ℤ)=x^2+y^2+z^2) : ((a n).toNat:ℤ)≤|x| := by
  classical
  unfold a
  split
  next h =>
    have ex : (n:ℤ)=(x.natAbs:ℤ)^2+y^2+z^2 := by simpa [Int.natCast_natAbs] using eq
    have le := Nat.find_min' h (show ∃ v w : ℤ, (n:ℤ)=(x.natAbs:ℤ)^2+v^2+w^2 from ⟨y,z,ex⟩)
    simpa [Int.natCast_natAbs] using (show (Nat.find h:ℤ)≤(x.natAbs:ℤ) by exact_mod_cast le)
  next _ => simp

private theorem ordered_of_bad (n : ℕ) (non : ∀ b:ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23])
    (bad : n<6*(a n).toNat^2) : OMA.Axis23.OrderedGeometry n := by
  intro x y z xy yz en
  let m : ℤ := (a n).toNat
  let X : V := (x,y,z)
  have norm : norm2 X=(n:ℤ) := by
    dsimp [X,norm2,dot];exact_mod_cast (by nlinarith only [en] : x*x+y*y+z*z=n)
  have least (a b c : ℤ) (e : a^2+b^2+c^2=norm2 X) : m≤|a| := height_min n a b c (norm.symm.trans e.symm)
  have inside : norm2 X<6*m^2 := by rw [norm];dsimp [m];exact_mod_cast bad
  have pos : 0<m := by
    have g : 0<(a n).toNat := by
      by_contra! h
      rw [show (a n).toNat=0 by omega] at bad
      simp at bad
    dsimp [m];exact_mod_cast g
  have fst : m≤(x:ℤ) := by
    have h := least x y z (by simp [norm2,dot,X,sq])
    simpa using h
  obtain ⟨s,sp,axes⟩ := certified_axes m X pos inside ⟨fst,by dsimp [X];exact_mod_cast xy,by dsimp [X];exact_mod_cast yz⟩
    (safe_of_minimum least) (by simpa only [norm] using non)
  let u := (s%529).toNat
  have us : (u:ℤ)=s%529 := by dsimp [u];omega
  have ue : s ≡ (u:ℤ) [ZMOD 529] := by change s%529=(u:ℤ)%529;omega
  have get (v k : ℕ) (e : (v:ℤ) ≡ s*(k:ℤ) [ZMOD 529]) : v%529=(k*u)%529 := by
    have e' := e.trans (ue.mul_right _)
    change (v:ℤ)%529=((u:ℤ)*k)%529 at e'
    rw [mul_comm] at e'
    exact_mod_cast e'
  refine ⟨⟨u,by omega⟩,by change u%23≠0;omega,?_⟩
  rcases axes with h|h
  · exact Or.inl (Prod.ext (get _ 2 h.1) (Prod.ext (get _ 3 h.2.1) (get _ 3 h.2.2)))
  · exact Or.inr (Prod.ext (get _ 3 h.1) (Prod.ext (get _ 3 h.2.1) (get _ 5 h.2.2)))

theorem exact_mod23 (n : ℕ) (non : ∀ b:ℤ, ¬ (n:ℤ) ≡ b*b [ZMOD 23]) :
    n<6*(a n).toNat^2 ↔ ∃ j:ℕ,n=22*4^j ∨ n=43*4^j := by
  have np : 0<n := by
    by_contra! h
    have nh : n=0 := by omega
    exact non 0 (by simp [nh,Int.ModEq])
  exact OMA.Axis23.classify_of_geometry n np (fun bad =>
    OMA.Axis23.geometry_of_ordered n (ordered_of_bad n non bad))

end OMA.Axis23Cert

theorem OMA.solution : OMA.R_oeis_a375204_R2_H1_R1.H3 := OMA.Axis23Cert.exact_mod23
