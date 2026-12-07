import OMAReductions.R_oeis_a375204_R2_H1_R1
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
Integral quaternion descent for the nullspace of a three-square vector modulo
an odd prime. The four-square multiplier descent follows the classical proof
of Lagrange's theorem, as formalized in Mathlib.NumberTheory.SumFourSquares.
The additional congruences survive every right multiplication and division.
-/
namespace OMA.PrimeLift

private structure Q (R : Type) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

private theorem Q.ext {R : Type} {x y : Q R}
    (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) (d : x.d=y.d) : x=y := by
  cases x; cases y; simp_all

private def N {R : Type} [CommRing R] (x : Q R) := x.a^2+x.b^2+x.c^2+x.d^2
private def M {R : Type} [CommRing R] (x y : Q R) : Q R :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d, x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c+x.c*y.a+x.d*y.b-x.b*y.d, x.a*y.d+x.d*y.a+x.b*y.c-x.c*y.b⟩
private def C {R : Type} [CommRing R] (x : Q R) : Q R := ⟨x.a,-x.b,-x.c,-x.d⟩
private def Z {R : Type} [CommRing R] : Q R := ⟨0,0,0,0⟩
private def S {R : Type} [CommRing R] (k : R) (x : Q R) : Q R := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩
private def red (m : ℕ) (x : Q ℤ) : Q (ZMod m) := ⟨x.a,x.b,x.c,x.d⟩

private theorem mul_norm {R : Type} [CommRing R] (x y : Q R) : N (M x y) = N x * N y := by
  dsimp [M,N]; ring
private theorem conj_norm {R : Type} [CommRing R] (x : Q R) : N (C x) = N x := by dsimp [C,N]; ring
private theorem scale_norm {R : Type} [CommRing R] (k : R) (x : Q R) : N (S k x) = k^2 * N x := by dsimp [S,N]; ring
private theorem self_conj {R : Type} [CommRing R] (x : Q R) : M x (C x) = ⟨N x,0,0,0⟩ := by
  apply Q.ext <;> dsimp [M,C,N] <;> ring
private theorem assocM {R : Type} [CommRing R] (x y z : Q R) : M x (M y z) = M (M x y) z := by
  apply Q.ext <;> dsimp [M] <;> ring
private theorem zeroM {R : Type} [CommRing R] (x : Q R) : M Z x = Z := by simp [M,Z]
private theorem redM (m : ℕ) (x y : Q ℤ) : red m (M x y) = M (red m x) (red m y) := by
  simp [red,M]
private theorem redC (m : ℕ) (x : Q ℤ) : red m (C x) = C (red m x) := by simp [red,C]
private theorem redS (m : ℕ) (k : ℤ) (x : Q ℤ) : red m (S k x) = S (k : ZMod m) (red m x) := by simp [red,S]
private theorem redN (m : ℕ) (x : Q ℤ) : N (red m x) = (N x : ℤ) := by simp [red,N]
private theorem red_zero (m : ℕ) (x : Q ℤ) :
    red m x = Z ↔ (m:ℤ)∣x.a ∧ (m:ℤ)∣x.b ∧ (m:ℤ)∣x.c ∧ (m:ℤ)∣x.d := by
  simp [red,Z,Q.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd]
private theorem divisible (m : ℕ) (x : Q ℤ) (h : red m x = Z) : ∃ y, x = S (m:ℤ) y := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := (red_zero m x).mp h
  exact ⟨⟨a,b,c,d⟩, Q.ext ha hb hc hd⟩

private theorem nonnegN (x : Q ℤ) : 0 ≤ N x := by dsimp [N]; positivity
private theorem norm_eq_zero (x : Q ℤ) (h : N x = 0) : x = Z := by
  obtain ⟨a,b,c,d⟩:=x
  dsimp [N] at h
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  simp only [Z,Q.mk.injEq]
  exact ⟨sq_eq_zero_iff.mp (by omega),sq_eq_zero_iff.mp (by omega),
    sq_eq_zero_iff.mp (by omega), sq_eq_zero_iff.mp (by omega)⟩

private def K (p : ℕ) (w q : Q ℤ) : Prop := red p (M w q) = Z
private theorem product_strip {p : ℕ} [Fact p.Prime] (m : ℕ) (hm : (m : ZMod p) ≠ 0)
    (w q f u : Q ℤ) (hq : K p w q) (hu : M q f = S (m:ℤ) u) : K p w u := by
  change red p (M w q) = Z at hq
  have h : red p (M w (M q f)) = Z := by rw [assocM,redM,hq,zeroM]
  have hs : M w (S (m:ℤ) u) = S (m:ℤ) (M w u) := by
    apply Q.ext <;> dsimp [M,S] <;> ring
  rw [hu,hs,redS,Int.cast_natCast] at h
  change red p (M w u) = Z
  generalize red p (M w u) = y at h ⊢
  cases y
  simpa [S,Z,Q.mk.injEq,hm] using h


private def balanced (m : ℕ) [NeZero m] (x : Q ℤ) : Q ℤ :=
  ⟨(x.a : ZMod m).valMinAbs, (x.b : ZMod m).valMinAbs,
   (x.c : ZMod m).valMinAbs, (x.d : ZMod m).valMinAbs⟩
private theorem red_balanced (m : ℕ) [NeZero m] (x : Q ℤ) :
    red m (balanced m x) = red m x := by simp [balanced,red]
private theorem small_balanced (m : ℕ) [NeZero m] (odd : ¬2∣m) (x : Q ℤ) :
    N (balanced m x) < (m:ℤ)^2 := by
  have hsq (a : ℤ) : 4*(a:ZMod m).valMinAbs^2 < (m:ℤ)^2 := by
    have bound := (mul_le_mul' (le_refl 2) (a:ZMod m).natAbs_valMinAbs_le).trans_lt
      (Nat.mul_div_lt_iff_not_dvd.2 odd)
    have ab : 2*|(a:ZMod m).valMinAbs| < (m:ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast bound
    have sq := mul_self_lt_mul_self (show (0:ℤ)≤2*|(a:ZMod m).valMinAbs| by positivity) ab
    nlinarith only [sq,sq_abs (a:ZMod m).valMinAbs]
  dsimp [N,balanced]
  linarith only [hsq x.a,hsq x.b,hsq x.c,hsq x.d]

private def two_unit (i : Fin 3) : Q ℤ :=
  if i=0 then ⟨1,1,0,0⟩ else if i=1 then ⟨1,0,1,0⟩ else ⟨1,0,0,1⟩
private theorem norm_two (i : Fin 3) : N (two_unit i) = 2 := by
  unfold two_unit; split <;> (first | split <;> decide | decide)
private theorem parity_table :
    ∀ a b c d : ZMod 2, N ⟨a,b,c,d⟩ = 0 →
    ∃ i : Fin 3, M ⟨a,b,c,d⟩ (red 2 (two_unit i)) = Z := by decide +kernel

private theorem small_factor {p m : ℕ} (hp : p.Prime) (hm : 0<m) (hmp : m<p) (h1 : m ≠ 1)
    (q : Q ℤ) (hq : N q = (p:ℤ)*m) (odd : ¬2∣m) :
    ∃ (r : ℕ) (f : Q ℤ), 0 < r ∧ r < m ∧ N f = (m:ℤ)*r ∧ red m (M q (C f)) = Z := by
  let : NeZero m := ⟨hm.ne'⟩
  let f := balanced m q
  have hf : red m f = red m q := red_balanced _ _
  have hmod : ((N f : ℤ) : ZMod m) = 0 := by
    rw [← redN,hf,redN,hq]
    simp
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hmod
  have hnn := nonnegN f
  have mp : (0:ℤ)<m := by exact_mod_cast hm
  have hnz : z ≠ 0 := by
    rintro rfl
    have hf0 := norm_eq_zero f (by simpa using hz)
    have hq0 : red m q = Z := by rw [← hf,hf0]; simp [red,Z]
    obtain ⟨u,hu⟩ := divisible _ _ hq0
    have hn : (p:ℤ)*m = (m:ℤ)^2*N u := by rw [← hq, hu,scale_norm]
    have hd : (m:ℤ) ∣ (p:ℤ) := ⟨N u, mul_left_cancel₀ mp.ne' (by linear_combination hn)⟩
    have hd' : m ∣ p := by exact_mod_cast hd
    exact (hp.eq_one_or_self_of_dvd _ hd').elim h1 hmp.ne
  have hzpos : 0 < z := by by_contra! hn; nlinarith only [mul_neg_of_pos_of_neg mp (show z<0 by omega),hz,hnn]
  have hsmall := small_balanced m odd q
  change N f < _ at hsmall
  have hzlt : z < (m:ℤ) := by by_contra! hn; nlinarith only [mul_le_mul_of_nonneg_left hn mp.le,hz,hsmall]
  refine ⟨z.toNat,f,by omega,by omega,by simpa [Int.toNat_of_nonneg hzpos.le] using hz,?_⟩
  rw [redM,redC, hf, self_conj,redN,hq]
  simp [Z]


private theorem initial (p : ℕ) (hp : p.Prime) (ho : 2<p) (x y z : ℤ)
    (hn : x^2+y^2+z^2=3*(p:ℤ)^2) (prim : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z)) :
    ∃ m : ℕ, 0<m ∧ m<p ∧ ∃ q : Q ℤ, K p ⟨0,x,y,z⟩ q ∧ N q = (p:ℤ)*m := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let w : Q ℤ := ⟨0,x,y,z⟩
  let q := balanced p w
  have eqred : red p q = red p w := red_balanced _ _
  have wn : N w = 3*(p:ℤ)^2 := by simpa [N,w] using hn
  have modn : ((N q :ℤ) : ZMod p)=0 := by rw [← redN,eqred,redN,wn];simp
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp modn
  have nn := nonnegN q
  have nz : N q ≠ 0 := by
    intro hn0
    have eq0 : red p w = Z := by rw [←eqred, norm_eq_zero q hn0];simp [red,Z]
    exact prim ((red_zero p w).mp eq0).2
  have ppos : (0:ℤ)<p := by exact_mod_cast hp.pos
  have neven : ¬2∣p := fun ev => (hp.eq_one_or_self_of_dvd _ ev).elim (by decide) (by omega)
  have lt : N q < (p:ℤ)^2 := small_balanced p neven w
  have vp : 0<v := by by_contra! h; have hn := mul_nonpos_of_nonneg_of_nonpos ppos.le h; omega
  have vl : v<(p:ℤ) := by by_contra! h; nlinarith only [mul_le_mul_of_nonneg_left h ppos.le,hv,lt]
  refine ⟨v.toNat,by omega,by omega,q,?_,by simpa [Int.toNat_of_nonneg vp.le] using hv⟩
  have ww : M w w = ⟨-N w,0,0,0⟩ := by apply Q.ext <;> dsimp [w,M,N] <;> ring
  change red p (M w q) = Z
  rw [redM,eqred,←redM,ww,wn]
  simp [red,Z]

private theorem descend (p : ℕ) (hp : p.Prime) (ho : 2<p) (w : Q ℤ) (m : ℕ)
    (hm : 0<m) (hmp : m<p) (q : Q ℤ) (ker : K p w q) (norm : N q = (p:ℤ)*m) :
    ∃ e : Q ℤ, K p w e ∧ N e = p := by
  let : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on generalizing q with
  | h m ih =>
    by_cases one : m=1
    · exact ⟨q,ker,by simpa [one] using norm⟩
    have mp : (0:ℤ)<m := by exact_mod_cast hm
    by_cases ev : 2∣m
    · have zn : N (red 2 q)=0 := by rw [redN,norm]; simp [(ZMod.natCast_eq_zero_iff m 2).mpr ev]
      obtain ⟨a,b,c,d⟩ := q
      obtain ⟨i,hi⟩ := parity_table _ _ _ _ zn
      have hdiv : red 2 (M ⟨a,b,c,d⟩ (two_unit i)) = Z := by rw [redM]; exact hi
      obtain ⟨u,hu⟩ := divisible _ _ hdiv
      have ku := product_strip (p:=p) 2 (fun he => (not_le_of_gt ho) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp he)))
        w _ _ u ker hu
      have normu := congrArg N hu
      rw [mul_norm,norm_two,scale_norm,norm] at normu
      have eq : (m:ℤ)=2*(↑(m/2):ℤ) := by exact_mod_cast (show m=2*(m/2) by omega)
      apply ih (m/2) (by omega) (by omega) (by omega) u ku
      push_cast at normu
      rw [eq] at normu
      linarith
    · obtain ⟨r,f,rp,rm,nf,div⟩ := small_factor hp hm hmp one q norm ev
      obtain ⟨u,hu⟩ := divisible _ _ div
      have ku := product_strip (p:=p) m (fun he => (not_le_of_gt hmp) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff m p).mp he))) w q (C f) u ker hu
      apply ih r rm rp (rm.trans hmp) u ku
      have normu := congrArg N hu
      rw [mul_norm,conj_norm,scale_norm,norm,nf] at normu
      apply mul_left_cancel₀ (pow_ne_zero 2 mp.ne')
      linear_combination -normu

/-- A norm-p Lipschitz quaternion annihilated on the left by the given
primitive pure quaternion modulo p. -/
theorem norm_prime_annihilator (p : ℕ) (hp : p.Prime) (hodd : 2<p)
    (x y z : ℤ) (hn : x^2+y^2+z^2=3*(p:ℤ)^2)
    (prim : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z)) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=p ∧
      (p:ℤ)∣(-x*b-y*c-z*d) ∧ (p:ℤ)∣(x*a+y*d-z*c) ∧
      (p:ℤ)∣(y*a+z*b-x*d) ∧ (p:ℤ)∣(z*a+x*c-y*b) := by
  obtain ⟨m,hm,lt,q,ker,hq⟩ := initial p hp hodd x y z hn prim
  obtain ⟨e,ke,en⟩ := descend p hp hodd _ m hm lt q ker hq
  have h := (red_zero p _).mp ke
  refine ⟨e.a,e.b,e.c,e.d,en,?_⟩
  simpa [M] using h

private def pureQ {R : Type} [CommRing R] (x y z : R) : Q R := ⟨0,x,y,z⟩
private def plus {R : Type} [CommRing R] (u v : Q R) : Q R := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
private theorem rightzero {R : Type} [CommRing R] (u : Q R) : M u Z=Z := by simp [M,Z]
private theorem scalar_left {R : Type} [CommRing R] (k : R) (u v : Q R) : M (S k u) v = S k (M u v) := by
  apply Q.ext <;> dsimp [M,S] <;> ring
private theorem scalar_right {R : Type} [CommRing R] (k : R) (u v : Q R) : M u (S k v) = S k (M u v) := by
  apply Q.ext <;> dsimp [M,S] <;> ring
private theorem scal_cancel {k : ℤ} (nz : k ≠ 0) {u v : Q ℤ} (h : S k u=S k v) : u=v := by
  apply Q.ext
  all_goals first | exact mul_left_cancel₀ nz (congrArg Q.a h) | exact mul_left_cancel₀ nz (congrArg Q.b h) | exact mul_left_cancel₀ nz (congrArg Q.c h) | exact mul_left_cancel₀ nz (congrArg Q.d h)
private theorem ann {R : Type} [Field R] (two : (2:R)≠0) (x y z : R)
    (primitive : x≠0 ∨ y≠0 ∨ z≠0) (q v : Q R)
    (hq : M (pureQ x y z) q=Z) (hv : M (pureQ x y z) v=Z) : M (C q) v=Z := by
  let w := pureQ x y z
  have hq' : M (C q) w = Z := by
    have id : M (C q) w=S (-1) (C (M w q)) := by apply Q.ext <;> dsimp [M,C,w,pureQ,S] <;> ring
    rw [id,hq];simp [S,C,Z]
  have kill (u : Q R) : M (C q) (M (plus (M w u) (M u w)) v)=Z := by
    have id : M (C q) (M (plus (M w u) (M u w)) v)=
        plus (M (M (C q) w) (M u v)) (M (M (C q) u) (M w v)) := by
      apply Q.ext <;> dsimp [M,plus,C] <;> ring
    rw [id,hq',hv,zeroM,rightzero];simp [plus,Z]
  obtain ⟨u,k,nz,eq⟩ : ∃ u : Q R, ∃ k : R, k≠0 ∧ plus (M w u) (M u w)=⟨k,0,0,0⟩ := by
    rcases primitive with hx|hy|hz
    · exact ⟨pureQ 1 0 0,-2*x,mul_ne_zero (neg_ne_zero.mpr two) hx,by apply Q.ext <;> dsimp [w,M,pureQ,plus] <;> ring⟩
    · exact ⟨pureQ 0 1 0,-2*y,mul_ne_zero (neg_ne_zero.mpr two) hy,by apply Q.ext <;> dsimp [w,M,pureQ,plus] <;> ring⟩
    · exact ⟨pureQ 0 0 1,-2*z,mul_ne_zero (neg_ne_zero.mpr two) hz,by apply Q.ext <;> dsimp [w,M,pureQ,plus] <;> ring⟩
  have k0 := kill u
  rw [eq] at k0
  have id : M (C q) (M ⟨k,0,0,0⟩ v)=S k (M (C q) v) := by apply Q.ext <;> dsimp [M,S,C] <;> ring
  rw [id] at k0
  apply Q.ext
  all_goals first | exact (mul_eq_zero.mp (congrArg Q.a k0)).resolve_left nz | exact (mul_eq_zero.mp (congrArg Q.b k0)).resolve_left nz | exact (mul_eq_zero.mp (congrArg Q.c k0)).resolve_left nz | exact (mul_eq_zero.mp (congrArg Q.d k0)).resolve_left nz

theorem cube_of_annihilator (p : ℕ) (hp : p.Prime) (odd : 2<p) (x y z a b c d : ℤ)
    (hn : x^2+y^2+z^2=3*(p:ℤ)^2) (prim : ¬((p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z))
    (nq : a^2+b^2+c^2+d^2=p)
    (h0 : (p:ℤ)∣(-x*b-y*c-z*d)) (h1 : (p:ℤ)∣(x*a+y*d-z*c))
    (h2 : (p:ℤ)∣(y*a+z*b-x*d)) (h3 : (p:ℤ)∣(z*a+x*c-y*b)) :
    ∃ e f g : ℤ, e^2=1 ∧ f^2=1 ∧ g^2=1 ∧
      x=(a^2+b^2-c^2-d^2)*e+2*(b*c-a*d)*f+2*(b*d+a*c)*g := by
  let : Fact p.Prime := ⟨hp⟩
  let w := pureQ x y z
  let q : Q ℤ := ⟨a,b,c,d⟩
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have hk : red p (M w q)=Z := by
    apply (red_zero _ _).mpr
    simpa only [w,q,M,pureQ,zero_mul,zero_add,zero_sub,neg_mul,add_zero,sub_zero] using And.intro h0 ⟨h1,h2,h3⟩
  obtain ⟨v,hv⟩ := divisible p (M w q) hk
  have wv : M w v=S (-3*(p:ℤ)) q := by
    apply scal_cancel pn
    calc S (p:ℤ) (M w v) = M w (S (p:ℤ) v) := (scalar_right _ _ _).symm
         _ = M w (M w q) := by rw [←hv]
         _ = S (- (x^2+y^2+z^2)) q := by apply Q.ext <;> dsimp [w,pureQ,M,S] <;> ring
         _ = S (p:ℤ) (S (-3*(p:ℤ)) q) := by rw [hn]; apply Q.ext <;> dsimp [S] <;> ring
  have redw : red p w = pureQ (x:ZMod p) (y:ZMod p) (z:ZMod p) := by simp [red,w,pureQ]
  have rn : (x:ZMod p)≠0 ∨ (y:ZMod p)≠0 ∨ (z:ZMod p)≠0 := by
    by_contra! hz
    exact prim ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.1,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.2.1,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.2.2⟩
  have vmod : red p (M w v)=Z := by rw [wv,redS];simp [S,Z]
  have two : (2:ZMod p)≠0 := by
    have hp2 : ¬p∣2 := fun div => (not_le_of_gt odd) (Nat.le_of_dvd (by decide) div)
    simpa using fun h : ((2:ℕ):ZMod p)=0 => hp2 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have divisible2 : red p (M (C q) v)=Z := by
    rw [redM,redC]
    rw [redM,redw] at hk vmod
    exact ann two _ _ _ rn _ _ hk vmod
  obtain ⟨e,he⟩ := divisible p (M (C q) v) divisible2
  have bring : M q (M (C q) v)=S (p:ℤ) v := by
    rw [assocM,self_conj,show N q=(p:ℤ) from nq]
    apply Q.ext <;> simp [M,S]
  rw [he,scalar_right] at bring
  have qe := scal_cancel pn bring
  have fin : M (M q e) (C q)=w := by
    apply scal_cancel pn
    rw [qe,←scalar_left,←hv,←assocM,self_conj,show N q=(p:ℤ) from nq]
    apply Q.ext <;> simp [M,S,mul_comm]
  have epure : e.a=0 := by
    have h : (M (M q e) (C q)).a=N q*e.a := by dsimp [M,C,N];ring
    rw [fin,show N q=(p:ℤ) from nq] at h
    exact (mul_eq_zero.mp h.symm).resolve_left pn
  have ne : N e=3 := by
    have h := congrArg N fin
    rw [mul_norm,mul_norm,conj_norm,show N q=(p:ℤ) from nq] at h
    have hw : N w=3*(p:ℤ)^2 := by simpa [N,w,pureQ] using hn
    rw [hw] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 pn)
    linear_combination h
  have sqs : e.b^2+e.c^2+e.d^2=3 := by simpa [N,epure] using ne
  have bounds (k : ℤ) (h : k^2≤3) : -1≤k ∧ k≤1 := by constructor <;> by_contra! neg <;> nlinarith
  have eb := bounds e.b (by nlinarith [sq_nonneg e.c,sq_nonneg e.d])
  have ec := bounds e.c (by nlinarith [sq_nonneg e.b,sq_nonneg e.d])
  have ed := bounds e.d (by nlinarith [sq_nonneg e.b,sq_nonneg e.c])
  have square_le_one (k : ℤ) (h : -1≤k ∧ k≤1) : k^2≤1 := by
    nlinarith [mul_nonneg (show 0≤k+1 by omega) (show 0≤1-k by omega)]
  have hb := square_le_one _ eb
  have hc := square_le_one _ ec
  have hd := square_le_one _ ed
  have units : e.b^2=1 ∧ e.c^2=1 ∧ e.d^2=1 := by omega
  refine ⟨e.b,e.c,e.d,units.1,units.2.1,units.2.2,?_⟩
  have h := congrArg Q.b fin
  dsimp [M,C,q,w,pureQ] at h
  rw [epure] at h
  linear_combination -h
end OMA.PrimeLift

/-! A balanced integral row implies a short coordinate after square scaling. -/
namespace OMA.ThreeSquareRow
open OMA.S_oeis_a375204

def Realizes (P A B C : ℤ) : Prop :=
  ∀ x y z : ℤ, ∃ u v : ℤ, P^2*(x^2+y^2+z^2)=(A*x+B*y+C*z)^2+u^2+v^2

private theorem sq_step {a b : ℤ} (ha : 0≤a) (hb : a≤b) : a^2≤b^2 :=
  pow_le_pow_left₀ ha hb 2

private theorem sq_step_lt {a b : ℤ} (hb : 0≤b) (h : a^2<b^2) : a<b := by
  by_contra! hn
  exact (not_le_of_gt h) (sq_step hb hn)

/-- Among two signed pairings of a balanced row with a sorted triple,
at least one has absolute value smaller than a putative bad height. -/
theorem row_scalar (P A B C cap m x y z : ℤ) (hp : 0<P) (hc : 0≤C)
    (hcb : C≤B) (hba : B≤A) (norm : A^2+B^2+C^2=P^2)
    (bound : A-B-C≤cap) (small : 2*cap^2≤P^2)
    (x0 : 0≤x) (xy : x≤y) (yz : y≤z) (hm : 0≤m) (xmin : m≤P*x)
    (bad : P^2*(x^2+y^2+z^2)<6*m^2) :
    |A*x-B*z-C*y|<m ∨ |A*z-B*x-C*y|<m := by
  have b0 := hc.trans hcb
  have a0 := b0.trans hba
  have y0 := x0.trans xy
  have z0 := y0.trans yz
  have qx := sq_step x0 xy
  have qy := sq_step y0 yz
  have qB := sq_step hc hcb
  have qA := sq_step b0 hba
  have Cbound : 3*C^2≤P^2 := by linarith only [norm,qB,qA]
  have Abound : A≤P := by
    by_contra! h
    nlinarith only [norm,sq_nonneg B,sq_nonneg C,
      mul_pos (sub_pos.mpr h) (show 0<A+P by omega)]
  have Bbound := hba.trans Abound
  have Px2 := sq_step hm xmin
  have my : m≤P*y := xmin.trans (mul_le_mul_of_nonneg_left xy hp.le)
  have Py2 := sq_step hm my
  have zbound : P*z<2*m := sq_step_lt (by omega) (by nlinarith only [Px2,Py2,bad])
  have hl : A*x-B*z-C*y<m := by
    have eq₁ := mul_le_mul_of_nonneg_left (xy.trans yz) b0
    have eq₂ := mul_le_mul_of_nonneg_left xy hc
    have eq₃ := mul_le_mul_of_nonneg_right bound x0
    have q₁ := mul_le_mul_of_nonneg_right small (sq_nonneg x)
    have q₂ := mul_le_mul_of_nonneg_left (show 3*x^2≤x^2+y^2+z^2 by linarith only [qx,qy]) (sq_nonneg P)
    have ds : cap*x<m := sq_step_lt hm (by nlinarith only [q₁,q₂,bad])
    linarith only [eq₁,eq₂,eq₃,ds]
  have hh : -m<A*z-B*x-C*y := by
    have eq₁ := mul_le_mul_of_nonneg_right hba x0
    have eq₂ := mul_le_mul_of_nonneg_left (xy.trans yz) a0
    have q₁ := mul_le_mul_of_nonneg_right Cbound (sq_nonneg y)
    have q₂ := mul_le_mul_of_nonneg_left (show 2*y^2≤x^2+y^2+z^2 by
      linarith only [qy,sq_nonneg x]) (sq_nonneg P)
    have cy : C*y<m := sq_step_lt hm (by nlinarith only [q₁,q₂,bad])
    linarith only [eq₁,eq₂,cy]
  have width := mul_le_mul_of_nonneg_right (show A+B≤2*P by omega)
    (sub_nonneg.mpr (xy.trans yz))
  by_cases l : -m<A*x-B*z-C*y
  · exact Or.inl (abs_lt.mpr ⟨l,hl⟩)
  · apply Or.inr
    apply abs_lt.mpr
    exact ⟨hh,by linarith only [width,xmin,zbound,le_of_not_gt l]⟩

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

theorem row_transfer (P : ℕ) (A B C cap : ℤ) (hp : 0<P) (hc : 0≤C)
    (hcb : C≤B) (hba : B≤A) (norm : A^2+B^2+C^2=(P:ℤ)^2)
    (bound : A-B-C≤cap) (small : 2*cap^2≤(P:ℤ)^2)
    (realizes : Realizes P A B C) (d : ℕ) : 6*(a (P^2*d)).toNat^2≤P^2*d := by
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
    change 6*(a N).toNat^2≤N
    rw [a,dif_pos (show ∃ x : ℕ, ∃ y z : ℤ, (N:ℤ)=(x:ℤ)^2+y^2+z^2 from ⟨k,v,w,e⟩),Int.toNat_natCast]
    by_contra! hb
    have bad : (P:ℤ)^2*(x^2+y^2+z^2)<6*m^2 := by rw [←NN]; dsimp [m];exact_mod_cast hb
    have pair (s t u : ℤ) (esum : s^2+t^2+u^2=x^2+y^2+z^2) :
        m≤|A*s+B*t+C*u| := by
      obtain ⟨f,g,h⟩ := realizes s t u
      exact least _ f g (by rw [NN,←esum,h])
    rcases row_scalar _ _ _ _ _ _ _ _ _ (by exact_mod_cast hp) hc hcb hba norm
      bound small x0 xy yz m0 minx bad with hl|hh
    · have l := pair x (-z) (-y) (by ring)
      rw [show A*x+B*(-z)+C*(-y)=A*x-B*z-C*y by ring] at l
      omega
    · have h := pair z (-x) (-y) (by ring)
      rw [show A*z+B*(-x)+C*(-y)=A*z-B*x-C*y by ring] at h
      omega
  · change 6*(a N).toNat^2≤N
    rw [a,dif_neg ex];simp

private theorem change_signs {P a b c : ℤ} (h : Realizes P a b c) :
    Realizes P |a| |b| |c| := by
  intro x y z
  let adjust (s v : ℤ) := if 0≤s then v else -v
  have prod (s v : ℤ) : s * adjust s v = |s| * v := by
    by_cases hs : 0≤s
    · simp [adjust,hs,abs_of_nonneg hs]
    · simp [adjust,hs,abs_of_neg (lt_of_not_ge hs)]
  have sqr (s v : ℤ) : (adjust s v)^2=v^2 := by
    by_cases hs : 0≤s <;> simp [adjust,hs]
  obtain ⟨u,v,e⟩ := h (adjust a x) (adjust b y) (adjust c z)
  exact ⟨u,v,by simpa only [sqr,prod] using e⟩

private theorem sw12 {P a b c : ℤ} (h : Realizes P a b c) : Realizes P b a c := by
  intro x y z
  obtain ⟨u,v,e⟩ := h y x z
  exact ⟨u,v,by linear_combination e⟩

private theorem sw23 {P a b c : ℤ} (h : Realizes P a b c) : Realizes P a c b := by
  intro x y z
  obtain ⟨u,v,e⟩ := h x z y
  exact ⟨u,v,by linear_combination e⟩

private theorem signed_bound (a b c : ℤ) : |a|-|b|-|c|≤|a+b+c| := by
  have first := abs_add_le (a+b+c) (-c)
  have second := abs_add_le (a+b) (-b)
  simp only [add_neg_cancel_right,abs_neg] at first second
  omega

/-- Unsorted signed rows can be used directly, e.g. a row of a quaternion rotation. -/
theorem raw_row_transfer (P : ℕ) (a b c : ℤ) (hp : 0<P)
    (norm : a^2+b^2+c^2=(P:ℤ)^2) (small : 2*(a+b+c)^2≤(P:ℤ)^2)
    (realizes : Realizes P a b c) (d : ℕ) : 6*(OMA.S_oeis_a375204.a (P^2*d)).toNat^2≤P^2*d := by
  have go (u v w : ℤ) (hw : |w|≤|v|) (hv : |v|≤|u|)
      (nm : u^2+v^2+w^2=(P:ℤ)^2) (sm : 2*(u+v+w)^2≤(P:ℤ)^2)
      (rr : Realizes P u v w) := row_transfer P |u| |v| |w| |u+v+w| hp
        (abs_nonneg _) hw hv (by simpa only [sq_abs] using nm) (signed_bound u v w)
        (by simpa only [sq_abs] using sm) (change_signs rr) d
  rcases le_total |b| |a| with ba|ab
  · rcases le_total |c| |b| with cb|bc
    · exact go a b c cb ba norm small realizes
    · rcases le_total |c| |a| with ca|ac
      · exact go a c b bc ca (by linarith only [norm]) (by linarith only [small]) (sw23 realizes)
      · exact go c a b ba ac (by linarith only [norm]) (by linarith only [small]) (sw12 (sw23 realizes))
  · rcases le_total |c| |a| with ca|ac
    · exact go b a c ca ab (by linarith only [norm]) (by linarith only [small]) (sw12 realizes)
    · rcases le_total |c| |b| with cb|bc
      · exact go b c a ac cb (by linarith only [norm]) (by linarith only [small]) (sw23 (sw12 realizes))
      · exact go c b a ab bc (by linarith only [norm]) (by linarith only [small]) (sw12 (sw23 (sw12 realizes)))

end OMA.ThreeSquareRow

namespace OMA.ThreeSquareRow

/-- An Euler quaternion row, with any independent input signs. -/
theorem euler_realizes (P : ℕ) (a b c d e f g : ℤ)
    (norm : a^2+b^2+c^2+d^2=(P:ℤ))
    (es : e^2=1) (fs : f^2=1) (gs : g^2=1) :
    Realizes P ((a^2+b^2-c^2-d^2)*e) (2*(b*c-a*d)*f) (2*(b*d+a*c)*g) := by
  intro x y z
  refine ⟨2*(b*c+a*d)*(e*x)+(a^2-b^2+c^2-d^2)*(f*y)+2*(c*d-a*b)*(g*z),
    2*(b*d-a*c)*(e*x)+2*(c*d+a*b)*(f*y)+(a^2-b^2-c^2+d^2)*(g*z),?_⟩
  rw [←norm]
  calc
    _ = (a^2+b^2+c^2+d^2)^2*((e*x)^2+(f*y)^2+(g*z)^2) := by
      simp only [mul_pow,es,fs,gs,one_mul]
    _ = _ := by ring

theorem cube_row_transfer (P : ℕ) (a b c d e f g : ℤ) (hp : 0<P)
    (norm : a^2+b^2+c^2+d^2=(P:ℤ)) (es : e^2=1) (fs : f^2=1) (gs : g^2=1)
    (small : 2*((a^2+b^2-c^2-d^2)*e+2*(b*c-a*d)*f+2*(b*d+a*c)*g)^2≤(P:ℤ)^2)
    (n : ℕ) : 6*(OMA.S_oeis_a375204.a (P^2*n)).toNat^2≤P^2*n := by
  apply raw_row_transfer P _ _ _ hp _ small (euler_realizes P a b c d e f g norm es fs gs) n
  rw [←norm]
  simp only [mul_pow,es,fs,gs,mul_one]
  ring

private theorem square_residues (p : ℕ) (hp : p.Prime) (big : 7<p) :
    ¬4∣3*p^2 ∧ ((3*p^2)%7=3 ∨ (3*p^2)%7=5 ∨ (3*p^2)%7=6) := by
  have no2 : ¬2∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have no7 : ¬7∣p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have eqn (k : ℕ) : (3*p^2)%k=(3*(p%k)^2)%k :=
    (Nat.ModEq.refl 3).mul ((Nat.mod_modEq p k).symm.pow 2)
  have odd : p%4=1 ∨ p%4=3 := by omega
  have lim : p%7<7 := Nat.mod_lt _ (by decide)
  have rem : p%7≠0 := by omega
  constructor
  · have v := eqn 4
    rcases odd with h|h <;> rw [h] at v <;> omega
  · rw [eqn 7]
    have tab : ∀ i : Fin 7, i.val≠0 →
        (3*i.val^2)%7=3 ∨ (3*i.val^2)%7=5 ∨ (3*i.val^2)%7=6 := by decide +kernel
    exact tab ⟨_,lim⟩ rem

private theorem units_of_norm_three (u v w : ℤ) (norm : 3=u^2+v^2+w^2) : u^2=1 := by
  have lim (a b c : ℤ) (e : 3=a^2+b^2+c^2) : a^2≤1 := by
    have h : a^2≤3 := by nlinarith only [e,sq_nonneg b,sq_nonneg c]
    have lo : -1≤a := by
      by_contra! hh
      have u : a≤ -2 := by omega
      nlinarith only [h,mul_nonneg (show 0≤ -2-a by omega) (show 0≤ -2-a by omega),u]
    have hi : a≤1 := by
      by_contra! hh
      have u : 2≤a := by omega
      nlinarith only [h,mul_nonneg (show 0≤a-2 by omega) (show 0≤a-2 by omega),u]
    interval_cases a <;> decide
  have l₂ := lim v w u (by linarith only [norm])
  have l₃ := lim w u v (by linarith only [norm])
  linarith only [norm,l₂,l₃,lim u v w norm]

/-- The seven-adic bound on the 3p² shell yields a p-primitive short vector. -/
theorem primitive_short_cube (p : ℕ) (hp : p.Prime) (big : 7<p) :
    ∃ x y z : ℤ, 3*(p:ℤ)^2=x^2+y^2+z^2 ∧ 2*x^2≤(p:ℤ)^2 ∧
      ¬((p:ℤ)∣x ∧ (p:ℤ)∣y ∧ (p:ℤ)∣z) := by
  classical
  have pp : 0<(p:ℤ) := by exact_mod_cast hp.pos
  have p2 : 1<p^2 := by nlinarith only [big]
  obtain ⟨nod,rem⟩ := square_residues p hp big
  have small := OMA.R_oeis_a375204_R2_H1_R1.seven_short (3*p^2) (by omega) nod rem
  let N := 3*p^2
  have castN : (N:ℤ)=3*(p:ℤ)^2 := by simp [N]
  have ex : ∃ x : ℕ, ∃ y z : ℤ, (N:ℤ)=(x:ℤ)^2+y^2+z^2 := by
    refine ⟨p,p,p,?_⟩;rw [castN];ring
  change 6*(OMA.S_oeis_a375204.a N).toNat^2≤N at small
  rw [OMA.S_oeis_a375204.a,dif_pos ex,Int.toNat_natCast] at small
  obtain ⟨y,z,rr⟩ := Nat.find_spec ex
  have rep := castN.symm.trans rr
  have lim : 2*(Nat.find ex:ℤ)^2≤(p:ℤ)^2 := by
    have h : 6*Nat.find ex^2≤3*p^2 := small
    exact_mod_cast (show 2*Nat.find ex^2≤p^2 by omega)
  refine ⟨_,y,z,rep,lim,?_⟩
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
  rw [hu,hv,hw] at rep
  have norm : 3=u^2+v^2+w^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos pp).ne'
    linear_combination rep
  have us := units_of_norm_three u v w norm
  rw [hu,mul_pow,us,mul_one] at lim
  nlinarith only [lim,sq_pos_of_pos pp]

end OMA.ThreeSquareRow

namespace OMA.ThreeSquareRow
open OMA.S_oeis_a375204

/-- Multiplication of the input by the square of any odd prime forces
the least coordinate into the cone `6m² ≤ n`. -/
theorem odd_prime_square (n p : ℕ) (hp : p.Prime) (odd : 2 < p) :
    6*(a (p^2*n)).toNat^2 ≤ p^2*n := by
  by_cases big : 7 < p
  · obtain ⟨x,y,z,eqx,short,prim⟩ := primitive_short_cube p hp big
    obtain ⟨a,b,c,d,norm,h0,h1,h2,h3⟩ :=
      OMA.PrimeLift.norm_prime_annihilator p hp odd x y z eqx.symm prim
    obtain ⟨e,f,g,es,fs,gs,row⟩ :=
      OMA.PrimeLift.cube_of_annihilator p hp odd x y z a b c d eqx.symm prim norm h0 h1 h2 h3
    exact cube_row_transfer p a b c d e f g hp.pos norm es fs gs (row ▸ short) n
  · have choices : p=3 ∨ p=5 ∨ p=7 := by
      have t : ∀ p : Fin 8, p.val.Prime → 2<p.val → p.val=3 ∨ p.val=5 ∨ p.val=7 := by decide
      exact t ⟨p,by omega⟩ hp odd
    rcases choices with rfl|rfl|rfl
    · exact cube_row_transfer 3 0 1 1 1 1 1 (-1) hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) n
    · exact cube_row_transfer 5 0 1 0 2 1 1 1 hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) n
    · exact cube_row_transfer 7 1 1 1 2 1 1 1 hp.pos (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- The same bound holds for every square multiplier with an odd prime divisor. -/
theorem square_with_odd_factor (n D p : ℕ) (hp : p.Prime) (odd : 2 < p) (dvd : p ∣ D) :
    6*(a (D^2*n)).toNat^2 ≤ D^2*n := by
  obtain ⟨k,rfl⟩ := dvd
  simpa only [mul_pow, mul_assoc] using odd_prime_square (k^2*n) p hp odd

end OMA.ThreeSquareRow

theorem OMA.solution : OMA.R_oeis_a375204_R2_H1_R1.H2 := by
  intro d p _ hp large
  simpa only [Nat.mul_comm d (p^2)] using
    OMA.ThreeSquareRow.odd_prime_square d p hp (by omega)
