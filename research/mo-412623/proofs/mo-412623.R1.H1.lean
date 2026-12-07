import OMAReductions.R_mo_412623_R1

/-!
# Infinitely many divisions in Recamán's digit-count iteration

Source: Bernardo Recamán Santos, https://mathoverflow.net/questions/412623
Credit: @KishanBagaria
-/
namespace OMA.RecamanGrowth

abbrev digits (x : ℕ) := (Nat.digits 10 x).length

/-- For a trial run we multiply at each step. We verify separately that the
division branch of Recamán's actual map cannot intervene. -/
def trial (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => trial x i * digits (trial x i)

end OMA.RecamanGrowth

namespace OMA.RecamanFirst
open OMA.RecamanGrowth

theorem trial_pos (x : ℕ) (hx : 0<x) (i : ℕ) : 0<trial x i := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    exact Nat.mul_pos ih ((Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) _).2 (by simpa using (show 1≤trial x i by omega)))

theorem digits_trial_mono (x : ℕ) (hx : 0<x) : Monotone (fun i => digits (trial x i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have p := trial_pos x hx i
  have d := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) (trial x i)).2 (by simpa using (show 1≤trial x i by omega))
  exact Nat.le_length_digits_le 10 _ _ (Nat.le_mul_of_pos_right _ d)

theorem trial_product (x i : ℕ) : trial x i = x*(∏ j ∈ Finset.range i, digits (trial x j)) := by
  induction i with
  | zero => simp [trial]
  | succ i ih => rw [trial,Finset.prod_range_succ,←Nat.mul_assoc,←ih]

theorem trial_add (x a t : ℕ) : trial x (a+t)=trial (trial x a) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ,trial,trial,ih]

private theorem digit_shift {u j : ℕ} (hp : 0<u) : digits (u*10^j)=digits u+j := by
  have h := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) u).2 (by simpa using (show 1≤u by omega))
  change 0<digits u at h
  have lo := (Nat.lt_digits_length_iff (k:=digits u-1) (by decide : 1<10) u).1 (show digits u-1<digits u by omega)
  have hi := Nat.lt_base_pow_length_digits (m:=u) (by decide : 1<10)
  have gl := Nat.mul_le_mul_right (10^j) lo
  have gu := Nat.mul_lt_mul_of_pos_right hi (pow_pos (by decide : 0<10) j)
  rw [←pow_add] at gl gu
  have big := (Nat.lt_digits_length_iff (by decide : 1<10) _).2 gl
  have sml := (Nat.digits_length_le_iff (by decide : 1<10) _).2 gu
  change digits u-1+j<digits (u*10^j) at big
  change digits (u*10^j) ≤ digits u+j at sml
  omega

/-- An elementary integer estimate for the total drift in the normalized product. -/
private theorem narrow_product (E b M : ℕ) (space : 2*M*b<E) (i : ℕ) (hi : i≤M) :
    (E+b)^i < 2*E^i := by
  rw [Nat.mul_assoc 2 M b] at space
  have epos : 0<E := by omega
  have grow (i) (hi : i≤M) : (E-i*b)*(E+b)^i ≤ E*E^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have mul := Nat.mul_le_mul_right b hi
      have mul' := Nat.mul_le_mul_right b (show i≤M by omega)
      have s1 := Nat.sub_add_cancel (show (i+1)*b≤E by omega)
      have s2 := Nat.sub_add_cancel (show i*b≤E by omega)
      have nxt : (E-(i+1)*b)*(E+b) ≤ (E-i*b)*E := by
        have v := Nat.sub_le E ((i+1)*b)
        rw [Nat.succ_mul] at s1 v ⊢
        nlinarith only [congrArg (fun z => z*E) s1,congrArg (fun z => z*E) s2,
                        Nat.mul_le_mul_right b v]
      have t1 := Nat.mul_le_mul_right ((E+b)^i) nxt
      have t2 := Nat.mul_le_mul_right E (ih (by omega))
      rw [pow_succ,pow_succ]
      nlinarith only [t1,t2]
  have h1 := grow i hi
  have mul := Nat.mul_le_mul_right b hi
  have sub := Nat.sub_add_cancel (show i*b≤E by omega)
  have e' : E<2*(E-i*b) := by nlinarith only [space,mul,sub]
  by_contra! contrary
  have t1 := Nat.mul_le_mul_left (E-i*b) contrary
  have t2 := Nat.mul_lt_mul_of_pos_right e' (pow_pos epos i)
  nlinarith only [t1,t2,h1]


private theorem first_cross {x j : ℕ} (xlo : 2≤digits x) (before : digits x<10^j) :
    ∃ b, 10^j≤digits (trial x b) ∧ digits (trial x b)≤10^j+j := by
  have xp : 0<x := by
    by_contra! h
    have z : x=0 := by omega
    rw [z] at xlo
    exact (by decide : ¬2≤digits 0) xlo
  have mo := digits_trial_mono x xp
  have gain (i : ℕ) : i<trial x i := by
    induction i with
    | zero => exact xp
    | succ i ih =>
      have d : 2≤digits (trial x i) := xlo.trans (mo (Nat.zero_le i))
      have w := Nat.mul_le_mul_left (trial x i) d
      change i+1<trial x i*digits (trial x i)
      omega
  have ex : ∃ b, 10^j≤digits (trial x b) := by
    refine ⟨10^(10^j),?_⟩
    have hh := (Nat.lt_digits_length_iff (by decide : 1<10) _).2 (gain (10^(10^j))).le
    exact hh.le
  let b := Nat.find ex
  have bb : 10^j≤digits (trial x b) := Nat.find_spec ex
  have bp : 0<b := by
    by_contra! h
    have z : b=0 := by omega
    rw [z] at bb
    exact before.not_ge bb
  let prev := b-1
  have pb : prev+1=b := by dsimp [prev];omega
  have small : digits (trial x prev) < 10^j := by
    exact Nat.lt_of_not_ge (Nat.find_min ex (show prev < Nat.find ex by change b-1<b;omega))
  refine ⟨b,bb,?_⟩
  rw [←pb,trial]
  have up := Nat.le_length_digits_le 10 _ _ (Nat.mul_le_mul_left (trial x prev) small.le)
  change digits (trial x prev*digits (trial x prev))≤digits (trial x prev*10^j) at up
  rw [digit_shift (trial_pos x xp prev)] at up
  omega

/-- A short product window following a decade crossing. The accumulated
mantissa variation is less than a factor of two. -/
private theorem window_bounds {v j M : ℕ} (vp : 0<v)
    (lo : 10^j≤digits v) (up : digits v≤10^j+j)
    (space : 2*M*(j+M*(j+1))<10^j) (mpos : 0<M) :
    ∀ i≤M, digits v + j*i ≤ digits (trial v i) ∧ digits (trial v i) ≤ digits v+j*i+1 := by
  let E := 10^j
  let b := j+M*(j+1)
  change 2*M*b < E at space
  have mb := Nat.le_mul_of_pos_left b mpos
  have small : b≤E := by nlinarith only [mb,space]
  have init : digits v≤E+j := up
  have ep : 0<E := pow_pos (by decide : 0<10) _
  have m0 := digits_trial_mono v vp
  have corridor (i : ℕ) (hi : i≤M) : digits (trial v i) ≤ E+j+i*(j+1) := by
    induction i with
    | zero => simpa [trial] using init
    | succ i ih =>
      have q := ih (by omega)
      have coef := Nat.mul_le_mul_right (j+1) (show i≤M by omega)
      have z : digits (trial v i) ≤ E+b := by dsimp [b];omega
      have ez : digits (trial v i)≤10^(j+1) := by
        rw [pow_succ];change _≤E*10;omega
      have w := Nat.le_length_digits_le 10 _ _ (Nat.mul_le_mul_left (trial v i) ez)
      change digits (trial v i*digits (trial v i))≤digits (trial v i*10^(j+1)) at w
      rw [digit_shift (trial_pos v vp i)] at w
      rw [trial,Nat.succ_mul]
      omega
  have both (i : ℕ) (hi : i≤M) : v*E^i ≤ trial v i ∧ trial v i ≤ v*(E+b)^i := by
    induction i with
    | zero => simp [trial]
    | succ i ih =>
      obtain ⟨l,u⟩ := ih (by omega)
      have q := corridor i (by omega)
      have coef := Nat.mul_le_mul_right (j+1) (show i≤M by omega)
      have z : digits (trial v i)≤E+b := by dsimp [b];omega
      have zlo : E≤digits (trial v i) := lo.trans (m0 (Nat.zero_le i))
      rw [trial,pow_succ,pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
      exact ⟨Nat.mul_le_mul l zlo,Nat.mul_le_mul u z⟩
  intro i hi
  obtain ⟨l,u⟩ := both i hi
  have drift := narrow_product E b M space i hi
  have tw := Nat.mul_lt_mul_of_pos_left drift vp
  have lbound := Nat.le_length_digits_le 10 _ _ l
  change digits (v*(10^j)^i) ≤ digits (trial v i) at lbound
  rw [←pow_mul,digit_shift vp] at lbound
  have z : trial v i ≤ (v*E^i)*10 := by nlinarith only [u,tw,Nat.zero_le (v*E^i)]
  have ub := Nat.le_length_digits_le 10 _ _ z
  change digits (trial v i) ≤ digits ((v*(10^j)^i)*10^1) at ub
  rw [←pow_mul,digit_shift (Nat.mul_pos vp (pow_pos (by decide : 0<10) _)),digit_shift vp] at ub
  exact ⟨lbound,ub⟩


/-- For a fixed positive seed whose digit counts begin below 10^j, the
multiplication-only orbit attains every term of a long arithmetic progression
of digit counts in the next decimal decade. -/
theorem decimal_window (x j y : ℕ) (xlo : 2≤digits x) (before : digits x<10^j)
    (_jp : 0<j) (space : 2*(10*y+4)*(j+(10*y+4)*(j+1)) < 10^j) :
    ∃ b a : ℕ, 10^j≤a ∧ a+4*y*j≤2*10^j ∧
      ∀ t≤4*y, digits (trial x (b+t))=a+t*j := by
  obtain ⟨b,first,last⟩ := first_cross xlo before
  have xp : 0<x := by
    by_contra! h
    have z : x=0 := by omega
    rw [z] at xlo
    exact (by decide : ¬2≤digits 0) xlo
  let v := trial x b
  have vp : 0<v := trial_pos x xp b
  let m := 4*y
  have bound := window_bounds (v:=v) vp first last space (by omega)
  have mono := digits_trial_mono v vp
  have travel (i t : ℕ) : digits (trial v i)+t*j ≤ digits (trial v (i+t)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have least : 10^j ≤ digits (trial v (i+t)) := first.trans (mono (Nat.zero_le _))
      have u := Nat.le_length_digits_le 10 _ _ (Nat.mul_le_mul_left (trial v (i+t)) least)
      change digits ((trial v (i+t))*10^j) ≤ digits (trial v (i+t)*digits (trial v (i+t))) at u
      rw [digit_shift (trial_pos v vp _)] at u
      change digits (trial v i) + (t+1)*j ≤ digits (trial v (i+t)*digits (trial v (i+t)))
      rw [Nat.succ_mul]
      omega
  have bm := bound m (by dsimp [m];omega)
  have geom : ∃ h≤m, ∀ t≤m, digits (trial v (h+t))=digits (trial v h)+t*j := by
    by_cases z : digits (trial v m)=digits v+j*m
    · refine ⟨0,Nat.zero_le _,fun t ht => ?_⟩
      have tv := travel t (m-t)
      rw [Nat.add_sub_of_le ht,z] at tv
      have c := Nat.sub_add_cancel ht
      have cm := congrArg (fun n => j*n) c
      have w := bound t (by dsimp [m] at ht;omega)
      change digits (trial v (0+t))=digits v+t*j
      rw [Nat.zero_add]
      nlinarith only [tv,cm,w.1]
    · refine ⟨m,le_rfl,fun t ht => ?_⟩
      have tv := travel m t
      have w := bound (m+t) (by dsimp [m] at ht ⊢;omega)
      have mid : digits (trial v m)=digits v+j*m+1 := by omega
      nlinarith only [tv,w.2,mid]
  obtain ⟨h,hm,ap⟩ := geom
  refine ⟨b+h,digits (trial v h),first.trans (mono (Nat.zero_le _)),?_,?_⟩
  · have bEnd := bound (h+m) (by dsimp [m] at hm ⊢;omega)
    have apEnd := ap m le_rfl
    have age : (h+m) ≤ 10*y+4 := by dsimp [m] at hm ⊢;omega
    have z := Nat.mul_le_mul_left j age
    have w : j+(10*y+4)*(j+1) < 10^j := (Nat.le_mul_of_pos_left _ (show 0<2*(10*y+4) by omega)).trans_lt space
    change digits v≤10^j+j at last
    change digits (trial v h)+m*j ≤ 2*10^j
    nlinarith only [bEnd.2,apEnd,z,last,w]
  · intro t ht
    rw [Nat.add_assoc,trial_add]
    exact ap t ht

end OMA.RecamanFirst

namespace OMA.RecamanFirst

/-- Round upward to a square with a prescribed base residue in a weighted
quadratic sequence. The overshoot grows linearly with the rounded base. -/
theorem round_square (X c k r : ℕ) (hc : 0 < c) (hk : 0 < k) :
    ∃ A : ℕ, A ≡ r [MOD k] ∧ X ≤ c*A^2 ∧ c*A^2 ≤ X+4*c*k*A ∧
      ∀ M : ℕ, X < c*M^2 → A ≤ M+2*k := by
  let q := (X/c).sqrt
  let A := (q/k+1)*k + r%k
  have qr := Nat.mod_add_div q k
  have ql := Nat.mod_lt q hk
  have rl := Nat.mod_lt r hk
  have qa : q < A := by dsimp [A]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q/k) k]; omega
  have aq : A ≤ q+2*k := by dsimp [A]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q/k) k]; omega
  have sq : c*q^2 ≤ X := calc
    c*q^2 ≤ c*(X/c) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ ≤ X := Nat.mul_div_le X c
  have up : X < c*(q+1)^2 := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_sqrt' _)
  have hi : X ≤ c*A^2 := le_trans up.le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hstep : A^2 ≤ q^2+4*k*A := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le qa.le
    have m := Nat.mul_le_mul (by omega : j ≤ 2*k) (by omega : A+q ≤ 2*A)
    rw [hj] at m ⊢
    nlinarith
  refine ⟨A,?_,hi,?_,?_⟩
  · dsimp [A]
    exact Nat.mul_modulus_add_modEq_iff.mpr (Nat.mod_modEq _ _)
  · calc c*A^2 ≤ c*(q^2+4*k*A) := Nat.mul_le_mul_left _ hstep
         _ = c*q^2+4*c*k*A := by ring
         _ ≤ X+4*c*k*A := by omega
  · intro M hM
    have hqm : q < M := by
      by_contra! hm
      have hle := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hm 2)
      omega
    omega

theorem smooth_in_progression {s k a : ℕ} (hs : 1000 ≤ s) (hk : 1 ≤ k)
    (hks : k+2 ≤ s) (hodd : Odd k) (alo : 10*s^144 ≤ a)
    (ahi : a+4*(s^64)*k ≤ 20*s^144) :
    ∃ t c f g : ℕ, t ≤ 4*s^64 ∧ 0<c ∧ 0<f ∧ 0<g ∧ c ≤ s^64 ∧ f ≤ s^64 ∧
      g ≤ s^64 ∧ a+t*k = c*f*g := by
  obtain ⟨u,hu⟩ := hodd
  let X := a+2*s^64*k
  let c := k*s^24+1
  have s1 : 1 ≤ s := by omega
  have sp (e : ℕ) : 0 < s^e := Nat.pow_pos (by omega : 0 < s)
  have powers {i j : ℕ} (h : i ≤ j) : s^i ≤ s^j := Nat.pow_le_pow_right s1 h
  have cb : s^24 ≤ c := by dsimp [c]; nlinarith [Nat.mul_le_mul_right (s^24) hk]
  have cp : 0 < c := by dsimp [c]; omega
  have cu : c ≤ s^26 := by
    have m := Nat.mul_le_mul_right (s^24) (show k+1 ≤ s by omega)
    have p := powers (by decide : 25 ≤ 26)
    dsimp [c]; rw [show s^25 = s*s^24 by ring] at p
    nlinarith [sp 24]
  have xc : X ≤ 20*s^144 := by
    dsimp [X]; nlinarith [Nat.zero_le (s^64*k)]
  have xlow : s^64 < X := by
    have := powers (by decide : 64 ≤ 144)
    dsimp [X]; nlinarith [sp 144, Nat.zero_le (s^64*k)]
  obtain ⟨A,hAm,hAX,haErr,haCap⟩ := round_square X c k ((u+1)*(a+1)) cp hk
  have au : A ≤ s^61 := by
    have ltA : X < c*(5*s^60)^2 := calc
      X ≤ 20*s^144 := xc
      _ < 25*s^144 := by nlinarith [sp 144]
      _ = s^24*(5*s^60)^2 := by ring
      _ ≤ c*(5*s^60)^2 := Nat.mul_le_mul_right _ cb
    have hA := haCap _ ltA
    have sk : s ≤ s^60 := by simpa using powers (by decide : 1 ≤ 60)
    have m := Nat.mul_le_mul_right (s^60) (by omega : 7 ≤ s)
    rw [show s^61 = s*s^60 by ring]
    omega
  let E := c*A^2-X
  have eEq : E+X=c*A^2 := Nat.sub_add_cancel hAX
  have eCap : E ≤ 4*c*k*A := by omega
  obtain ⟨B,hBm,hBE,hbErr,hbCap⟩ := round_square E c k (A+(k-1)) cp hk
  have bu : B ≤ s^32 := by
    have ltB : E < c*(3*s^31)^2 := calc
      E ≤ 4*c*k*A := eCap
      _ ≤ 4*c*s*s^61 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : k ≤ s)) au
      _ = c*(4*s^62) := by ring
      _ < c*(9*s^62) := Nat.mul_lt_mul_of_pos_left (by nlinarith [sp 62]) cp
      _ = c*(3*s^31)^2 := by ring
    have hb := hbCap _ ltB
    have sk : s ≤ s^31 := by simpa using powers (by decide : 1 ≤ 31)
    have m := Nat.mul_le_mul_right (s^31) (by omega : 5 ≤ s)
    rw [show s^32 = s*s^31 by ring]
    omega
  have err : 4*c*k*B ≤ s^64 := calc
    4*c*k*B ≤ 4*s^26*s*s^32 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 cu) (by omega : k ≤ s)) bu
    _ = 4*s^59 := by ring
    _ ≤ s*s^59 := Nat.mul_le_mul_right _ (by omega)
    _ = s^60 := by ring
    _ ≤ s^64 := powers (by decide)
  have ba : B < A := by
    by_contra! hab
    have m := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab 2)
    omega
  let F := A-B
  let G := A+B
  have bf : B+F = A := by dsimp [F]; omega
  have deq : c*B^2+c*F*G=c*A^2 := by
    dsimp [G]
    rw [← bf]; ring
  have upper : c*F*G ≤ X := by omega
  have lower : X ≤ c*F*G+s^64 := by omega
  have ac : a ≤ c*F*G := by
    have m := Nat.mul_le_mul_left (s^64) hk
    dsimp [X] at lower
    nlinarith
  have hk1 : (2*(u+1)) = k+1 := by omega
  have mA : A+A ≡ a+1 [MOD k] := calc
    A+A ≡ (u+1)*(a+1)+(u+1)*(a+1) [MOD k] := hAm.add hAm
    _ = (2*(u+1))*(a+1) := by ring
    _ ≡ 1*(a+1) [MOD k] := by
      rw [hk1]
      exact (Nat.add_modEq_left (n := k) (a := 1)).mul_right _
    _ = a+1 := by simp
  have mB : B+1 ≡ A [MOD k] := calc
    B+1 ≡ A+(k-1)+1 [MOD k] := hBm.add_right 1
    _ = A+k := by omega
    _ ≡ A [MOD k] := Nat.add_modEq_right
  have mF : F ≡ 1 [MOD k] := by
    apply Nat.ModEq.add_right_cancel' B
    simpa [Nat.add_comm, bf] using mB.symm
  have mG : G ≡ a [MOD k] := by
    apply Nat.ModEq.add_right_cancel' 1
    calc G+1 = A+(B+1) := by dsimp [G]; omega
         _ ≡ A+A [MOD k] := mB.add_left A
         _ ≡ a+1 [MOD k] := mA
  have mc : c ≡ 1 [MOD k] := by simp [c]
  have md : c*F*G ≡ a [MOD k] := by simpa using (mc.mul mF).mul mG
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ac).mp md.symm
  have atEq : a+t*k=c*F*G := by rw [Nat.mul_comm t k]; omega
  have tu : t ≤ 4*s^64 := by
    have m : t*k ≤ (2*s^64)*k := by dsimp [X] at upper; omega
    have := Nat.le_of_mul_le_mul_right m hk
    omega
  have sumBound : G ≤ s^64 := calc
    G ≤ s^61+s^32 := Nat.add_le_add au bu
    _ ≤ 2*s^61 := by have := powers (by decide : 32 ≤ 61); omega
    _ ≤ s*s^61 := Nat.mul_le_mul_right _ (by omega)
    _ = s^62 := by ring
    _ ≤ s^64 := powers (by decide)
  refine ⟨t,c,F,G,tu,cp,?_,?_,le_trans cu (powers (by decide)),?_,sumBound,atEq⟩
  · dsimp [F]; omega
  · dsimp [G]; omega
  · dsimp [F]; exact le_trans (Nat.sub_le _ _) (le_trans au (powers (by decide)))

end OMA.RecamanFirst

namespace OMA.RecamanFirst
open OMA.RecamanGrowth

private theorem earlier_divides (x : ℕ) {a b : ℕ} (le : a≤b) : trial x a ∣ trial x b := by
  induction b, le using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i hi ih => exact ih.trans (dvd_mul_right _ _)

private theorem hit_progression (a j w : ℕ) (pos : 0<w) (cop : j.Coprime w) :
    ∃ t<w, w ∣ a+t*j := by
  let : NeZero w := ⟨pos.ne'⟩
  let u := ZMod.unitOfCoprime j cop
  let r : ZMod w := -(a : ZMod w) * (↑u⁻¹ : ZMod w)
  refine ⟨r.val,ZMod.val_lt _,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  change (a : ZMod w)+(-(a : ZMod w) * ↑u⁻¹) * (j : ZMod w)=0
  rw [←ZMod.coe_unitOfCoprime j cop]
  change (a : ZMod w)+(-(a : ZMod w)*↑u⁻¹)*↑u=0
  simp [mul_assoc]

private theorem collect_cube {x b a j y N w : ℕ} (ww : 0<w) (bound : w≤y)
    (cop : j.Coprime w) (prior : b+4*y<N)
    (block : ∀ t≤4*y, digits (trial x (b+t))=a+t*j) : w^3 ∣ trial x N := by
  obtain ⟨t,small,first⟩ := hit_progression a j w ww cop
  have hit (k : ℕ) (hk : t+k*w≤4*y) : w ∣ digits (trial x (b+(t+k*w))) := by
    rw [block _ hk, Nat.add_mul,←Nat.add_assoc]
    exact dvd_add first (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have h0 : w ∣ digits (trial x (b+t)) := by simpa using hit 0 (by omega)
  have h1 := hit 1 (by omega)
  have h2 := hit 2 (by omega)
  have d0 : w∣trial x (b+t+1) := by
    change w ∣ trial x (b+t)*digits (trial x (b+t))
    exact dvd_mul_of_dvd_right h0 _
  have d1 : w*w∣trial x (b+(t+1*w)+1) :=
    Nat.mul_dvd_mul (d0.trans (earlier_divides x (by omega))) h1
  have d2 : w*w*w∣trial x (b+(t+2*w)+1) :=
    Nat.mul_dvd_mul (d1.trans (earlier_divides x (by omega))) h2
  simpa only [pow_succ,pow_zero,one_mul] using d2.trans (earlier_divides x (show b+(t+2*w)+1≤N by omega))

/-- Two earlier blocks, with consecutive strides, guarantee divisibility by
every product of three positive integers at most y at any later index. -/
theorem collect_three_factors {x j y N b c a z u v w : ℕ}
    (early₁ : b+4*y<N) (early₂ : c+4*y<N)
    (block₁ : ∀ t≤4*y, digits (trial x (b+t))=a+t*j)
    (block₂ : ∀ t≤4*y, digits (trial x (c+t))=z+t*(j+1))
    (upos : 0<u) (vpos : 0<v) (wpos : 0<w) (ub : u≤y) (vb : v≤y) (wb : w≤y) :
    u*v*w ∣ trial x N := by
  by_cases zero : trial x N=0
  · rw [zero]; exact dvd_zero _
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) zero).mp
  intro p pp
  let e := max (u.factorization p) (max (v.factorization p) (w.factorization p))
  have bound (a : ℕ) (ha : 0<a) (small : a≤y) : p^(a.factorization p)≤y :=
    (Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans small
  have cap : p^e≤y := by
    dsimp [e]
    rcases le_total (v.factorization p) (w.factorization p) with h|h
    · rw [max_eq_right h]; rcases le_total (u.factorization p) (w.factorization p) with k|k
      · rw [max_eq_right k]; exact bound _ wpos wb
      · rw [max_eq_left k]; exact bound _ upos ub
    · rw [max_eq_left h]; rcases le_total (u.factorization p) (v.factorization p) with k|k
      · rw [max_eq_right k]; exact bound _ vpos vb
      · rw [max_eq_left k]; exact bound _ upos ub
  have cube : (p^e)^3 ∣ trial x N := by
    by_cases h : p ∣ j
    · have other : ¬ p ∣ j+1 := by
        intro next
        have one : p ∣ 1 := (Nat.dvd_add_iff_right h).mpr next
        exact pp.not_dvd_one one
      exact collect_cube (pow_pos pp.pos _) cap ((pp.coprime_iff_not_dvd.mpr other).symm.pow_right _) early₂ block₂
    · exact collect_cube (pow_pos pp.pos _) cap ((pp.coprime_iff_not_dvd.mpr h).symm.pow_right _) early₁ block₁
  rw [←pow_mul] at cube
  have exp := (pp.pow_dvd_iff_le_factorization zero).mp cube
  simp only [Nat.factorization_mul (Nat.mul_ne_zero upos.ne' vpos.ne') wpos.ne',
    Nat.factorization_mul upos.ne' vpos.ne',Finsupp.add_apply]
  dsimp [e] at exp
  omega

end OMA.RecamanFirst

namespace OMA.RecamanFirst
open OMA.RecamanGrowth

private theorem space_numerical {s j : ℕ} (slo : 1000≤s) (jlo : j+1≤s) (exp : s^143≤10^j) :
    2*(10*s^64+4)*(j+(10*s^64+4)*(j+1))<10^j := by
  have sp : 0<s := by omega
  have s1 : 1≤s^64 := Nat.one_le_pow _ _ sp
  have m : 10*s^64+4 ≤ s^65 := by
    rw [show s^65=s^64*s by ring]
    nlinarith [Nat.mul_le_mul_right (s^64) (show 14≤s by omega)]
  have mul := Nat.mul_le_mul m jlo
  have p66 : s^65*s=s^66 := by ring
  rw [p66] at mul
  have jpow : j≤s^66 := (show j≤s by omega).trans (by
    simpa using Nat.pow_le_pow_right sp (show 1≤66 by decide))
  have b : j+(10*s^64+4)*(j+1)≤2*s^66 := by omega
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left 2 m) b
  have simp_pow : 2*s^65*(2*s^66)=4*s^131 := by ring
  rw [simp_pow] at c
  have small : 4*s^131<s^132 := by
    rw [show s^132=s*s^131 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos sp _)
  exact (c.trans_lt small).trans_le ((Nat.pow_le_pow_right sp (by decide : 132≤143)).trans exp)

private theorem scale_size (w : ℕ) : 144*(w+10)+4 ≤ 10^(w+10) := by
  induction w with
  | zero => decide
  | succ w ih =>
    rw [show w+1+10=(w+10)+1 by omega,pow_succ]
    omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem first_division (x : ℕ) (hx : 0<x) : ∃ i, digits (trial x i) ∣ trial x i := by
  by_cases xlo : 2≤digits x
  · let r := digits x + 10
    let s := 10^r
    let j := 144*r-1
    let k := j+2
    let y := s^64
    have rp : 10≤r := by dsimp [r];omega
    have high : 144*r+4 ≤ s := scale_size (digits x)
    have jk : k=144*r+1 := by dsimp [k,j];omega
    have kj : k=j+2 := rfl
    have slo : 1000≤s := by omega
    have ksmall : k+2≤s := by omega
    have odd : Odd k := by
      rw [jk]
      exact ⟨72*r,by ring⟩
    have jp : 0<j := by dsimp [j];omega
    have verylarge : s^143≤10^j := by
      dsimp [s,j]
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have tiny : digits x<10^j := by
      have low : digits x<s := by dsimp [r] at high;omega
      have sp : 0<s := by omega
      have cmp := Nat.pow_le_pow_right sp (by decide : 1≤143)
      rw [pow_one] at cmp
      omega
    have takeWindow (i : ℕ) (ilo : j ≤ i) (ihi : i ≤ k) :
        ∃ b a : ℕ, 10^i≤a ∧ a+4*y*i≤2*10^i ∧
          ∀ t≤4*y,digits (trial x (b+t))=a+t*i := by
      have ep := Nat.pow_le_pow_right (by decide : 0<10) ilo
      exact decimal_window x i y xlo (tiny.trans_le ep) (by omega)
        (space_numerical slo (by omega) (verylarge.trans ep))
    obtain ⟨b,a,_,ub,old₁⟩ := takeWindow j le_rfl (by omega)
    obtain ⟨c,z,_,uc,old₂⟩ := takeWindow (j+1) (by omega) (by omega)
    obtain ⟨d,u,lo,hi,latest⟩ := takeWindow k (by omega) le_rfl
    have eqT : 10^k=10*s^144 := by
      dsimp [s]
      rw [jk,pow_succ,←pow_mul,Nat.mul_comm r 144,Nat.mul_comm]
    have a1 : 10*s^144≤u := eqT ▸ lo
    have a2 : u+4*s^64*k≤20*s^144 := by
      change u+4*s^64*k ≤ 2*10^k at hi
      rw [eqT] at hi
      omega
    obtain ⟨t,f,g,h,ht,fp,gp,hp,fy,gy,hy,feq⟩ :=
      smooth_in_progression slo (by omega : 1≤k) ksmall odd a1 a2
    have mono := digits_trial_mono x hx
    have earlier (idx offset stride : ℕ) (sk : stride<k)
        (top : offset+4*y*stride≤2*10^stride)
        (ap : ∀ t≤4*y,digits (trial x (idx+t))=offset+t*stride) : idx+4*y<d+t := by
      by_contra! rev
      have cmp := mono rev
      change digits (trial x (d+t)) ≤ digits (trial x (idx+4*y)) at cmp
      rw [latest t ht,ap _ le_rfl] at cmp
      have gap := Nat.pow_le_pow_right (by decide : 0<10) (show stride+1≤k by omega)
      rw [pow_succ] at gap
      have pos := pow_pos (by decide : 0<10) stride
      omega
    have got := collect_three_factors (early₁:=earlier b a j (by omega) ub old₁)
      (early₂:=earlier c z (j+1) (by omega) uc old₂) old₁ old₂ fp gp hp fy gy hy
    exact ⟨d+t,by rw [latest t ht,feq];exact got⟩
  · have pos := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) x).2 (by simpa using (show 1≤x by omega))
    change 0<digits x at pos
    have d1 : digits x=1 := by omega
    exact ⟨0,by change digits x∣x;rw [d1];exact one_dvd _⟩

end OMA.RecamanFirst

namespace OMA.RecamanFirst
open OMA.RecamanGrowth OMA.S_mo_412623

theorem first_division_iterate : OMA.R_mo_412623_R1.H1 := by
  intro x hx
  let m := fun v : ℕ => v*(Nat.digits 10 v).length
  have eq (i : ℕ) : m^[i] x = trial x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih];rfl
  obtain ⟨i,h⟩ := first_division x hx
  refine ⟨i,?_⟩
  change digits (m^[i] x) ∣ m^[i] x
  rw [eq]
  exact h

private theorem actual_positive {x : ℕ} (hx : 0<x) (L : ℕ) : 0<step^[L] x := by
  induction L with
  | zero => exact hx
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have dp := (Nat.lt_digits_length_iff (k:=0) (by decide : 1<10) _).2
      (by simpa using (show 1≤step^[L] x by omega))
    simp only [step]
    split
    · exact Nat.div_pos (Nat.le_of_dvd ih ‹_›) dp
    · exact Nat.mul_pos ih dp

private theorem change_orbit (x i : ℕ) (hit : digits (trial x i) ∣ trial x i) :
    ∃ j, digits (step^[j] x) ∣ step^[j] x := by
  induction i generalizing x with
  | zero => exact ⟨0,hit⟩
  | succ i ih =>
    by_cases yes : digits x ∣ x
    · exact ⟨0,yes⟩
    have eq : step x=trial x 1 := by change (if digits x ∣ x then x/digits x else x*digits x) = x*digits x; rw [if_neg yes]
    have split_at_one : trial x (i+1)=trial (trial x 1) i := by rw [Nat.add_comm i 1,trial_add]
    rw [split_at_one,←eq] at hit
    obtain ⟨j,h⟩ := ih _ hit
    exact ⟨j+1,by simpa only [Function.iterate_succ_apply] using h⟩

/-- Every tail of the actual multiply-or-divide orbit contains a division. -/
theorem divisions_unbounded (x : ℕ) (hx : 0<x) (L : ℕ) :
    ∃ N≥L, digits (step^[N] x) ∣ step^[N] x := by
  obtain ⟨i,w⟩ := first_division (step^[L] x) (actual_positive hx L)
  obtain ⟨j,h⟩ := change_orbit _ _ w
  exact ⟨j+L,by omega,by simpa only [Function.iterate_add_apply] using h⟩

end OMA.RecamanFirst

theorem OMA.solution : OMA.R_mo_412623_R1.H1 := OMA.RecamanFirst.first_division_iterate
