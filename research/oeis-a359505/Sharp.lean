import InverseTail

namespace OMA.InverseTail
open Finset

/-- Within a full residue interval, two possible common divisors are
equal or add to p. -/
theorem divisor_pair {p i j q r : Nat} (hp : p.Prime) (hq : q < p) (hr : r < p)
    (eq1 : (q^2*i*j ≡ 1 [MOD p])) (eq2 : (r^2*i*j ≡ 1 [MOD p])) :
    q=r ∨ q+r=p := by
  let : Fact p.Prime := ⟨hp⟩
  have cast (x : Nat) (hx : x^2*i*j≡1 [MOD p]) :
      (x:ZMod p)^2*((i:ZMod p)*j)=1 := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
    push_cast at e
    simpa only [mul_assoc] using e
  have eqr := cast r eq2
  have coef : (i:ZMod p)*j≠0 := fun e => by rw [e,mul_zero] at eqr;exact zero_ne_one eqr
  have delta : ((q:ZMod p)^2-(r:ZMod p)^2)*((i:ZMod p)*j)=0 := by
    linear_combination cast q eq1 - eqr
  have d := (mul_eq_zero.mp delta).resolve_right coef
  have pair : ((q:ZMod p)-r)*(q+r)=0 := by linear_combination d
  rcases mul_eq_zero.mp pair with e|e
  · left
    simpa only [ZMod.val_natCast_of_lt hq, ZMod.val_natCast_of_lt hr] using
      congrArg ZMod.val (sub_eq_zero.mp e)
  · by_cases h : q+r=0
    · exact Or.inl (by omega)
    have dvd := (ZMod.natCast_eq_zero_iff (q+r) p).mp (by push_cast;exact e)
    exact Or.inr (Nat.eq_of_dvd_of_lt_two_mul h dvd (by omega))

private theorem unique_multiplier {p T i j q r : Nat} (hp : p.Prime) (hT : T < p)
    (hi : 0 < i) (hj : 0 < j) (hq : q*i < p ∧ q*j < p ∧ p ≤ q*T ∧ (q^2*i*j ≡ 1 [MOD p]))
    (hr : r*i < p ∧ r*j < p ∧ p ≤ r*T ∧ (r^2*i*j ≡ 1 [MOD p])) : q=r := by
  have qp := (Nat.le_mul_of_pos_right q hi).trans_lt hq.1
  have rp := (Nat.le_mul_of_pos_right r hi).trans_lt hr.1
  by_cases one : i=1 ∧ j=1
  · obtain ⟨rfl,rfl⟩ := one
    have e : 1^2*1*1≡1 [MOD p] := by simp [Nat.ModEq]
    have x := divisor_pair hp qp hp.one_lt hq.2.2.2 e
    have y := divisor_pair hp rp hp.one_lt hr.2.2.2 e
    have nq : q≠1 := fun v => (Nat.not_le_of_gt hT) (by simpa [v] using hq.2.2.1)
    have nr : r≠1 := fun v => (Nat.not_le_of_gt hT) (by simpa [v] using hr.2.2.1)
    omega
  · have half (x : Nat) (xi : x*i < p) (xj : x*j < p) : x*2 < p := by
      rcases show 2 ≤ i ∨ 2 ≤ j by omega with h|h
      · exact (Nat.mul_le_mul_left x h).trans_lt xi
      · exact (Nat.mul_le_mul_left x h).trans_lt xj
    have x := half q hq.1 hq.2.1
    have y := half r hr.1 hr.2.1
    rcases divisor_pair hp qp rp hq.2.2.2 hr.2.2.2 with e|e  <;> omega

/-- After reduction by the full gcd, each admissible ordered coprime pair of
positive cofactors occurs at most once. -/
theorem large_shared_divisor_coprime_card (p T : Nat) (hp : p.Prime) (hT : T < p)
    (S : Finset (Nat×Nat))
    (hS : ∀ z∈S, 0 < z.1 ∧ z.1 < p ∧ z.2 < p ∧ z.1*z.2 ≡ 1 [MOD p] ∧
      ∃ q : Nat, q∣z.1 ∧ q∣z.2 ∧ p ≤ q*T) :
    S.card  ≤  (((Ico 1 T) ×ˢ (Ico 1 T)).filter (fun z : Nat×Nat => z.1.Coprime z.2)).card := by
  let g := fun z : Nat×Nat => z.1.gcd z.2
  let f := fun z : Nat×Nat => (z.1/g z,z.2/g z)
  have decomp (z : Nat×Nat) :
      g z*(f z).1=z.1 ∧ g z*(f z).2=z.2 := by
    exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)⟩
  have prop (z : Nat×Nat) (hz : z∈S) :
      0 < (f z).1 ∧ 0 < (f z).2 ∧ (f z).1 < T ∧ (f z).2 < T ∧
      (g z*(f z).1 < p ∧ g z*(f z).2 < p ∧ p ≤ g z*T ∧ (g z)^2*(f z).1*(f z).2≡1 [MOD p]) := by
    obtain ⟨za,ap,bp,mod,q,qa,qb,qT⟩ := hS z hz
    have gpos : 0 < g z := Nat.gcd_pos_of_pos_left _ za
    have qg := Nat.le_of_dvd gpos (Nat.dvd_gcd qa qb)
    have gT := qT.trans (Nat.mul_le_mul_right T qg)
    obtain ⟨a,b⟩ := decomp z
    have zp : 0 < z.2 := by
      by_contra! h
      have z0 : z.2=0 := by omega
      simp [z0,Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at mod
    have rh : g z*(f z).1 < p ∧ g z*(f z).2 < p := ⟨a ▸ ap,b ▸ bp⟩
    have posi : 0 < (f z).1 := by by_contra! zero;rw [show (f z).1=0 by omega,Nat.mul_zero] at a;omega
    have posj : 0 < (f z).2 := by by_contra! zero;rw [show (f z).2=0 by omega,Nat.mul_zero] at b;omega
    refine ⟨posi,posj,Nat.lt_of_mul_lt_mul_left (rh.1.trans_le gT),
      Nat.lt_of_mul_lt_mul_left (rh.2.trans_le gT),rh.1,rh.2,gT,?_⟩
    rwa [show (g z)^2*(f z).1*(f z).2=(g z*(f z).1)*(g z*(f z).2) by ring,a,b]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨a,b,at',bt',_⟩ := prop z hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨a,at'⟩,mem_Ico.mpr ⟨b,bt'⟩⟩,
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (hS z hz).1)⟩
  · intro x hx y hy e
    obtain ⟨a,b,_,_,xp⟩ := prop x hx
    obtain ⟨_,_,_,_,yp⟩ := prop y hy
    change f x=f y at e
    rw [←e] at yp
    have eg := unique_multiplier hp hT a b xp yp
    obtain ⟨x1,x2⟩ := decomp x
    obtain ⟨y1,y2⟩ := decomp y
    rw [eg,e] at x1 x2
    exact Prod.ext (x1.symm.trans y1) (x2.symm.trans y2)

theorem large_shared_divisor_sharp (p T : Nat) (hp : p.Prime) (hT : T < p)
    (S : Finset (Nat×Nat))
    (hS : ∀ z∈S, 0 < z.1 ∧ z.1 < p ∧ z.2 < p ∧ z.1*z.2 ≡ 1 [MOD p] ∧
      ∃ q : Nat, q∣z.1 ∧ q∣z.2 ∧ p ≤ q*T) : S.card ≤ (T-1)^2 := by
  apply (large_shared_divisor_coprime_card p T hp hT S hS).trans
  calc
    _ ≤ ((Ico 1 T) ×ˢ (Ico 1 T)).card := Finset.card_filter_le ..
    _ = (T-1)^2 := by simp [pow_two]

end OMA.InverseTail
