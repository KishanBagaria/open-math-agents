import OMAReductions.R_oeis_a067992_R2

namespace OMA.FourReflection
open Finset OMA.R_oeis_a067992_R2

/-- Reflection in a multiple of the modulus pairs the two open tails. A
coprime residue at the cut itself contributes one more term. -/
theorem reflected_prefix {b M r : Nat} (hb : 1<b) (hm : b∣M) (hr : r<M) :
    ((range r).filter (Nat.Coprime b)).card +
      ((range (M-r)).filter (Nat.Coprime b)).card +
      (if Nat.Coprime b r then 1 else 0) = ((range M).filter (Nat.Coprime b)).card := by
  let S := (range (M-r)).filter (Nat.Coprime b)
  let T := (range M).filter (Nat.Coprime b)
  have zero {j : Nat} (h : Nat.Coprime b j) : 0<j := by
    by_contra! h'
    obtain rfl : j=0 := by omega
    simp at h
    omega
  have image : S.image (M-·) = T.filter (fun j => r<j) := by
    ext j
    simp only [S,T,mem_image,mem_range,mem_filter]
    constructor
    · rintro ⟨i,⟨hi,hc⟩,rfl⟩
      have hp := zero hc
      exact ⟨⟨by omega,reflect_coprime hm (by omega) hc⟩,by omega⟩
    · rintro ⟨⟨hj,hc⟩,hrj⟩
      exact ⟨M-j,⟨by omega,reflect_coprime hm (by omega) hc⟩,by omega⟩
  have inj : Set.InjOn (M-·) (S : Set Nat) := by
    intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    change M-i=M-j at e
    omega
  have card := congrArg Finset.card image
  rw [card_image_of_injOn inj] at card
  have left : T.filter (fun j => ¬r<j)=(range (r+1)).filter (Nat.Coprime b) := by
    ext j; simp only [T,mem_filter,mem_range];omega
  have parts := card_filter_add_card_filter_not (fun j => r<j) (s:=T)
  rw [←card,left] at parts
  change ((range (M-r)).filter (Nat.Coprime b)).card+_= _ at parts
  have succ := Nat.count_succ (Nat.Coprime b) (n:=r)
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range] at succ
  rw [succ] at parts
  simpa only [T,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using parts

private theorem shift (b r k : Nat) :
    ((range (r+k*b)).filter (Nat.Coprime b)).card =
      ((range r).filter (Nat.Coprime b)).card + k*b.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.count_eq_card_filter_range,
      Nat.count_add' (Nat.Coprime b) (r+k*b) b]
    simp only [Nat.coprime_add_self_right,Nat.count_eq_card_filter_range,
      ←Nat.totient_eq_card_coprime,ih]
    omega

/-- At least one of two complementary reduced residue classes satisfies a
strict two-unit surplus, for every representative of that class. -/
theorem four_residue_pair {u r : Nat} (hu : 1<u) (hr : r<u)
    (evenu : 2∣u) (cop : Nat.Coprime u r) :
    (∀ k : Nat, 4*((range (r+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(r+k*u))).filter (Nat.Coprime u)).card) ∨
    (∀ k : Nat, 4*((range (u-r+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(u-r+k*u))).filter (Nat.Coprime u)).card) := by
  have base := reflected_prefix hu (dvd_refl u) hr
  have high := reflected_prefix hu (Nat.dvd_mul_left u 4)
    (Nat.mul_lt_mul_of_pos_left hr (by decide : 0<4))
  have no : ¬ Nat.Coprime u (4*r) := fun h =>
    (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2,Nat.prime_two,evenu,dvd_trans (by decide : 2∣4) (Nat.dvd_mul_right _ _)⟩) h
  rw [if_pos cop] at base
  rw [if_neg no,show 4*u-4*r=4*(u-r) by omega] at high
  have sum4 : ((range (4*u)).filter (Nat.Coprime u)).card =
      4*((range u).filter (Nat.Coprime u)).card := by
    simpa [Nat.mul_comm,Nat.totient_eq_card_coprime] using below_blocks u 4
  have propagate (z : Nat) (h : 4*((range z).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*z)).filter (Nat.Coprime u)).card) (k : Nat) :
      4*((range (z+k*u)).filter (Nat.Coprime u)).card + 2 ≤
      ((range (4*(z+k*u))).filter (Nat.Coprime u)).card := by
    rw [show 4*(z+k*u)=4*z+(4*k)*u by ring,shift,shift]
    rw [Nat.mul_assoc]
    omega
  by_cases h : 4*((range r).filter (Nat.Coprime u)).card+2 ≤
      ((range (4*r)).filter (Nat.Coprime u)).card
  · exact Or.inl (propagate r h)
  · exact Or.inr (propagate (u-r) (by omega))

/-- In a zero-drift case the sum of the two surpluses is exactly the
contribution of the two reflected cut points. -/
theorem neutral_pair_sum {d u r : Nat} (hd : 1<d) (hu : 1<u) (hr : r<d*u)
    (cop : Nat.Coprime u r)
    (neutral : d*(d*u).totient = 2*(d*u.totient) + 2*(d*u).totient) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let s := d*u-r
    C (d*u) (d*r)+C (d*u) (d*s) =
      2*(C u r+C u s)+2*(C (d*u) r+C (d*u) s)+2+
        2*(if Nat.Coprime (d*u) r then 1 else 0) := by
  dsimp only
  have hb : 1<d*u := hu.trans_le (Nat.le_mul_of_pos_left u (by omega))
  have A := reflected_prefix hu (Nat.dvd_mul_left u d) hr
  have B := reflected_prefix hb (dvd_refl (d*u)) hr
  have E := reflected_prefix hb (Nat.dvd_mul_left (d*u) d)
    (Nat.mul_lt_mul_of_pos_left hr (by omega : 0<d))
  have hbad : ¬Nat.Coprime (d*u) (d*r) := fun h => by
    have bad := Nat.dvd_gcd (Nat.dvd_mul_right d u) (Nat.dvd_mul_right d r)
    rw [h] at bad
    have := Nat.eq_one_of_dvd_one bad
    omega
  have j : d*(d*u)-d*r=d*(d*u-r) := (Nat.mul_sub _ _ _).symm
  rw [if_pos cop] at A
  rw [if_neg hbad,j] at E
  have Au := below_blocks u d
  have Bd := below_blocks (d*u) 1
  have Ed := below_blocks (d*u) d
  simp only [Nat.mul_one] at Bd
  dsimp only at Au Ed
  rw [Nat.mul_comm u d,Nat.mul_comm u.totient d] at Au
  rw [Nat.mul_comm (d*u) d,Nat.mul_comm (d*u).totient d] at Ed
  omega

/-- At zero drift, one whole residue class in every reflected pair has
positive surplus in the inequality used by the greedy recurrence. -/
theorem neutral_pair_classes {d u r : Nat} (hd : 1<d) (hu : 1<u) (hr : r<d*u)
    (cop : Nat.Coprime u r)
    (neutral : d*(d*u).totient = 2*(d*u.totient) + 2*(d*u).totient) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v + 2*C (d*u) v + 1 ≤ C (d*u) (d*v)
    (∀ k : Nat, ok (r+k*(d*u))) ∨ (∀ k : Nat, ok (d*u-r+k*(d*u))) := by
  let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
  let ok := fun v => 2*C u v + 2*C (d*u) v + 1 ≤ C (d*u) (d*v)
  have lift (v k : Nat) (h : ok v) : ok (v+k*(d*u)) := by
    dsimp only [ok,C] at h ⊢
    have p := shift u v (k*d)
    have q := shift (d*u) v k
    have e := shift (d*u) (d*v) (d*k)
    rw [show v+(k*d)*u=v+k*(d*u) by ring] at p
    rw [show d*(v+k*(d*u))=d*v+(d*k)*(d*u) by ring,p,q,e]
    have rate : (d*k)*(d*u).totient =
        2*((k*d)*u.totient)+2*(k*(d*u).totient) := by
      calc (d*k)*(d*u).totient = k*(d*(d*u).totient) := by ring
           _ = _ := by rw [neutral];ring
    omega
  have sum := neutral_pair_sum hd hu hr cop neutral
  change C (d*u) (d*r) + C (d*u) (d*(d*u-r)) = _ at sum
  change (∀ k,ok (r+k*(d*u))) ∨ (∀ k,ok (d*u-r+k*(d*u)))
  by_cases h : ok r
  · exact Or.inl (fun k => lift r k h)
  · apply Or.inr
    intro k
    apply lift
    dsimp only [ok] at h ⊢
    change _ = 2*(C u r + C u (d*u-r))+
      2*(C (d*u) r+C (d*u) (d*u-r))+2+
      2*(if Nat.Coprime (d*u) r then 1 else 0) at sum
    omega

/-- When the reduced denominator is odd and divisible by three, the
six-dilation inequality consequently holds on at least one entire class
of every complementary pair of reduced residues modulo six times u. -/
theorem six_residue_pair {u r : Nat} (hu : 1<u) (hr : r<6*u) (cop : Nat.Coprime u r)
    (odd : ¬ 2∣u) (three : 3∣u) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v+2*C (6*u) v+1≤C (6*u) (6*v)
    (∀ k : Nat, ok (r+k*(6*u))) ∨ (∀ k : Nat, ok (6*u-r+k*(6*u))) := by
  apply neutral_pair_classes (d:=6) (by decide) hu hr cop
  have h3 : (3*u).totient=3*u.totient := Nat.totient_mul_of_prime_of_dvd (by decide) three
  have h2 : Nat.Coprime 2 (3*u) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.prime_two.dvd_mul]
    simpa using odd)
  have six : (6*u).totient=3*u.totient := by
    rw [show 6*u=2*(3*u) by omega,Nat.totient_mul h2,h3,show (2:Nat).totient=1 by decide,one_mul]
  omega

theorem four_filter_eq {u : Nat} (evenu : 2∣u) (v : Nat) :
    (range v).filter (Nat.Coprime (4*u))=(range v).filter (Nat.Coprime u) := by
  ext j
  simp only [mem_filter,mem_range,Nat.coprime_mul_iff_left]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · intro ⟨lt,c⟩
    have h2 : Nat.Coprime 2 j := Nat.Coprime.of_dvd_left evenu c
    have h4 : Nat.Coprime 4 j := h2.pow_left 2
    exact ⟨lt,h4,c⟩

theorem four_residue_pair_official {u r : Nat} (hu : 1<u) (hr : r<u)
    (evenu : 2∣u) (cop : Nat.Coprime u r) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    let ok := fun v => 2*C u v+2*C (4*u) v+2 ≤ C (4*u) (4*v)
    (∀ k : Nat, ok (r+k*u)) ∨ (∀ k : Nat, ok (u-r+k*u)) := by
  dsimp only
  simp only [four_filter_eq evenu]
  have scale (x : Nat) : 2*x+2*x=4*x := by omega
  simpa only [scale] using four_residue_pair hu hr evenu cop

end OMA.FourReflection
