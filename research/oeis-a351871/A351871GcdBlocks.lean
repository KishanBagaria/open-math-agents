import Lean

/-!
# Long gcd runs and unbounded preperiod plus period in OEIS A351871

Write g(n) for the gcd of the pair at index n. For all positive d and L,
there are arbitrarily large coprime seeds with g(1) = ... = g(L) = d.
For d = 2 this gives mixed-parity examples whose gcd sequences violate
any specified upper bound on preperiod plus period. Eventual periodicity
for every individual mixed-parity start remains open.

The proof constructs integer affine families backwards from the end of a
prescribed block. It chooses the two terminal coordinates by the Chinese
remainder theorem, then chooses a translation that makes the normalized
pairs coprime. The last section combines these blocks with infinitely many
returns to gcd one. The file uses Lean 4.33.1 and the recurrence from
https://oeis.org/A351871.
-/


namespace OMA.S_oeis_a351871
def st (x y : Nat) : Nat → Nat × Nat
  | 0 => (x, y)
  | k + 1 =>
    ((st x y k).2,
      Nat.gcd (st x y k).1 (st x y k).2 + ((st x y k).1 + (st x y k).2) / Nat.gcd (st x y k).1 (st x y k).2)
def term (x y k : Nat) := (st x y k).1
end OMA.S_oeis_a351871


namespace OMA.CoprimeLines

/-- The elementary divisor characterization of primality. -/
def Atomic (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem atomic_factor (n : Nat) (h : 1 < n) : ∃ p, Atomic p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Atomic n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · have hd : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hn
        apply hp
        refine ⟨h,fun d hd => ?_⟩
        by_cases e : d=1
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction (fun f => hn ⟨d,hd,e,f⟩))
      obtain ⟨d,hd,d1,dn⟩ := hd
      have le := Nat.le_of_dvd (by omega : 0<n) hd
      have dz : d ≠ 0 := by intro e; simp [e] at hd; omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem atomic_coprime {p x : Nat} (hp : Atomic p) (h : ¬ p ∣ x) : p.Coprime x := by
  rcases hp.2 (p.gcd x) (Nat.gcd_dvd_left _ _) with e|e
  · exact e
  · exact False.elim (h (e ▸ Nat.gcd_dvd_right p x))

theorem Atomic.dvd_of_dvd_pow {p x n : Nat} (hp : Atomic p) (h : p ∣ x^n) : p ∣ x := by
  apply Classical.byContradiction
  intro hnp
  have hco := (atomic_coprime hp hnp).pow_right n
  have h1 := Nat.dvd_gcd (Nat.dvd_refl p) h
  rw [show p.gcd (x^n) = 1 from hco] at h1
  have := Nat.dvd_one.mp h1
  have := hp.1
  omega

theorem Atomic.dvd_mul {p x y : Nat} (hp : Atomic p) (h : p ∣ x*y) : p ∣ x ∨ p ∣ y := by
  by_cases hx : p ∣ x
  · exact Or.inl hx
  · exact Or.inr ((atomic_coprime hp hx).dvd_of_dvd_mul_left h)

theorem bezout (a b : Nat) : ∃ u v : Int, (a.gcd b : Int) = u*a + v*b := by
  induction a,b using Nat.gcd.induction with
  | H0 b => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨u,v,h⟩ := ih
    have hdiv := congrArg (fun n : Nat => (n : Int)) (Nat.mod_add_div b a)
    simp only [Int.natCast_add,Int.natCast_mul] at hdiv
    refine ⟨v-u*(b/a : Nat),u,?_⟩
    rw [Nat.gcd_rec, h, ← hdiv]
    grind +ring

theorem crt (B : Nat) (c : Nat → Int) : ∃ M : Nat, 0 < M ∧
    (∀ p, Atomic p → B < p → p.Coprime M) ∧
    ∃ x : Int, ∀ p, Atomic p → p ≤ B → p ∣ M ∧ (p : Int) ∣ x - c p := by
  induction B with
  | zero => exact ⟨1, by decide, fun _ _ _ => Nat.coprime_one_right _, 0,
      fun _ hp h => by have := hp.1; omega⟩
  | succ B ih =>
    obtain ⟨M,hM,future,x,res⟩ := ih
    let q := B+1
    by_cases hq : Atomic q
    · have co := future q hq (by omega)
      obtain ⟨u,v,e⟩ := bezout q M
      rw [show Nat.gcd q M=1 from co] at e
      simp only [Int.natCast_one] at e
      let y := x+(c q-x)*(v*M)
      refine ⟨M*q,Nat.mul_pos hM (by dsimp [q];omega),?_,y,?_⟩
      · intro p hp lt
        exact (future p hp (by omega)).mul_right (atomic_coprime hp (fun h => by
          have := Nat.le_of_dvd (by dsimp [q];omega : 0<q) h
          dsimp [q] at *;omega))
      · intro p hp le
        by_cases eq : p=q
        · subst p
          refine ⟨Nat.dvd_mul_left _ _, ⟨-(c q-x)*u,?_⟩⟩
          have ev : v*(M : Int) = 1-u*q := by omega
          dsimp [y];rw [ev];grind +ring
        · obtain ⟨d,h⟩ := res p hp (by dsimp [q] at eq;omega)
          obtain ⟨j,hj⟩ := d
          obtain ⟨k,hk⟩ := h
          refine ⟨⟨j*q,by rw [hj,Nat.mul_assoc]⟩, ⟨k+(c q-x)*v*j,?_⟩⟩
          dsimp [y];rw [hj,Int.natCast_mul];grind +ring
    · refine ⟨M,hM,fun p hp le => future p hp (by omega),x,?_⟩
      intro p hp le
      have e : p ≠ q := by intro e; exact hq (e ▸ hp)
      exact res p hp (by dsimp [q] at e; omega)

/-- Add a multiple of any positive modulus to reach any prescribed bound. -/
theorem shift_above (M : Nat) (hM : 0 < M) (x : Int) (N : Nat) :
    ∃ y : Nat, N ≤ y ∧ (M : Int) ∣ (y : Int)-x := by
  let K := x.natAbs+N
  let z := x+(K:Int)*M
  have hz : (N:Int) ≤ z := by
    have h := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ M by omega) (show 0 ≤ (K:Int) by omega)
    rw [Int.mul_one] at h
    have hx := Int.le_natAbs (a := -x)
    rw [Int.natAbs_neg] at hx
    dsimp [z,K] at *
    omega
  have hc := Int.toNat_of_nonneg (show 0 ≤ z by omega)
  refine ⟨z.toNat,by omega,⟨K,?_⟩⟩
  rw [hc]; dsimp [z]; grind +ring

/-- Simultaneously realize any prescribed residue at every prime up to B. -/
theorem crt_above (B : Nat) (c : Nat → Int) (N : Nat) :
    ∃ y : Nat, N ≤ y ∧ ∀ p, Atomic p → p ≤ B → (p : Int) ∣ (y : Int)-c p := by
  obtain ⟨M,hM,_,x,res⟩ := crt B c
  obtain ⟨y,hy,hyx⟩ := shift_above M hM x N
  refine ⟨y,hy,?_⟩
  intro p hp le
  obtain ⟨hm,hxc⟩ := res p hp le
  have h := Int.dvd_add (Int.dvd_trans (Int.ofNat_dvd.mpr hm) hyx) hxc
  rwa [show ((y:Int)-x)+(x-c p)=(y:Int)-c p by omega] at h

/-- Any common divisor of the two values divides the determinant. -/
theorem dvd_det {p a b s t r : Int} (ha : p ∣ a+r*s) (hb : p ∣ b+r*t) : p ∣ a*t-b*s := by
  have h := Int.dvd_sub (Int.dvd_mul_of_dvd_left (c := t) ha)
    (Int.dvd_mul_of_dvd_left (c := s) hb)
  rwa [show (a+r*s)*t-(b+r*t)*s=a*t-b*s by grind +ring] at h

private theorem unique_root {p : Nat} {a s : Int} {x y : Nat}
    (hp : Atomic p) (hs : ¬ (p : Int) ∣ s) (hx : x<p) (hy : y<p)
    (hx0 : (p : Int) ∣ a+(x:Int)*s) (hy0 : (p : Int) ∣ a+(y:Int)*s) : x = y := by
  have h := Int.dvd_sub hx0 hy0
  rw [show (a+(x:Int)*s)-(a+(y:Int)*s)=((x:Int)-y)*s by grind +ring] at h
  have co := atomic_coprime hp (x := s.natAbs) (fun hd => hs (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hd)))
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  have diff : (p : Int) ∣ (x:Int)-y :=
    Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (co.dvd_of_dvd_mul_right hh))
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd diff)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at eq
  omega

/-- Above the number of rows, a residue avoids all pairs provided that each
row whose determinant is divisible by p has a nonzero slope coordinate. -/
theorem local_avoid {k p : Nat} (A B S T : Fin k → Int) (hp : Atomic p) (hk : k<p)
    (hslope : ∀ i, (p : Int) ∣ A i*T i-B i*S i → ¬ ((p : Int) ∣ S i ∧ (p : Int) ∣ T i)) :
    ∃ r : Nat, r < p ∧ ∀ i, ¬ ((p : Int) ∣ A i+(r:Int)*S i ∧ (p : Int) ∣ B i+(r:Int)*T i) := by
  classical
  let bad (i : Fin k) (r : Nat) : Prop :=
    (p : Int) ∣ A i+(r:Int)*S i ∧ (p : Int) ∣ B i+(r:Int)*T i
  let pick (i : Fin k) : Nat := if h : ∃ r, r<p ∧ bad i r then h.choose else p
  have unique (i : Fin k) (r : Nat) (hr : r<p) (h : bad i r) : pick i = r := by
    have ex : ∃ y, y<p ∧ bad i y := ⟨r,hr,h⟩
    simp only [pick, dif_pos ex]
    obtain ⟨hy,ha,hb⟩ := ex.choose_spec
    have nh := hslope i (dvd_det h.1 h.2)
    by_cases sh : (p : Int) ∣ S i
    · exact unique_root hp (fun z => nh ⟨sh,z⟩) hy hr hb h.2
    · exact unique_root hp sh hy hr ha h.1
  apply Classical.byContradiction
  intro hn
  have sub : List.range p ⊆ List.ofFn pick := by
    intro r hmem
    have hr := List.mem_range.mp hmem
    have hh : ∃ i, bad i r := Classical.byContradiction (fun no =>
      hn ⟨r,hr,fun i z => no ⟨i,z⟩⟩)
    obtain ⟨i,hi⟩ := hh
    exact List.mem_ofFn.mpr ⟨i,unique i r hr hi⟩
  have bound := List.nodup_range.length_le_of_subset sub
  simp only [List.length_range,List.length_ofFn] at bound
  omega

private theorem le_sum {x : Nat} (xs : List Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.sum_cons]
    rcases hx with rfl| h
    · omega
    · have := ih h; omega

/-- Arbitrarily large natural parameters make every affine pair coprime. -/
theorem arbitrarily_large {k cutoff : Nat} (hcut : k ≤ cutoff) (A B S T : Fin k → Int)
    (hne : ∀ i, A i*T i-B i*S i ≠ 0)
    (small : ∀ p, Atomic p → p ≤ cutoff → ∃ r : Int, ∀ i,
      ¬ ((p : Int) ∣ A i+r*S i ∧ (p : Int) ∣ B i+r*T i))
    (large : ∀ p, Atomic p → cutoff < p → ∀ i, (p : Int) ∣ A i*T i-B i*S i →
      ¬ ((p : Int) ∣ S i ∧ (p : Int) ∣ T i))
    (N : Nat) : ∃ r : Nat, N ≤ r ∧ ∀ i,
      Int.gcd (A i+(r:Int)*S i) (B i+(r:Int)*T i) = 1 := by
  classical
  let ds := List.ofFn (fun i => (A i*T i-B i*S i).natAbs)
  have good (p : Nat) (hp : Atomic p) : ∃ c : Int, ∀ i,
      ¬ ((p : Int) ∣ A i+c*S i ∧ (p : Int) ∣ B i+c*T i) := by
    by_cases h : p ≤ cutoff
    · exact small p hp h
    · obtain ⟨r,_,hr⟩ := local_avoid A B S T hp (by omega) (large p hp (by omega))
      exact ⟨r,hr⟩
  let c (p : Nat) : Int := if h : Atomic p then (good p h).choose else 0
  obtain ⟨r,hr,res⟩ := crt_above ds.sum c N
  refine ⟨r,hr,?_⟩
  intro i
  let y := (r : Int)
  let a := A i+y*S i
  let b := B i+y*T i
  change a.gcd b = 1
  have nonzero : a.gcd b ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp h
    have hz := dvd_det (p := (0:Int)) (ha ▸ Int.dvd_refl (0:Int) : (0:Int) ∣ a)
      (hb ▸ Int.dvd_refl (0:Int) : (0:Int) ∣ b)
    simp only [Int.zero_dvd] at hz
    exact hne i hz
  apply Classical.byContradiction
  intro h
  obtain ⟨p,hp,hpd⟩ := atomic_factor (a.gcd b) (by omega)
  have pa := Int.dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left a b)
  have pb := Int.dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right a b)
  have pd := dvd_det pa pb
  have ple : p ≤ ds.sum := Nat.le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr (hne i))
    (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr pd))) (le_sum ds (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have modif : (p : Int) ∣ y-c p := res p hp ple
  have preserve (a s : Int) (h : (p : Int) ∣ a+y*s) : (p : Int) ∣ a+c p*s := by
    have new := Int.dvd_sub h (Int.dvd_mul_of_dvd_left (c := s) modif)
    rwa [show a+y*s-(y-c p)*s=a+c p*s by grind +ring] at new
  have impossible : ¬ ((p : Int) ∣ A i+c p*S i ∧ (p : Int) ∣ B i+c p*T i) := by
    simpa only [c,dif_pos hp] using (good p hp).choose_spec i
  exact impossible ⟨preserve _ _ pa,preserve _ _ pb⟩

end OMA.CoprimeLines

namespace OMA.CoprimeLines

private theorem mem_le_sum (n : Nat) (xs : List Nat) (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl|hh
    · omega
    · have := ih hh; omega

private def bound {k : Nat} (f : Fin k → Int) := (List.ofFn (fun i => (f i).natAbs)).sum+1

private theorem lt_bound {k : Nat} (f : Fin k → Int) (i : Fin k) : (f i).natAbs < bound f := by
  have h := mem_le_sum (f i).natAbs (List.ofFn (fun j => (f j).natAbs)) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  dsimp [bound];omega

private theorem affine_nonzero {a c : Int} {x : Nat} (ha : a ≠ 0) (hx : c.natAbs < x) :
    a*(x:Int)+c ≠ 0 := by
  intro h
  have eq : a*(x:Int) = -c := by omega
  have h' := congrArg Int.natAbs eq
  simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at h'
  have hle := Nat.le_mul_of_pos_right x (Int.natAbs_pos.mpr ha)
  rw [Nat.mul_comm] at hle
  omega

/-- Choose two anchors independently modulo each small prime and avoid finitely
many proper affine lines. First avoid the vertical lines, then choose the second
coordinate sufficiently large for every remaining line. -/
theorem anchors {k : Nat} (cutoff N : Nat) (cx cy : Nat → Int) (a b c : Fin k → Int)
    (hne : ∀ i, a i ≠ 0 ∨ b i ≠ 0 ∨ c i ≠ 0) :
    ∃ x y : Nat, N ≤ x ∧ N ≤ y ∧
      (∀ p, Atomic p → p ≤ cutoff → (p:Int) ∣ (x:Int)-cx p ∧ (p:Int) ∣ (y:Int)-cy p) ∧
      ∀ i, a i*(x:Int)+b i*(y:Int)+c i ≠ 0 := by
  obtain ⟨x,hx,hxc⟩ := crt_above cutoff cx (max N (bound c))
  let f (i : Fin k) := a i*(x:Int)+c i
  obtain ⟨y,hy,hyc⟩ := crt_above cutoff cy (max N (bound f))
  refine ⟨x,y,by omega,by omega,fun p hp le => ⟨hxc p hp le,hyc p hp le⟩,?_⟩
  intro i
  by_cases hb : b i = 0
  · simp only [hb,Int.zero_mul,Int.add_zero]
    by_cases ha : a i = 0
    · have hn := hne i
      simpa [ha,hb] using hn
    · have hc := lt_bound c i
      exact affine_nonzero ha (by omega)
  · have hc := lt_bound f i
    have hn := affine_nonzero hb (x := y) (c := f i) (by omega)
    intro he
    apply hn
    dsimp [f];omega

end OMA.CoprimeLines

namespace OMA.GcdBlocks

/-- Reverse normalized motion on a stretch with prescribed gcd d. -/
def reverseValue (d a b : Int) : Nat → Int
  | 0 => a
  | 1 => b
  | j+2 => d*reverseValue d a b j - reverseValue d a b (j+1) - d

theorem reverse_congr (p d a b c e : Int) (ha : p ∣ a-c) (hb : p ∣ b-e) (j : Nat) :
    p ∣ reverseValue d a b j - reverseValue d c e j := by
  suffices both : ∀ i, (p ∣ reverseValue d a b i - reverseValue d c e i) ∧
      p ∣ reverseValue d a b (i+1) - reverseValue d c e (i+1) from (both j).1
  intro i
  induction i with
  | zero => exact ⟨ha,hb⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨l,hl⟩ := ih.2
    refine ⟨ih.2, d*k-l,?_⟩
    simp only [reverseValue]
    grind +ring

private theorem track (p d : Int) (w : Nat → Int)
    (law : ∀ j, p ∣ d*w j - w (j+1) - d - w (j+2)) (j : Nat) :
    p ∣ reverseValue d (w 0) (w 1) j - w j := by
  suffices pair : ∀ i, (p ∣ reverseValue d (w 0) (w 1) i - w i) ∧
      p ∣ reverseValue d (w 0) (w 1) (i+1) - w (i+1) from (pair j).1
  intro i
  induction i with
  | zero => simp [reverseValue]
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨l,hl⟩ := ih.2
    obtain ⟨m,hm⟩ := law i
    refine ⟨ih.2,d*k-l+m,?_⟩
    simp only [reverseValue]
    grind +ring

private theorem transfer {p v w : Int} (eqn : p ∣ v-w) (bad : p ∣ v) : p ∣ w := by
  obtain ⟨a,ha⟩ := eqn
  obtain ⟨b,hb⟩ := bad
  exact ⟨b-a,by grind +ring⟩

private theorem atomBez {p m : Nat} (hp : OMA.CoprimeLines.Atomic p) (hm : ¬p∣m) :
    ∃ u v : Int, 1 = u*p + v*m := by
  have co : p.gcd m=1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p m) with h|h
    · exact h
    · exact False.elim (hm (h ▸ Nat.gcd_dvd_right p m))
  obtain ⟨u,v,h⟩ := OMA.CoprimeLines.bezout p m
  exact ⟨u,v,by simpa only [co,Int.natCast_one] using h⟩

/-- For every prime, choose a terminal pair whose reverse orbit has no pair of
simultaneous zeros. The last coordinate needed to prepend a coprime step
is nonzero unless the prime divides d. -/
theorem local_seeds (d L p : Nat) (hp : OMA.CoprimeLines.Atomic p) :
    ∃ a b : Int, (∀ j, ¬((p:Int) ∣ reverseValue d a b j ∧
      (p:Int) ∣ reverseValue d a b (j+1))) ∧
      ((p:Int) ∣ (d:Int) ∨ ¬(p:Int) ∣ reverseValue d a b (L+1)) := by
  have pn := hp.1
  have notOne : ¬(p:Int) ∣ 1 := by
    intro e
    have t := Int.le_of_dvd (by decide : (0:Int)<1) e
    omega
  suffices build : ∃ w : Nat → Int,
      (∀ j, (p:Int) ∣ (d:Int)*w j-w (j+1)-d-w (j+2)) ∧
      (∀ j, ¬((p:Int) ∣ w j ∧ (p:Int) ∣ w (j+1))) ∧
      ((p:Int) ∣ (d:Int) ∨ ¬(p:Int) ∣ w (L+1)) by
    obtain ⟨w,law,avoid,last⟩ := build
    have move := track (p:Int) (d:Int) w law
    refine ⟨w 0,w 1,fun j h => avoid j ⟨transfer (move j) h.1, transfer (move (j+1)) h.2⟩,?_⟩
    exact last.imp_right fun h bad => h (transfer (move (L+1)) bad)
  by_cases hd : p ∣ d
  · obtain ⟨s,hs⟩ := hd
    let w (j : Nat) : Int := if j%2=0 then 1 else -1
    refine ⟨w,?_,?_,Or.inl (Int.natCast_dvd_natCast.mpr ⟨s,hs⟩)⟩
    · intro j
      refine ⟨s*(w j-1),?_⟩
      have opp : w (j+1)+w (j+2)=0 := by
        dsimp [w]; split <;> split <;> omega
      rw [hs,Int.natCast_mul]
      grind +ring
    · intro j h
      rcases h with ⟨bad,_⟩
      dsimp [w] at bad
      split at bad
      · exact notOne bad
      · exact notOne (by simpa using Int.dvd_neg.mpr bad)
  let m := d+2*p-2
  have mcast : (m:Int)=(d:Int)+2*p-2 := by dsimp [m];omega
  by_cases exceptional : p ∣ m
  · obtain ⟨s,hs⟩ := exceptional
    have diff : (d:Int)-2 = (p:Int)*((s:Int)-2) := by
      have t := congrArg (fun j : Nat => (j : Int)) hs
      simp only [Int.natCast_mul] at t
      grind +ring
    by_cases three : p=3
    · subst p
      let w (j : Nat) : Int := if j%3=2 then 2 else 1
      have nz (j : Nat) : ¬(3:Int) ∣ w j := by
        dsimp [w]; split <;> decide
      refine ⟨w,?_,fun j h => nz j h.1, Or.inr (nz _)⟩
      intro j
      have h0 : (3:Int) ∣ 2*w j-w (j+1)-2-w (j+2) := by
        dsimp [w]; split <;> split <;> split <;> omega
      obtain ⟨k,hk⟩ := h0
      exact ⟨((s:Int)-2)*(w j-1)+k,by grind +ring⟩
    have no3 : ¬p ∣ 3 := by
      intro h
      have bound := Nat.le_of_dvd (by decide : 0<3) h
      have eq : p=2 := by omega
      subst p
      exact (by decide : ¬2∣3) h
    have no2 : ¬(p:Int)∣2 := by
      intro h
      obtain ⟨k,hk⟩ := h
      apply hd
      apply Int.natCast_dvd_natCast.mp
      exact ⟨(s:Int)-2+k,by grind +ring⟩
    obtain ⟨u,v,bez⟩ := atomBez hp no3
    let z : Int := -2*v
    have ez : 3*z+2=p*(2*u) := by dsimp [z];grind +ring
    have zs : ¬(p:Int)∣z := by
      intro h
      obtain ⟨k,hk⟩ := h
      exact no2 ⟨2*u-3*k,by grind +ring⟩
    let w (j : Nat) : Int := 1+((j:Int)-((L:Int)+1))*z
    refine ⟨w,?_,?_,Or.inr (by simpa [w] using notOne)⟩
    · intro j
      refine ⟨((s:Int)-2)*(w j-1)-2*u,?_⟩
      dsimp only [w]
      simp only [Int.natCast_add,Int.natCast_one]
      grind +ring
    · intro j h
      obtain ⟨a,ha⟩ := h.1
      obtain ⟨b,hb⟩ := h.2
      refine zs ⟨b-a,?_⟩
      dsimp only [w] at ha hb
      simp only [Int.natCast_add,Int.natCast_one] at hb
      grind +ring
  · obtain ⟨u,v,e⟩ := atomBez hp exceptional
    let c : Int := v*d
    have law : (p:Int) ∣ (d:Int)*c-c-d-c := by
      refine ⟨-(d:Int)*(u+2*v),?_⟩
      dsimp [c]
      grind +ring
    have nz : ¬(p:Int)∣c := by
      intro h
      obtain ⟨k,hk⟩ := h
      obtain ⟨t,ht⟩ := law
      apply hd
      apply Int.natCast_dvd_natCast.mp
      exact ⟨((d:Int)-2)*k-t,by grind +ring⟩
    exact ⟨fun _=>c,fun _=>law,fun _ h=>nz h.1,Or.inr nz⟩

end OMA.GcdBlocks

namespace OMA.GcdBlocks

open OMA.CoprimeLines

/-- A terminal pair in the prescribed residue classes has no simultaneous
zeros in the normalized rows or in the coprime row prepended to the block. -/
theorem small_reverse_rows (d L p : Nat) (hp : Atomic p) (A B a b : Int)
    (hmA : (p:Int) ∣ A-a) (hmB : (p:Int) ∣ B-b)
    (hpair : ∀ j, ¬ ((p:Int) ∣ reverseValue d a b j ∧
      (p:Int) ∣ reverseValue d a b (j+1)))
    (hfirst : (p:Int) ∣ (d:Int) ∨ ¬ (p:Int) ∣ reverseValue d a b (L+1)) :
    ∀ i, i≤L → let v := fun j : Nat => reverseValue d A B (L+1-j)
      let z : Int × Int := if i=0 then ((d:Int)*(v 1-v 0)-1,(d:Int)*v 0) else (v (i-1),v i)
      ¬ ((p:Int) ∣ z.1 ∧ (p:Int) ∣ z.2) := by
  have move (j : Nat) (h : (p:Int) ∣ reverseValue d A B j) : (p:Int) ∣ reverseValue d a b j := by
    have hm := reverse_congr p d A B a b hmA hmB j
    have hs := Int.dvd_sub h hm
    rwa [show reverseValue d A B j - (reverseValue d A B j - reverseValue d a b j) =
      reverseValue d a b j by omega] at hs
  intro i hi
  cases i with
  | zero =>
    dsimp only
    simp only [if_true,Nat.sub_zero]
    rintro ⟨first,second⟩
    by_cases hpd : (p:Int) ∣ (d:Int)
    · have mul := Int.dvd_mul_of_dvd_left (c := reverseValue d A B (L+1-1)-reverseValue d A B (L+1)) hpd
      have diff := Int.dvd_sub mul first
      have unity : (p:Int) ∣ 1 := by
        have cancel (z : Int) : z-(z-1)=1 := by omega
        rwa [cancel] at diff
      have hle := Int.le_of_dvd (by decide : (0:Int)<1) unity
      have := hp.1
      omega
    · have nd : ¬p∣d := fun h => hpd (Int.ofNat_dvd.mpr h)
      have co := atomic_coprime hp nd
      have hs := Int.natAbs_dvd_natAbs.mpr second
      rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hs
      have hz := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (co.dvd_of_dvd_mul_left hs))
      exact (hfirst.resolve_left hpd) (move (L+1) hz)
  | succ t =>
    dsimp only
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    rintro ⟨first,second⟩
    let j := L+1-(t+1)
    have idx : L+1-t=j+1 := by dsimp [j];omega
    exact hpair j ⟨move j second,move (j+1) (idx ▸ first)⟩

end OMA.GcdBlocks

namespace OMA.GcdBlocks

open OMA.S_oeis_a351871

/-- Scaling by d^L provides L integral forward steps of the homogeneous
recurrence. Any common divisor of an adjacent pair survives backwards as
a divisor of d^L. -/
theorem homogeneous_slopes (d L : Nat) (hd : 0 < d) :
    ∃ s : Nat → Nat, s 0 = d^L ∧ s 1 = 2*d^L ∧
      (∀ i, i ≤ L → 0 < s i ∧ 0 < s (i+1)) ∧
      (∀ i, i < L → d*s (i+2) = s i + s (i+1)) ∧
      (∀ i, i ≤ L → ∀ g, g ∣ s i → g ∣ s (i+1) → g ∣ d^L) := by
  let row (n : Nat) := Nat.rec (motive := fun _ => Nat × Nat) (d^L,2*d^L)
    (fun _ v => (v.2,(v.1+v.2)/d)) n
  let s (i : Nat) := (row i).1
  have scaled (i : Nat) (hi : i ≤ L) :
      ∃ a b : Nat, 0<a ∧ 0<b ∧ row i = (d^(L-i)*a,d^(L-i)*b) := by
    induction i with
    | zero =>
      exact ⟨1,2,by decide,by decide,by change (d^L,2*d^L) = (d^L*1,d^L*2); simp [Nat.mul_comm]⟩
    | succ i ih =>
      obtain ⟨a,b,ha,hb,eqn⟩ := ih (by omega)
      let D := d^(L-(i+1))
      have ex : d^(L-i) = d*D := by
        rw [show L-i=L-(i+1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
      refine ⟨d*b,a+b,Nat.mul_pos hd hb,Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _),?_⟩
      change ((row i).2,((row i).1+(row i).2)/d) = (D*(d*b),D*(a+b))
      rw [eqn,ex]
      change (d*D*b,(d*D*a+d*D*b)/d) = _
      have sum : d*D*a+d*D*b = d*(D*(a+b)) := by grind
      rw [sum,Nat.mul_div_cancel_left _ hd]
      apply Prod.ext
      · grind
      · rfl
  have integral (i : Nat) (hi : i < L) : d*s (i+2) = s i+s (i+1) := by
    obtain ⟨a,b,_,_,eqn⟩ := scaled i (by omega)
    change d*(((row i).1+(row i).2)/d) = (row i).1+(row i).2
    rw [eqn]
    change d*((d^(L-i)*a+d^(L-i)*b)/d) = d^(L-i)*a+d^(L-i)*b
    have expn : L-i = L-(i+1)+1 := by omega
    rw [expn,Nat.pow_succ]
    have comm : d^(L-(i+1))*d*a+d^(L-(i+1))*d*b = d*(d^(L-(i+1))*(a+b)) := by grind
    rw [comm,Nat.mul_div_cancel_left _ hd]
  refine ⟨s,rfl,rfl,?_,integral,?_⟩
  · intro i hi
    obtain ⟨a,b,ha,hb,eqn⟩ := scaled i hi
    change 0 < (row i).1 ∧ 0 < (row i).2
    rw [eqn]
    exact ⟨Nat.mul_pos (Nat.pow_pos hd) ha,Nat.mul_pos (Nat.pow_pos hd) hb⟩
  · intro i hi
    induction i with
    | zero => exact fun _ hx _ => hx
    | succ i ih =>
      intro g hx hy
      have dsum : g ∣ s i + s (i+1) :=
        (integral i (by omega)) ▸ Nat.dvd_mul_left_of_dvd hy d
      exact ih (by omega) g ((Nat.dvd_add_iff_left hx).mpr dsum) hx

/-- An affine recurrence on coprime normalized pairs realizes a genuine
block of the original recurrence, whose adjacent gcd is d on that block. -/
theorem realizes_normalized_block (d L : Nat) (hd : 0 < d) (u : Nat → Nat)
    (cop : ∀ i, i < L → (u i).Coprime (u (i+1)))
    (affine : ∀ i, i < L → d * u (i+2) = u i + u (i+1) + d) :
    (∀ i, i ≤ L → st (d*u 0) (d*u 1) i = (d*u i,d*u (i+1))) ∧
    (∀ i, i < L → (st (d*u 0) (d*u 1) i).1.gcd (st (d*u 0) (d*u 1) i).2 = d) := by
  have gcd_at (i : Nat) (hi : i<L) : (d*u i).gcd (d*u (i+1)) = d := by
    rw [Nat.gcd_mul_left,(cop i hi).gcd_eq_one,Nat.mul_one]
  have state_at (i : Nat) (hi : i ≤ L) : st (d*u 0) (d*u 1) i = (d*u i,d*u (i+1)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change ((st (d*u 0) (d*u 1) i).2,_) = _
      obtain eqn := ih (by omega)
      simp only [eqn,gcd_at i (by omega),← Nat.mul_add,Nat.mul_div_cancel_left _ hd]
      rw [affine i (by omega)]
      grind
  exact ⟨state_at,fun i hi => by rw [state_at i (by omega)]; exact gcd_at i hi⟩

end OMA.GcdBlocks

namespace OMA.GcdBlocks

/-- The linear part of one backwards step (x,y) ↦ (d*y-x-d,x)
multiplies every 2-by-2 determinant by -d. -/
theorem reverse_det_step (d a b c e : Int) :
    (d*c-a)*b - (d*e-b)*a = (-d)*(a*e-b*c) := by grind +ring

/-- A pair of affine coefficient rows evolved backwards from the identity
retains full rank at every step. The additive offset has no effect. -/
theorem reverse_det (d : Int) (a b c e : Nat → Int)
    (init : a 0=1 ∧ b 0=0 ∧ c 0=0 ∧ e 0=1)
    (step : ∀ i, a (i+1)=d*c i-a i ∧ b (i+1)=d*e i-b i ∧
      c (i+1)=a i ∧ e (i+1)=b i) (n : Nat) :
    a n*e n-b n*c n = (-d)^n := by
  induction n with
  | zero => simp [init.1,init.2.1,init.2.2.1,init.2.2.2]
  | succ n ih =>
    obtain ⟨ha,hb,hc,he⟩ := step n
    rw [ha,hb,hc,he,reverse_det_step,ih,Int.pow_succ,Int.mul_comm]

/-- A nonzero direction (r,t) gives a proper determinant line when an
adjacent pair depends on (A,B) by a full-rank affine map. -/
theorem determinant_line_proper (a b c e r t : Int)
    (rank : a*e-b*c ≠ 0) (direction : r ≠ 0 ∨ t ≠ 0) :
    a*t-c*r ≠ 0 ∨ b*t-e*r ≠ 0 := by
  by_cases x : a*t-c*r=0
  · right; intro y
    have rt : (a*e-b*c)*r = 0 := by grind +ring
    have tt : (a*e-b*c)*t = 0 := by grind +ring
    have r0 := (Int.mul_eq_zero.mp rt).resolve_left rank
    have t0 := (Int.mul_eq_zero.mp tt).resolve_left rank
    exact direction.elim (fun h => h r0) (fun h => h t0)
  · exact Or.inl x

/-- The prepended pair has linear part (d*(y-x),d*x), and hence also
has full rank whenever the original adjacent pair does. -/
theorem prepend_det (d a b c e : Int) :
    (d*(c-a))*(d*b) - (d*(e-b))*(d*a) = -(d*d)*(a*e-b*c) := by
  grind +ring

/-- Coefficients for all affine reverse iterates at once. An arbitrary
terminal pair (A,B) yields reverse states
(a_n A + b_n B + u_n, c_n A + e_n B + v_n), with determinant (-d)^n. -/
theorem reverse_affine_rows (d : Int) :
    ∃ a b u c e v : Nat → Int,
      (a 0=1 ∧ b 0=0 ∧ u 0=0 ∧ c 0=0 ∧ e 0=1 ∧ v 0=0) ∧
      (∀ n, a n*e n-b n*c n = (-d)^n) ∧
      ∀ n A B,
        (a (n+1)*A+b (n+1)*B+u (n+1), c (n+1)*A+e (n+1)*B+v (n+1)) =
          (d*(c n*A+e n*B+v n)-(a n*A+b n*B+u n)-d, a n*A+b n*B+u n) := by
  let row (n : Nat) := Nat.rec (motive := fun _ => (Int × Int × Int) × (Int × Int × Int))
    ((1,0,0),(0,1,0))
    (fun _ z =>
      ((d*z.2.1-z.1.1,d*z.2.2.1-z.1.2.1,d*z.2.2.2-z.1.2.2-d),z.1)) n
  let a (n : Nat) := (row n).1.1
  let b (n : Nat) := (row n).1.2.1
  let u (n : Nat) := (row n).1.2.2
  let c (n : Nat) := (row n).2.1
  let e (n : Nat) := (row n).2.2.1
  let v (n : Nat) := (row n).2.2.2
  refine ⟨a,b,u,c,e,v,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · exact reverse_det d a b c e ⟨rfl,rfl,rfl,rfl⟩ (fun _ => ⟨rfl,rfl,rfl,rfl⟩)
  · intro n A B
    change ((d*c n-a n)*A+(d*e n-b n)*B+(d*v n-u n-d),a n*A+b n*B+u n) = _
    apply Prod.ext
    · grind +ring
    · rfl

end OMA.GcdBlocks

namespace OMA.GcdBlocks

open OMA.S_oeis_a351871
open OMA.CoprimeLines

/-- The extra pair at index zero generates the first point of an affine
block by a gcd-one step. The remaining pairs test the normalized block. -/
def blockPair (d : Int) (v : Nat → Int) (offset : Int) (i : Nat) : Int × Int :=
  if i=0 then (d*(v 1-v 0)+offset,d*v 0) else (v (i-1),v i)

private theorem lower_all (N : Nat) (f : Nat → Nat) : ∃ B, ∀ i≤N, f i ≤ B := by
  induction N with
  | zero => exact ⟨f 0,fun i hi => (show i=0 by omega) ▸ Nat.le_refl _⟩
  | succ N ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max B (f (N+1)),fun i hi => ?_⟩
    by_cases h : i=N+1
    · subst i; exact Nat.le_max_right _ _
    · exact Nat.le_trans (hB i (by omega)) (Nat.le_max_left _ _)

/-- Realize a run as soon as its finitely many primitive affine lines meet
the small-prime tests. The bound on the cutoff includes all prime factors
of the possible common divisors of adjacent slopes. -/
theorem realize_chosen_lines (d L bound : Nat) (hd : 0<d) (hL : 0<L)
    (s : Nat → Nat) (h0 : s 0=d^L) (h1 : s 1=2*d^L)
    (sp : ∀ i, i≤L → 0<s i ∧ 0<s (i+1))
    (sr : ∀ i, i<L → d*s (i+2)=s i+s (i+1))
    (sdiv : ∀ i, i≤L → ∀ g, g∣s i → g∣s (i+1) → g∣d^L)
    (v : Nat → Int) (vr : ∀ i, i<L → (d:Int)*v (i+2)=v i+v (i+1)+d)
    (hne : ∀ i≤L, let a := blockPair d v (-1) i; let b := blockPair d (fun j => (s j:Int)) 0 i
      a.1*b.2-a.2*b.1 ≠ 0)
    (small : ∀ p, Atomic p → p ≤ max (L+1) d → ∀ i≤L,
      let a := blockPair d v (-1) i
      ¬ ((p:Int) ∣ a.1 ∧ (p:Int) ∣ a.2)) :
    ∃ x y : Nat, bound ≤ x ∧ bound ≤ y ∧ 0<x ∧ 0<y ∧ x.Coprime y ∧
      ∀ i, i<L → (st x y (i+1)).1.gcd (st x y (i+1)).2 = d := by
  let I (i : Fin (L+1)) := blockPair d v (-1) i.val
  let S (i : Fin (L+1)) := blockPair d (fun j => (s j:Int)) 0 i.val
  have big (p : Nat) (hp : Atomic p) (large : max (L+1) d < p) (i : Fin (L+1)) :
      ¬ ((p:Int) ∣ (S i).1 ∧ (p:Int) ∣ (S i).2) := by
    have pd : ¬ p∣d := by
      intro bad
      have hd' := Nat.le_of_dvd hd bad
      have := Nat.le_max_right (L+1) d
      omega
    have cop := atomic_coprime hp pd
    have npow : ¬p∣d^L := fun h => pd (hp.dvd_of_dvd_pow h)
    intro ⟨aa,bb⟩
    by_cases zero : i.val=0
    · have bz : (p:Int) ∣ (d:Int)*(s 0:Int) := by
        change (p:Int) ∣ (blockPair d (fun j => (s j:Int)) 0 i.val).2 at bb
        rw [zero] at bb
        exact bb
      have product := Int.ofNat_dvd.mp (show (p:Int) ∣ ((d*s 0:Nat):Int) from bz)
      exact npow (h0 ▸ cop.dvd_of_dvd_mul_left product)
    · change (p:Int) ∣ (blockPair d (fun j => (s j:Int)) 0 i.val).1 at aa
      change (p:Int) ∣ (blockPair d (fun j => (s j:Int)) 0 i.val).2 at bb
      simp only [blockPair,if_neg zero] at aa bb
      have ai := Int.ofNat_dvd.mp aa
      have bi := Int.ofNat_dvd.mp bb
      apply npow
      exact sdiv (i.val-1) (by omega) p ai (by rwa [show i.val-1+1=i.val by omega])
  let cost (i : Nat) := (v i).natAbs
  obtain ⟨B,hB⟩ := lower_all (L+1) cost
  let a := (d:Int)*(v 1-v 0)-1
  let M := bound+B+a.natAbs+2
  have small' (p : Nat) (hp : Atomic p) (h : p≤max (L+1) d) :
      ∃ r : Int, ∀ i : Fin (L+1), ¬ ((p:Int) ∣ (I i).1+r*(S i).1 ∧ (p:Int) ∣ (I i).2+r*(S i).2) := by
    refine ⟨0,fun i => ?_⟩
    simpa only [Int.zero_mul,Int.add_zero,I] using small p hp h i.val (by omega)
  obtain ⟨r,hr,hcop⟩ := arbitrarily_large (Nat.le_max_left (L+1) d)
    (fun i => (I i).1) (fun i => (I i).2) (fun i => (S i).1) (fun i => (S i).2)
    (fun i => hne i.val (by omega)) small' (fun p hp h i _ => big p hp h i) M
  let z (i : Nat) := v i+(r:Int)*s i
  have boundz (i : Nat) (hi : i≤L+1) : (bound:Int) < z i := by
    have spos : 0<s i := by
      by_cases hh : i≤L
      · exact (sp i hh).1
      · have hh' : i=L+1 := by omega
        exact hh' ▸ (sp L (Nat.le_refl _)).2
    have grew := Nat.le_mul_of_pos_right r spos
    have intgrew : (r:Int) ≤ (r:Int)*(s i:Int) := Int.ofNat_le.mpr grew
    have hh := hB i hi
    change (v i).natAbs ≤ B at hh
    dsimp only [z]
    dsimp only [M] at hr
    omega
  let u (i : Nat) := (z i).toNat
  have castu (i : Nat) (hi : i≤L+1) : (u i:Int)=z i := Int.toNat_of_nonneg (by have := boundz i hi; omega)
  have uc (i : Nat) (hi : i<L) : (u i).Coprime (u (i+1)) := by
    have hh := hcop ⟨i+1,by omega⟩
    change Int.gcd (v i+(r:Int)*s i) (v (i+1)+(r:Int)*s (i+1)) = 1 at hh
    change Nat.gcd (u i) (u (i+1)) = 1
    have hcast : Int.gcd (u i:Int) (u (i+1):Int) = 1 := by
      rw [castu i (by omega),castu (i+1) (by omega)]
      exact hh
    exact hcast
  have ua (i : Nat) (hi : i<L) : d*u (i+2)=u i+u (i+1)+d := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul,Int.natCast_add,castu (i+2) (by omega),castu (i+1) (by omega),castu i (by omega)]
    have slopes := congrArg (fun j : Nat => (j:Int)) (sr i hi)
    simp only [Int.natCast_mul,Int.natCast_add] at slopes
    have aff := vr i hi
    dsimp only [z]
    grind +ring
  let Y := d*u 0
  let X := (d:Int)*(z 1-z 0)-1
  have prefixslope : 0 < d*(s 1-s 0) := by rw [h1,h0]; have := Nat.pow_pos hd (n := L); exact Nat.mul_pos hd (by omega)
  have xs : X = a+(r:Int)*(d:Int)*((s 1:Int)-(s 0:Int)) := by dsimp [X,a,z]; grind +ring
  have sy : (s 0) ≤ s 1 := by rw [h0,h1]; omega
  have ups := Nat.le_mul_of_pos_right r prefixslope
  have rangeX : (bound:Int)<X := by
    have jj : (r:Int) ≤ (r:Int)*(d:Int)*((s 1:Int)-(s 0:Int)) := by
      have := Int.ofNat_le.mpr ups
      rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub sy,← Int.mul_assoc] at this
      exact this
    rw [xs]; dsimp only [M] at hr; omega
  have hyu := boundz 0 (by omega)
  have ylarge : bound < Y := by
    have hu : bound < u 0 := by have := castu 0 (by omega); omega
    have yup := Nat.le_mul_of_pos_left (u 0) hd
    omega
  let x := X.toNat
  have castx : (x:Int)=X := Int.toNat_of_nonneg (by omega)
  have casty : (Y:Int)=(d:Int)*z 0 := by change (d:Int)*(u 0:Int)=_; rw [castu 0 (by omega)]
  have pre : x.Coprime Y := by
    have eqn := hcop ⟨0,by omega⟩
    change Int.gcd (((d:Int)*(v 1-v 0)+(-1))+(r:Int)*((d:Int)*((s 1:Int)-(s 0:Int))+0))
      (((d:Int)*v 0)+(r:Int)*((d:Int)*(s 0:Int))) = 1 at eqn
    have eqX : (x:Int) = ((d:Int)*(v 1-v 0)+(-1))+(r:Int)*((d:Int)*((s 1:Int)-(s 0:Int))+0) := by
      rw [castx,xs]; dsimp [a]; grind +ring
    have eqY : (Y:Int) = ((d:Int)*v 0)+(r:Int)*((d:Int)*(s 0:Int)) := by
      rw [casty]; dsimp [z]; grind +ring
    rw [← eqX,← eqY] at eqn
    exact eqn
  have move : x+Y+1=d*u 1 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,castx,casty,castu 1 (by omega)]
    dsimp [X]; grind +ring
  have entry : st x Y 1 = (d*u 0,d*u 1) := by
    change (Y,x.gcd Y+(x+Y)/(x.gcd Y)) = _
    rw [pre.gcd_eq_one,Nat.div_one]
    apply Prod.ext
    · rfl
    · omega
  have after (i : Nat) : st x Y (i+1)=st (d*u 0) (d*u 1) i := by
    induction i with
    | zero => exact entry
    | succ i ih =>
      change ((st x Y (i+1)).2,_) = ((st (d*u 0) (d*u 1) i).2,_)
      rw [ih]
  refine ⟨x,Y,by omega,by omega,by omega,by omega,pre,fun i hi => ?_⟩
  rw [after]
  exact (realizes_normalized_block d L hd u uc ua).2 i hi

end OMA.GcdBlocks

namespace OMA.GcdBlocks

open OMA.CoprimeLines
open OMA.S_oeis_a351871

private def revAt (d : Int) (L : Nat) (A B : Int) (i : Nat) :=
  reverseValue d B A (L+1-i)

private theorem revAt_eq (d : Int) (L : Nat) (A B : Int) (i : Nat) (hi : i<L) :
    d*revAt d L A B (i+2)=revAt d L A B i + revAt d L A B (i+1)+d := by
  let j := L-1-i
  have h₀ : L+1-i=j+2 := by dsimp [j]; omega
  have h₁ : L+1-(i+1)=j+1 := by dsimp [j]; omega
  have h₂ : L+1-(i+2)=j := by dsimp [j]; omega
  simp only [revAt,h₀,h₁,h₂,reverseValue]; omega

private theorem determinant_linear (a b u c e v S T : Int) (rank : a*e-b*c≠0)
    (dir : S≠0 ∨ T≠0) :
    ∃ C : Int×Int×Int, (C.1≠0 ∨ C.2.1≠0) ∧ ∀ x y : Int,
      (a*x+b*y+u)*T-(c*x+e*y+v)*S=C.1*x+C.2.1*y+C.2.2 := by
  refine ⟨(a*T-c*S,b*T-e*S,u*T-v*S),determinant_line_proper _ _ _ _ _ _ rank dir,?_⟩
  intro x y
  dsimp; grind +ring

private theorem reverse_lines (d L : Nat) (hd : 0<d)
    (s : Nat → Nat) (sp : ∀ i, i≤L → 0<s i ∧ 0<s (i+1)) :
    ∀ i≤L, ∃ C : Int×Int×Int, (C.1≠0 ∨ C.2.1≠0) ∧ ∀ A B : Int,
      let Z := blockPair d (revAt d L A B) (-1) i
      let U := blockPair d (fun j => (s j:Int)) 0 i
      Z.1*U.2-Z.2*U.1 = C.1*A+C.2.1*B+C.2.2 := by
  obtain ⟨a,b,u,c,e,v,init,det,step⟩ := reverse_affine_rows (d:Int)
  have coords (A B : Int) (j : Nat) :
      (a j*A+b j*B+u j,c j*A+e j*B+v j) =
      (reverseValue d B A (j+1),reverseValue d B A j) := by
    induction j with
    | zero =>
      obtain ⟨ha,hb,hu,hc,he,hv⟩ := init
      simp [ha,hb,hu,hc,he,hv,reverseValue]
    | succ j ih =>
      rw [step j A B]
      have h₁ := congrArg Prod.fst ih
      have h₂ := congrArg Prod.snd ih
      dsimp only at h₁ h₂
      rw [h₁,h₂]
      rfl
  have rank (j : Nat) : a j*e j-b j*c j ≠ 0 := by
    rw [det]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Int.pow_succ]
      exact Int.mul_ne_zero ih (by omega)
  have repr (A B : Int) (j : Nat) (hj : j≤L) :
      revAt d L A B j = a (L-j)*A+b (L-j)*B+u (L-j) ∧
      revAt d L A B (j+1) = c (L-j)*A+e (L-j)*B+v (L-j) := by
    have h := coords A B (L-j)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only [revAt]
    rw [show L+1-j=(L-j)+1 by omega,show L+1-(j+1)=L-j by omega]
    exact ⟨h₁.symm,h₂.symm⟩
  intro i hi
  by_cases zero : i=0
  · subst i
    let S := (d:Int)*((s 1:Int)-(s 0:Int))
    let T := (d:Int)*(s 0:Int)
    have hT : T≠0 := Int.ne_of_gt (Int.mul_pos (by omega) (by have := (sp 0 (by omega)).1; omega))
    have rk : ((d:Int)*(c L-a L))*((d:Int)*b L)-((d:Int)*(e L-b L))*((d:Int)*a L) ≠ 0 := by
      rw [prepend_det]
      exact Int.mul_ne_zero (by
        intro h
        have hh : (d:Int)*d=0 := by omega
        exact ((Int.mul_eq_zero.mp hh).elim (by omega) (by omega))) (rank L)
    obtain ⟨C,hC,eqC⟩ := determinant_linear
      ((d:Int)*(c L-a L)) ((d:Int)*(e L-b L)) ((d:Int)*(v L-u L)-1)
      ((d:Int)*a L) ((d:Int)*b L) ((d:Int)*u L) S T rk (Or.inr hT)
    refine ⟨C,hC,fun A B => ?_⟩
    have r := repr A B 0 (by omega)
    simp only [Nat.sub_zero] at r
    have ee := eqC A B
    change ((d:Int)*(revAt d L A B 1-revAt d L A B 0)+(-1))*T -
      ((d:Int)*revAt d L A B 0)*(S+0) = _
    rw [r.1,r.2,← ee]
    grind +ring
  · let j := i-1
    have ij : i=j+1 := by dsimp [j]; omega
    let n := L-j
    let S := (s j:Int)
    let T := (s i:Int)
    have hT : T≠0 := by have := (sp i hi).1; dsimp [T]; omega
    obtain ⟨C,hC,eqC⟩ := determinant_linear (a n) (b n) (u n) (c n) (e n) (v n) S T (rank n) (Or.inr hT)
    refine ⟨C,hC,fun A B => ?_⟩
    have r := repr A B j (by omega)
    rw [← ij] at r
    simp only [blockPair,if_neg zero]
    change revAt d L A B j*T-revAt d L A B i*S=_
    rw [r.1,r.2]
    exact eqC A B

end OMA.GcdBlocks

namespace OMA.GcdBlocks

open OMA.CoprimeLines
open OMA.S_oeis_a351871

/-- Arbitrarily large coprime initial states can be followed immediately
by arbitrarily long runs of any prescribed positive gcd. -/
theorem arbitrarily_long_gcd_runs (d L bound : Nat) (hd : 0<d) (hL : 0<L) :
    ∃ x y : Nat, bound ≤ x ∧ bound ≤ y ∧ 0<x ∧ 0<y ∧ x.Coprime y ∧
      ∀ i, i<L → (st x y (i+1)).1.gcd (st x y (i+1)).2 = d := by
  classical
  obtain ⟨s,h0,h1,sp,sr,sd⟩ := homogeneous_slopes d L hd
  let C (i : Fin (L+1)) := (reverse_lines d L hd s sp i.val (by omega)).choose
  have hC (i : Fin (L+1)) := (reverse_lines d L hd s sp i.val (by omega)).choose_spec
  have seeds (p : Nat) : ∃ q : Int×Int, Atomic p →
      (∀ j, ¬((p:Int) ∣ reverseValue d q.1 q.2 j ∧ (p:Int) ∣ reverseValue d q.1 q.2 (j+1))) ∧
      ((p:Int) ∣ (d:Int) ∨ ¬(p:Int) ∣ reverseValue d q.1 q.2 (L+1)) := by
    by_cases hp : Atomic p
    · obtain ⟨a,b,h⟩ := local_seeds d L p hp
      exact ⟨(a,b),fun _ => h⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  let q (p : Nat) := (seeds p).choose
  obtain ⟨A,B,_,_,cong,avoid⟩ := anchors (max (L+1) d) 0 (fun p => (q p).2) (fun p => (q p).1)
    (fun i => (C i).1) (fun i => (C i).2.1) (fun i => (C i).2.2) (fun i =>
      (hC i).1.elim Or.inl (fun h => Or.inr (Or.inl h)))
  apply realize_chosen_lines d L bound hd hL s h0 h1 sp sr sd (revAt d L A B) (revAt_eq d L A B)
  · intro i hi
    let j : Fin (L+1) := ⟨i,by omega⟩
    dsimp only
    intro bad
    exact avoid j (((hC j).2 A B).symm.trans bad)
  · intro p hp hcut i hi
    have mod := cong p hp hcut
    have loc := (seeds p).choose_spec hp
    exact small_reverse_rows d L p hp B A (q p).1 (q p).2 mod.2 mod.1 loc.1 loc.2 i hi

end OMA.GcdBlocks

namespace OMA.R_oeis_a351871_R1_H2_R1
open OMA.S_oeis_a351871

private theorem step (x y n : Nat) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    a (n+2) = g + (a n+a (n+1))/g := rfl

private theorem term_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    0 < term x y n ∧ 0 < term x y (n+1) := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [step]
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem no_units_step_bound {a b K : Nat}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (haK : a ≤ 2*K+1) (hbK : b ≤ 2*K+1) (hg : 2 ≤ a.gcd b) :
    a.gcd b + (a+b)/a.gcd b ≤ 2*K+1 := by
  let g := a.gcd b
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  change a = g*u at hu
  change b = g*v at hv
  change 2 ≤ g at hg
  have gp : 0 < g := by omega
  have u0 : 0 < u := by
    cases u with
    | zero => simp at hu; omega
    | succ => omega
  have v0 : 0 < v := by
    cases v with
    | zero => simp at hv; omega
    | succ => omega
  have uv : u ≠ v := fun h => hab (hu.trans ((congrArg (g * ·) h).trans hv.symm))
  change g + (a+b)/g ≤ 2*K+1
  rw [hu, hv, ← Nat.mul_add, Nat.mul_div_cancel_left _ gp]
  by_cases g2 : g = 2
  · rw [g2] at hu hv ⊢
    omega
  have estimate {s t : Nat} (hs : 0 < s) (hst : s < t) : g+(s+t) ≤ g*t := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ g by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [hi,hj]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  by_cases h : u < v
  · exact Nat.le_trans (estimate u0 h) (by simpa only [← hv] using hbK)
  · rw [Nat.add_comm u v]
    exact Nat.le_trans (estimate (t := u) v0 (by omega)) (by simpa only [← hu] using haK)

private theorem no_units_distinct {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1)))
    (n : Nat) (later : T ≤ n) : term x y n ≠ term x y (n+1) := by
  let a := term x y
  intro eq
  let z := a n
  have h₁ : a (n+1) = z := eq.symm
  have zpos : 0 < z := (term_pos hx hy n).1
  have h₂ : a (n+2) = z+2 := by
    have h := step x y n
    change a (n+2) = z.gcd (a (n+1)) + (z+a (n+1))/(z.gcd (a (n+1))) at h
    rw [h₁,Nat.gcd_self,show z+z=z*2 by omega,Nat.mul_div_cancel_left _ zpos] at h
    exact h
  have gg : z.gcd (z+2) = 2 := by
    have hh := hn (n+1) (by omega)
    change 2 ≤ (a (n+1)).gcd (a (n+2)) at hh
    rw [h₁,h₂] at hh
    have small : z.gcd (z+2) ≤ 2 := by
      rw [Nat.add_comm z 2, Nat.gcd_add_self_right]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    omega
  have h₃ : a (n+3) = z+3 := by
    have h := step x y (n+1)
    change a (n+3) = (a (n+1)).gcd (a (n+2)) +
      (a (n+1) + a (n+2)) / ((a (n+1)).gcd (a (n+2))) at h
    rw [h₁,h₂,gg] at h
    omega
  have bad := hn (n+2) (by omega)
  change 2 ≤ (a (n+2)).gcd (a (n+3)) at bad
  rw [h₂,h₃,show z+3 = 1+(z+2) by omega,Nat.gcd_add_self_right] at bad
  simp at bad

/-- A tail without coprime pairs is bounded, independently of initial parity. -/
theorem bounded_of_no_units {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1))) :
    ∃ B : Nat, ∀ n ≥ T, term x y n ≤ B := by
  let a := term x y
  have distinct := no_units_distinct hx hy hn
  let K := a T + a (T+1)
  refine ⟨2*K+1, ?_⟩
  have pair (i : Nat) : a (T+i) ≤ 2*K+1 ∧ a (T+i+1) ≤ 2*K+1 := by
    induction i with
    | zero => dsimp [K]; omega
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have next := no_units_step_bound (term_pos hx hy (T+i)).1
        (term_pos hx hy (T+i)).2 (distinct (T+i) (by omega)) ih.1 ih.2 (hn (T+i) (by omega))
      change term x y (T+i+2) ≤ 2*K+1
      rw [step]
      exact next
  intro n hnT
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnT
  exact (pair i).1

private theorem no_units_fresh {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1)))
    (n : Nat) (later : T ≤ n) :
    term x y (n+2) ≠ term x y n ∧ term x y (n+2) ≠ term x y (n+1) := by
  let a := term x y
  refine ⟨?_, Ne.symm (no_units_distinct hx hy hn (n+1) (by omega))⟩
  intro same
  have next := step x y (n+1)
  change a (n+3) = (a (n+1)).gcd (a (n+2)) +
    (a (n+1) + a (n+2)) / ((a (n+1)).gcd (a (n+2))) at next
  change a (n+2) = a n at same
  rw [same, Nat.gcd_comm (a (n+1)) (a n), Nat.add_comm (a (n+1)) (a n)] at next
  exact no_units_distinct hx hy hn (n+2) (by omega) ((step x y n).trans next.symm)

private theorem no_units_large {a b M : Nat} (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hga : 2 ≤ a.gcd b) (aM : a ≤ M) (bM : b ≤ M)
    (big : 16 ≤ M) (freshA : a.gcd b+(a+b)/a.gcd b ≠ a)
    (freshB : a.gcd b+(a+b)/a.gcd b ≠ b) :
    let c := a.gcd b+(a+b)/a.gcd b
    ((M-1 ≤ c ∧ c%2 = 0) → False) ∧ (c=M → a=M-1 ∨ b=M-1) := by
  let g := a.gcd b
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  change a = g*u at hu
  change b = g*v at hv
  change 2 ≤ g at hga
  have gp : 0 < g := by omega
  have u0 : 0 < u := by cases u <;> simp_all
  have v0 : 0 < v := by cases v <;> simp_all
  have uv : u ≠ v := fun h => ab (hu.trans ((congrArg (g * ·) h).trans hv.symm))
  have emit : a.gcd b + (a+b)/a.gcd b = g+(u+v) := by
    change g+(a+b)/g = _
    rw [hu,hv,← Nat.mul_add,Nat.mul_div_cancel_left _ gp]
  dsimp only
  rw [emit] at freshA freshB ⊢
  by_cases g2 : g = 2
  · rw [g2] at hu hv freshA freshB ⊢
    omega
  have estimate {s t : Nat} (hs : 0 < s) (hst : s < t) (htM : g*t ≤ M) :
      g+(s+t)+2 ≤ M := by
    have via (h : g+(s+t)+2 ≤ g*t) := Nat.le_trans h htM
    by_cases four : 4 ≤ t
    · apply via
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ g by omega)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le four
      rw [hi,hj]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    by_cases five : 5 ≤ g
    · apply via
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le five
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [hi,hj]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    omega
  by_cases h : u < v
  · have bound := estimate u0 h (show g*v ≤ M from hv ▸ bM)
    omega
  · have bound := estimate v0 (show v<u by omega) (show g*u ≤ M from hu ▸ aM)
    omega

private theorem small_unit (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ux : x ≤ 15) (uy : y ≤ 15) :
    ∃ n, (term x y n).gcd (term x y (n+1)) = 1 := by
  have cert : ∀ a b : Fin 15, ∃ i : Fin 7,
      (term (a.val+1) (b.val+1) i.val).gcd
        (term (a.val+1) (b.val+1) (i.val+1)) = 1 := by decide
  obtain ⟨i, h⟩ := cert ⟨x-1, by omega⟩ ⟨y-1, by omega⟩
  exact ⟨i.val, by simpa only [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] using h⟩

private theorem reseed (x y K t : Nat) :
    st (term x y K) (term x y (K+1)) t = st x y (K+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show K+(t+1)=(K+t)+1 by omega]
    simp only [st,ih]

/-- Coprime consecutive terms occur arbitrarily late in every positive orbit. -/
theorem coprime_pairs_recur (x y : Nat) (hx : 0 < x) (hy : 0 < y) (T : Nat) :
    ∃ n ≥ T, (term x y n).gcd (term x y (n+1)) = 1 := by
  let a := term x y
  apply Classical.byContradiction
  intro absent
  have nonunit (n : Nat) (ht : T ≤ n) : 2 ≤ (a n).gcd (a (n+1)) := by
    have h : (a n).gcd (a (n+1)) ≠ 1 := fun e => absent ⟨n,ht,e⟩
    have hh : 0 < (a n).gcd (a (n+1)) := Nat.gcd_pos_of_pos_left _ (term_pos hx hy n).1
    omega
  have distinct (n : Nat) (ht : T ≤ n) : a n ≠ a (n+1) :=
    no_units_distinct hx hy nonunit n ht
  have contradiction_at (B : Nat) : ∀ K, T ≤ K → (∀ n ≥ K, a n ≤ B) → False := by
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro K hK all
      by_cases low : B ≤ 15
      · obtain ⟨t,hit⟩ := small_unit (a K) (a (K+1)) (term_pos hx hy K).1
          (term_pos hx hy K).2 (by have := all K (by omega); omega)
          (by have := all (K+1) (by omega); omega)
        change (st (a K) (a (K+1)) t).1.gcd (st (a K) (a (K+1)) t).2 = 1 at hit
        rw [reseed] at hit
        have bad := nonunit (K+t) (by omega)
        change 2 ≤ (st x y (K+t)).1.gcd (st x y (K+t)).2 at bad
        omega
      have localBounds (n : Nat) (hk : K ≤ n) :
          (B-1 ≤ a (n+2) ∧ a (n+2)%2=0 → False) ∧
          (a (n+2)=B → a n=B-1 ∨ a (n+1)=B-1) := by
        have eqn := step x y n
        change a (n+2) = (a n).gcd (a (n+1)) + (a n+a (n+1))/(a n).gcd (a (n+1)) at eqn
        have h := no_units_large (M:=B) (term_pos hx hy n).1 (term_pos hx hy n).2
          (distinct n (by omega)) (nonunit n (by omega)) (all n hk) (all (n+1) (by omega))
          (by omega) (eqn ▸ (no_units_fresh hx hy nonunit n (by omega)).1)
          (eqn ▸ (no_units_fresh hx hy nonunit n (by omega)).2)
        rw [eqn]
        exact h
      apply ih (B-1) (by omega) (K+4) (by omega)
      intro m hm
      have below := all m (by omega)
      by_cases top : a m=B
      · let z := m-4
        have hz : K ≤ z := by dsimp [z]; omega
        have target : z+2+2=m := by dsimp [z]; omega
        have him := localBounds (z+2) (by omega)
        rw [target] at him
        have isOdd : B%2=1 := by
          have stop := him.1
          rw [top] at stop
          by_cases even : B%2=0
          · exact False.elim (stop ⟨by omega,even⟩)
          · omega
        have e0 := (localBounds z hz).1
        have e1 := (localBounds (z+1) (by omega)).1
        change (B-1 ≤ a (z+2+1) ∧ a (z+2+1)%2=0 → False) at e1
        rcases him.2 top with b | b
        · exact False.elim (e0 ⟨by omega,by omega⟩)
        · exact False.elim (e1 ⟨by omega,by omega⟩)
      · omega
  obtain ⟨B,hB⟩ := bounded_of_no_units hx hy nonunit
  exact contradiction_at B T (by omega) hB

end OMA.R_oeis_a351871_R1_H2_R1

namespace OMA.GcdBlocks

open OMA.S_oeis_a351871

/-- In a sequence that returns to 1, a 1 followed by a run of B twos rules
out every eventual period with preperiod plus period at most B. -/
theorem period_obstruction (g : Nat → Nat) (B : Nat) (first : g 0 = 1)
    (block : ∀ n, 0 < n → n ≤ B → g n = 2)
    (returns : ∀ T, ∃ n, T ≤ n ∧ g n = 1)
    (K P : Nat) (hP : 0 < P) (hB : K + P ≤ B) :
    ¬ (∀ n, K ≤ n → g (n+P) = g n) := by
  intro periodic
  by_cases hK : K = 0
  · have cycle := periodic 0 (by omega)
    rw [Nat.zero_add,first,block P hP (by omega)] at cycle
    contradiction
  · have tail (n : Nat) (hn : K ≤ n) : g n = 2 := by
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases le : n ≤ B
        · exact block n (by omega) le
        · have hsub : K ≤ n-P := by omega
          have eq := periodic (n-P) hsub
          rw [Nat.sub_add_cancel (by omega : P ≤ n)] at eq
          exact eq.trans (ih (n-P) (by omega) hsub)
    obtain ⟨n,hn,unit⟩ := returns K
    have ht := tail n hn
    omega

/-- For every bound on the sum of preperiod and period, arbitrarily large
positive mixed-parity coprime seeds violate that bound. -/
theorem no_uniform_gcd_period (B seedBound : Nat) :
    ∃ x y : Nat, seedBound ≤ x ∧ seedBound ≤ y ∧ 0 < x ∧ 0 < y ∧
      x.Coprime y ∧ x%2=1 ∧ y%2=0 ∧
      ∀ K P : Nat, 0 < P → K+P ≤ B → ¬ (∀ n, K ≤ n →
        (term x y (n+P)).gcd (term x y (n+P+1)) =
        (term x y n).gcd (term x y (n+1))) := by
  obtain ⟨x,y,bx,by',hx,hy,hc,hblock⟩ :=
    arbitrarily_long_gcd_runs 2 (B+1) seedBound (by decide) (by omega)
  have firstTwo := hblock 0 (by omega)
  have dy := Nat.gcd_dvd_left (st x y 1).1 (st x y 1).2
  rw [firstTwo] at dy
  change 2 ∣ y at dy
  have odd : ¬ 2 ∣ x := by
    intro dx
    have h := Nat.dvd_gcd dx dy
    rw [show x.gcd y=1 from hc] at h
    omega
  refine ⟨x,y,bx,by',hx,hy,hc,by omega,by omega,?_⟩
  let g (n : Nat) := (term x y n).gcd (term x y (n+1))
  have run (n : Nat) (hn : 0<n) (hB : n≤B) : g n = 2 := by
    cases n with
    | zero => omega
    | succ i => exact hblock i (by omega)
  exact period_obstruction g B hc run (OMA.R_oeis_a351871_R1_H2_R1.coprime_pairs_recur x y hx hy)

end OMA.GcdBlocks

#print axioms OMA.GcdBlocks.arbitrarily_long_gcd_runs
#print axioms OMA.GcdBlocks.no_uniform_gcd_period
