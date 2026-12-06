import Lean

namespace OMA.S_oeis_a351871
def st (x y : Nat) : Nat → Nat × Nat
  | 0 => (x,y)
  | n+1 => ((st x y n).2, (st x y n).1.gcd (st x y n).2 +
      ((st x y n).1+(st x y n).2)/((st x y n).1.gcd (st x y n).2))
end OMA.S_oeis_a351871

/-!
# Admissible finite gcd words for A351871

Every prescribed positive finite word has a bounded, decidable endpoint test. It passes
exactly when the word is realized by initial terms exceeding any prescribed bound.
The reverse recurrence produces the integer rows used by the test. Local divisibility,
two homogeneous directions and a simultaneous coprimality sieve lift an accepted row
to a genuine positive orbit.
-/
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

namespace OMA.GcdWords
open OMA.CoprimeLines

/-- A common multiple of a finite word clears all denominators. A common
prime divisor of a later pair pulls back to the initial pair. -/
theorem homogeneous_slopes {L G : Nat} (g : Nat → Nat)
    (gpos : ∀ i < L, 0 < g i) (gp : 0 < G) (div : ∀ i < L, g i ∣ G) :
    ∃ s : Nat → Nat, (∀ i ≤ L+1, 0 < s i) ∧
      (∀ i < L, g i * s (i+2) = s i + s (i+1)) ∧
      (∀ i < L, g i ∣ s i ∧ g i ∣ s (i+1)) ∧
      (∀ i < L, ∀ p : Nat, Atomic p → G < p → ¬ (p ∣ s i ∧ p ∣ s (i+1))) := by
  let row (i : Nat) := Nat.rec (motive := fun _ => Nat × Nat) (G^L,G^L)
    (fun j v => (v.2,(v.1+v.2)/g j)) i
  let s (i : Nat) := (row i).1
  have scaled (i : Nat) (hi : i ≤ L) :
      ∃ a b : Nat, 0 < a ∧ 0 < b ∧ row i = (G^(L-i)*a,G^(L-i)*b) := by
    induction i with
    | zero => exact ⟨1,1,by decide,by decide,by
        change (G^L,G^L) = (G^(L-0)*1,G^(L-0)*1)
        simp⟩
    | succ i ih =>
      obtain ⟨a,b,ha,hb,he⟩ := ih (by omega)
      obtain ⟨q,hq⟩ := div i (by omega)
      have qpos : 0 < q := by
        cases q with
        | zero => simp_all
        | succ q => omega
      let P := G^(L-(i+1))
      have ep : G^(L-i) = P*G := by
        rw [show L-i=L-(i+1)+1 by omega,Nat.pow_succ]
      refine ⟨G*b,q*(a+b),Nat.mul_pos gp hb,Nat.mul_pos qpos (by omega),?_⟩
      change ((row i).2,((row i).1+(row i).2)/g i) = (P*(G*b),P*(q*(a+b)))
      rw [he,ep]
      change (P*G*b,(P*G*a+P*G*b)/g i) = _
      have sum : P*G*a+P*G*b = g i*(P*(q*(a+b))) := by
        rw [hq]; grind +ring
      rw [sum,Nat.mul_div_cancel_left _ (gpos i (by omega)),Nat.mul_assoc]
  have divides (i : Nat) (hi : i < L) : g i ∣ s i ∧ g i ∣ s (i+1) := by
    obtain ⟨a,b,_,_,he⟩ := scaled i (by omega)
    change g i ∣ (row i).1 ∧ g i ∣ (row i).2
    rw [he,show L-i=L-(i+1)+1 by omega,Nat.pow_succ]
    have dv := Nat.dvd_mul_left_of_dvd (div i hi) (G^(L-(i+1)))
    exact ⟨Nat.dvd_mul_right_of_dvd dv a,Nat.dvd_mul_right_of_dvd dv b⟩
  have integral (i : Nat) (hi : i < L) : g i*s (i+2) = s i+s (i+1) :=
    Nat.mul_div_cancel' (Nat.dvd_add (divides i hi).1 (divides i hi).2)
  have back (i : Nat) (hi : i ≤ L) (p : Nat) :
      p ∣ s i → p ∣ s (i+1) → p ∣ G^L := by
    induction i with
    | zero => exact fun h _ => h
    | succ i ih =>
      intro h₁ h₂
      have hsum : p ∣ s i+s (i+1) := (integral i (by omega)) ▸ Nat.dvd_mul_left_of_dvd h₂ (g i)
      exact ih (by omega) ((Nat.dvd_add_iff_left h₁).mpr hsum) h₁
  refine ⟨s,?_,integral,divides,?_⟩
  · intro i hi
    by_cases h : i ≤ L
    · obtain ⟨a,b,ha,_,he⟩ := scaled i h
      change 0 < (row i).1
      rw [he]; exact Nat.mul_pos (Nat.pow_pos gp) ha
    · obtain ⟨a,b,_,hb,he⟩ := scaled L (Nat.le_refl _)
      rw [show i=L+1 by omega]
      change 0 < (row L).2
      rw [he]; exact Nat.mul_pos (Nat.pow_pos gp) hb
  · intro i hi p hp hlarge h
    exact (Nat.not_le.mpr hlarge) (Nat.le_of_dvd gp (hp.dvd_of_dvd_pow (back i (by omega) p h.1 h.2)))

end OMA.GcdWords

namespace OMA.GcdWords

def backPair (g : Nat → Nat) (L : Nat) (a b c : Int) : Nat → Int × Int
  | 0 => (a,b)
  | n+1 => let v := backPair g L a b c n; let d : Int := g (L-(n+1));
    (d*(v.2-c*d)-v.1,v.1)

def backValue (g : Nat → Nat) (L : Nat) (a b c : Int) (i : Nat) : Int :=
  if i≤L then (backPair g L a b c (L-i)).1 else b

theorem back_pair_eq (g : Nat → Nat) {i L : Nat} (hi : i≤L) (a b c : Int) :
    backPair g L a b c (L-i)=(backValue g L a b c i,backValue g L a b c (i+1)) := by
  apply Prod.ext
  · simp only [backValue,if_pos hi]
  · change (backPair _ _ _ _ _ _).2=backValue _ _ _ _ _ _
    by_cases h : i=L
    · subst i; simp [backValue,backPair,show ¬L+1≤L by omega]
    · have h1 : i+1≤L := by omega
      rw [backValue,if_pos h1,show L-i=L-(i+1)+1 by omega]
      rfl

theorem back_recurrence (g : Nat → Nat) {i L : Nat} (hi : i<L) (a b c : Int) :
    let V := backValue g L a b c
    (g i:Int)*V (i+2)=V i+V (i+1)+c*(g i:Int)^2 := by
  dsimp only
  have u := congrArg Prod.fst (back_pair_eq g (show i≤L by omega) a b c)
  rw [show L-i=L-(i+1)+1 by omega] at u
  simp only [backPair,show L-(L-(i+1)+1)=i by omega] at u
  rw [back_pair_eq g (show i+1≤L by omega) a b c] at u
  dsimp only at u
  grind +ring

theorem back_independent (g : Nat → Nat) {L : Nat} (gp : ∀i<L, 0<g i)
    (D : Nat → Int) (pos : 0<D (L+1)) (hom : ∀i<L,(g i:Int)*D (i+2)=D i+D (i+1)) :
    ∀i≤L, backValue g L 1 0 0 i*D (i+1)-backValue g L 1 0 0 (i+1)*D i ≠ 0 := by
  let E := backValue g L 1 0 0
  let W (i : Nat) := E i*D (i+1)-E (i+1)*D i
  have down (j : Nat) (hj : j≤L) : W (L-j) ≠ 0 := by
    induction j with
    | zero => simpa [W,E,backValue,backPair,show ¬L+1≤L by omega] using (Int.ne_of_gt pos)
    | succ j ih =>
      let i := L-(j+1)
      have ie : i+1=L-j := by dsimp [i]; omega
      have il : i<L := by dsimp [i]; omega
      have prev : W (i+1) ≠ 0 := ie ▸ ih (by omega)
      have eqe := back_recurrence g il (1:Int) 0 0
      change (g i:Int)*E (i+2)=E i+E (i+1)+0*(g i:Int)^2 at eqe
      have eqd := hom i il
      have id : W i = -(g i:Int)*W (i+1) := by
        dsimp only [W]; grind +ring
      change W i ≠ 0
      rw [id]
      exact Int.mul_ne_zero (Int.neg_ne_zero.mpr (by have := gp i il; omega)) prev
  intro i hi
  have e := down (L-i) (by omega)
  rwa [show L-(L-i)=i by omega] at e

theorem back_congr (g : Nat → Nat) (L : Nat) {a b a' b' c m : Int}
    (ha : m ∣ a-a') (hb : m ∣ b-b') (i : Nat) :
    m ∣ backValue g L a b c i-backValue g L a' b' c i := by
  have both (j : Nat) : let v:=backPair g L a b c j; let w:=backPair g L a' b' c j;
      m∣v.1-w.1 ∧ m∣v.2-w.2 := by
    induction j with
    | zero => exact ⟨ha,hb⟩
    | succ j ih =>
      dsimp only at ih
      dsimp only [backPair]
      let u := backPair g L a b c j
      let v := backPair g L a' b' c j
      let d : Int := g (L-(j+1))
      change m∣d*(u.2-c*d)-u.1-(d*(v.2-c*d)-v.1) ∧ m∣u.1-v.1
      have eq : d*(u.2-c*d)-u.1-(d*(v.2-c*d)-v.1)=d*(u.2-v.2)-(u.1-v.1) := by grind +ring
      rw [eq]; exact ⟨Int.dvd_sub (Int.dvd_mul_of_dvd_right ih.2) ih.1,ih.1⟩
  by_cases hi : i≤L
  · simpa only [backValue,if_pos hi] using (both (L-i)).1
  · simpa only [backValue,if_neg hi] using hb

end OMA.GcdWords

namespace OMA.GcdWords
open OMA.CoprimeLines OMA.S_oeis_a351871

private theorem finite_bound (f : Nat → Nat) (n : Nat) : ∃ B, ∀ i ≤ n, f i ≤ B := by
  induction n with
  | zero => exact ⟨f 0,fun i h => by
      have hz : i=0 := by omega
      exact hz ▸ Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    exact ⟨max B (f (n+1)),fun i hi => by
      by_cases past : i ≤ n
      · exact Nat.le_trans (h i past) (Nat.le_max_left ..)
      · have e : i=n+1 := by omega
        exact e ▸ Nat.le_max_right ..⟩

/-- Finite arithmetic certificate for a word. The two normalized columns in each row
specify the intercept and the slope of each of the two consecutive terms. -/
theorem realize_lines (g : Nat → Nat) {L C : Nat} (lc : L≤C)
    (V D : Nat → Int) (A B S T : Fin L → Int)
    (gp : ∀ i<L, 0<g i) (dp : ∀ i≤L+1, 0<D i)
    (aff : ∀ i<L, (g i:Int)*V (i+2)=V i+V (i+1)+(g i:Int)^2)
    (hom : ∀ i<L, (g i:Int)*D (i+2)=D i+D (i+1))
    (scale : ∀ i : Fin L, V i=(g i:Int)*A i ∧ V (i.val+1)=(g i:Int)*B i ∧
      D i=(g i:Int)*S i ∧ D (i.val+1)=(g i:Int)*T i)
    (det : ∀ i, A i*T i-B i*S i ≠ 0)
    (small : ∀ p, Atomic p → p≤C → ∀ i, ¬ ((p:Int)∣A i ∧ (p:Int)∣B i))
    (large : ∀ p, Atomic p → C<p → ∀ i, ¬ ((p:Int)∣S i ∧ (p:Int)∣T i))
    (N : Nat) : ∃ x y : Nat, N<x ∧ N<y ∧ ∀ i<L, (st x y i).1.gcd (st x y i).2=g i := by
  obtain ⟨M,cap⟩ := finite_bound (fun i => (V i).natAbs) (L+1)
  obtain ⟨r,hr,hcop⟩ := arbitrarily_large lc A B S T det
    (fun p hp pc => ⟨0,by simpa using small p hp pc⟩) (fun p hp pc i _ => large p hp pc i) (M+N+1)
  let z (i : Nat) := V i+(r:Int)*D i
  have pos (i : Nat) (hi : i≤L+1) : (N:Int)<z i := by
    have h := cap i hi
    have gr := Int.mul_le_mul_of_nonneg_left (show 1≤D i from dp i hi) (show 0≤(r:Int) by omega)
    dsimp [z]; simp only [Int.mul_one] at gr; change (V i).natAbs≤M at h; omega
  let a (i : Nat) := (z i).toNat
  have cast (i : Nat) (hi : i≤L+1) : (a i:Int)=z i := Int.toNat_of_nonneg (by have := pos i hi; omega)
  have gd (n : Nat) (hn : n<L) : (a n).gcd (a (n+1))=g n := by
    let i : Fin L := ⟨n,hn⟩
    have e := scale i
    have pair (x y : Int) (ha : V n=(g n:Int)*x) (hb : D n=(g n:Int)*y) : (a n:Int)=(g n:Int)*(x+(r:Int)*y) := by
      rw [cast _ (by omega)]; dsimp only [z]; rw [ha,hb]; grind +ring
    have xeq := pair (A i) (S i) e.1 e.2.2.1
    have yeq : (a (n+1):Int)=(g n:Int)*(B i+(r:Int)*T i) := by
      rw [cast _ (by omega)]; dsimp only [z]; change V (i.val+1)+r*D (i.val+1)=_; rw [e.2.1,e.2.2.2]; dsimp [i]; grind +ring
    change Int.gcd (a n:Int) (a (n+1):Int)=g n
    rw [xeq,yeq,Int.gcd_mul_left,hcop]; simp
  have recur (i : Nat) (hi : i<L) : g i*a (i+2)=a i+a (i+1)+g i*g i := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_mul,Int.natCast_add,cast (i+2) (by omega),cast (i+1) (by omega),cast i (by omega)]
    have e := aff i hi; have f := hom i hi
    dsimp only [z]; grind +ring
  have states (i : Nat) (hi : i≤L) : st (a 0) (a 1) i = (a i,a (i+1)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change ((st _ _ i).2,_) = _
      rw [ih (by omega)]
      change (a (i+1),(a i).gcd (a (i+1))+(a i+a (i+1))/(a i).gcd (a (i+1)))=_
      rw [gd i (by omega)]
      have e := recur i (by omega)
      have dv : g i ∣ a i+a (i+1) := gd i (by omega) ▸ Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
      have mul := Nat.mul_div_cancel' dv
      have eq : g i+(a i+a (i+1))/g i = a (i+2) := by
        apply Nat.eq_of_mul_eq_mul_left (gp i (by omega)); rw [Nat.mul_add,mul]; omega
      rw [eq]
  refine ⟨a 0,a 1,?_,?_,fun i hi => ?_⟩
  · have := pos 0 (by omega); have := cast 0 (by omega); omega
  · have := pos 1 (by omega); have := cast 1 (by omega); omega
  · rw [states i (by omega)]; exact gd i hi

end OMA.GcdWords

namespace OMA.GcdWords
open OMA.CoprimeLines OMA.S_oeis_a351871

private theorem affine_nonzero {a c : Int} {x : Nat} (ha : a ≠ 0) (hx : c.natAbs < x) :
    a*(x:Int)+c ≠ 0 := by
  intro h
  have eq : a*(x:Int) = -c := by omega
  have h' := congrArg Int.natAbs eq
  simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at h'
  have hle := Nat.le_mul_of_pos_right x (Int.natAbs_pos.mpr ha)
  rw [Nat.mul_comm] at hle; omega

private theorem bnd (f : Nat → Nat) (n : Nat) : ∃ B, ∀ i≤n, f i ≤ B := by
  induction n with
  | zero => exact ⟨f 0,fun i hi => (show i=0 by omega) ▸ Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨B,h⟩ := ih
    exact ⟨max B (f (n+1)),fun i hi => by
      by_cases past : i ≤ n
      · exact Nat.le_trans (h i past) (Nat.le_max_left ..)
      · exact (show i=n+1 by omega) ▸ Nat.le_max_right ..⟩

/-- Lift a finite trace whose gcds have the prescribed local divisibility at all small primes. -/
theorem lift_trace (g : Nat → Nat) {L C : Nat} (lc : L≤C)
    (gp : ∀ i<L, 0<g i) (V : Nat → Int) (D : Nat → Nat)
    (dp : ∀ i≤L+1, 0<D i)
    (aff : ∀ i<L, (g i:Int)*V (i+2)=V i+V (i+1)+(g i:Int)^2)
    (hom : ∀ i<L, g i*D (i+2)=D i+D (i+1))
    (sd : ∀ i<L, g i∣D i ∧ g i∣D (i+1))
    (large : ∀ p, Atomic p → C<p → ∀ i<L, ¬(p∣D i ∧ p∣D (i+1)))
    (vd : ∀ i<L, (g i:Int)∣V i ∧ (g i:Int)∣V (i+1))
    (small : ∀ p, Atomic p → p≤C → ∀ i<L,
      ¬((p:Int)*(g i:Int)∣V i ∧ (p:Int)*(g i:Int)∣V (i+1)))
    (M : Nat) (mp : 0<M) (md : ∀i<L,g i∣M)
    (ms : ∀p, Atomic p → p≤C → ∀i<L,p*g i∣M) (N : Nat) :
    ∃ x y : Nat, N<x ∧ N<y ∧ ∀ i<L, (st x y i).1.gcd (st x y i).2=g i := by
  let E := backValue g L 1 0 0
  let D' (i : Nat) : Int := D i
  have hiD (i : Nat) (hi : i<L) : (g i:Int)*D' (i+2)=D' i+D' (i+1) := by
    dsimp only [D']; exact_mod_cast hom i hi
  have hiE (i : Nat) (hi : i<L) : (g i:Int)*E (i+2)=E i+E (i+1) := by
    simpa [E] using back_recurrence g hi (1:Int) 0 0
  have indep := back_independent g gp D' (show 0<D' (L+1) by dsimp only [D']; exact_mod_cast dp _ (Nat.le_refl _)) hiD
  let det (i : Nat) : Int := V i*D' (i+1)-V (i+1)*D' i
  obtain ⟨bound,cap⟩ := bnd (fun i => (det i).natAbs) L
  let r := bound+1
  let w := (r:Int)*(M:Int)
  let Z (i : Nat) := V i+w*E i
  have ne (i : Nat) (hi : i<L) : Z i*D' (i+1)-Z (i+1)*D' i ≠ 0 := by
    have nonzero := affine_nonzero (x:=r) (c:=det i)
      (Int.mul_ne_zero (show (M:Int)≠0 by omega) (indep i (by omega))) (show (det i).natAbs<r by have := cap i (by omega); dsimp [r]; omega)
    intro eq
    apply nonzero
    dsimp only [Z,w] at eq
    dsimp only [det,E] at eq ⊢
    grind +ring
  have adz (i j : Nat) (hdiv : (g i:Int)∣V j) (hi : i<L) : (g i:Int)∣Z j := by
    apply Int.dvd_add hdiv
    have dv := Int.ofNat_dvd.mpr (md i hi)
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right dv)
  let A (i : Fin L) := Z i/(g i:Int)
  let B (i : Fin L) := Z (i.val+1)/(g i:Int)
  let S (i : Fin L) := D' i/(g i:Int)
  let T (i : Fin L) := D' (i.val+1)/(g i:Int)
  have quo {v d : Int} (h : d∣v) : v=d*(v/d) := by rw [Int.mul_comm,Int.ediv_mul_cancel h]
  have scale (i : Fin L) : Z i=(g i:Int)*A i ∧ Z (i.val+1)=(g i:Int)*B i ∧
      D' i=(g i:Int)*S i ∧ D' (i.val+1)=(g i:Int)*T i :=
    ⟨quo (adz _ _ (vd i i.isLt).1 i.isLt),quo (adz _ _ (vd i i.isLt).2 i.isLt),
      quo (Int.ofNat_dvd.mpr (sd i i.isLt).1),quo (Int.ofNat_dvd.mpr (sd i i.isLt).2)⟩
  apply realize_lines g lc Z D' A B S T gp (fun i hi => by dsimp only [D']; exact_mod_cast dp i hi) _ hiD scale _ _ _ N
  · intro i hi
    have e := aff i hi; have f := hiE i hi; dsimp only [Z]; grind +ring
  · intro i eq
    have e := scale i
    apply ne i i.isLt
    rw [e.1,e.2.1,e.2.2.1,e.2.2.2]
    grind +ring
  · intro p hp pc i bad
    have h := scale i
    apply small p hp pc i i.isLt
    have trans (j : Nat) (v : Int) (mul : Z j=(g i:Int)*v) (dv : (p:Int)∣v) : (p:Int)*(g i:Int)∣V j := by
      have dM : (p:Int)*(g i:Int)∣(M:Int) := Int.ofNat_dvd.mpr (ms p hp pc i i.isLt)
      have dprod : (p:Int)*(g i:Int)∣w*E j := Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right dM)
      obtain ⟨t,eq⟩ := dv
      have dz : (p:Int)*(g i:Int)∣Z j := ⟨t,by rw [mul,eq]; grind +ring⟩
      have res := Int.dvd_sub dz dprod
      simpa [Z] using res
    exact ⟨trans _ _ h.1 bad.1,trans _ _ h.2.1 bad.2⟩
  · intro p hp pc i bad
    have h := scale i
    apply large p hp pc i i.isLt
    constructor
    · apply Int.ofNat_dvd.mp; change (p:Int)∣D' i; rw [h.2.2.1]; exact Int.dvd_mul_of_dvd_right bad.1
    · apply Int.ofNat_dvd.mp; change (p:Int)∣D' (i.val+1); rw [h.2.2.2]; exact Int.dvd_mul_of_dvd_right bad.2

end OMA.GcdWords

namespace OMA.GcdWords
open OMA.CoprimeLines OMA.S_oeis_a351871

def productTo (g : Nat→Nat) : Nat→Nat
  | 0 => 1
  | n+1 => productTo g n * g n

theorem product_pos {g : Nat→Nat} {n : Nat} (pos : ∀i<n, 0<g i) : 0<productTo g n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (ih (fun i hi => pos i (by omega))) (pos n (by omega))

theorem divides_product (g : Nat→Nat) {i n : Nat} (hi : i<n) : g i∣productTo g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (show i≤n by omega) with h|h
    · exact Nat.dvd_mul_right_of_dvd (ih h) _
    · exact h ▸ Nat.dvd_mul_left ..

def cutoff (g : Nat→Nat) (L : Nat) := max L (productTo g L)
def multiple (C : Nat) := productTo (fun i => i+1) C
def modulus (g : Nat→Nat) (L : Nat) := productTo g L * multiple (cutoff g L)

def finiteTest (g : Nat→Nat) (L : Nat) : Prop :=
  ∃ a b : Fin (modulus g L), ∀ i : Fin L,
    let V := backValue g L (a.val:Int) (b.val:Int) 1
    (g i:Int)∣V i ∧ (g i:Int)∣V (i.val+1) ∧
    ∀ j : Fin (cutoff g L+1), 1<j.val →
      ¬((j.val:Int)*(g i:Int)∣V i ∧ (j.val:Int)*(g i:Int)∣V (i.val+1))

instance (g : Nat→Nat) (L : Nat) : Decidable (finiteTest g L) := by unfold finiteTest; infer_instance

private theorem multiple_div {p C : Nat} (hp : 0<p) (pc : p≤C) : p∣multiple C := by
  have h := divides_product (fun i => i+1) (show p-1<C by omega)
  change p∣productTo (fun i => i+1) C
  exact (show p-1+1=p by omega) ▸ h

theorem modulus_pos {g : Nat→Nat} {L : Nat} (gp : ∀i<L,0<g i) : 0<modulus g L :=
  Nat.mul_pos (product_pos gp) (product_pos (fun _ _ => by omega))

theorem modulus_dvd (g : Nat→Nat) {L i : Nat} (hi : i<L) : g i∣modulus g L :=
  Nat.dvd_mul_right_of_dvd (divides_product g hi) _

theorem modulus_dvd_mul (g : Nat→Nat) {L i p : Nat} (hi : i<L) (hp : 0<p) (pc : p≤cutoff g L) :
    p*g i∣modulus g L := by
  rw [Nat.mul_comm p]
  exact Nat.mul_dvd_mul (divides_product g hi) (multiple_div hp pc)

/-- A finite endpoint search suffices for positive seeds realizing any prescribed positive gcd word. -/
theorem finite_sufficient {g : Nat→Nat} {L : Nat} (gp : ∀i<L,0<g i) (ht : finiteTest g L) (N : Nat) :
    ∃ x y : Nat, N<x ∧ N<y ∧ ∀ i<L, (st x y i).1.gcd (st x y i).2=g i := by
  obtain ⟨a,b,test⟩ := ht
  let V := backValue g L (a.val:Int) (b.val:Int) 1
  obtain ⟨s,pos,hom,div,large⟩ := homogeneous_slopes g gp (product_pos gp) (fun _ hi => divides_product g hi)
  apply lift_trace g (C:=cutoff g L) (Nat.le_max_left ..) gp V s pos _ hom div _ _ _ (modulus g L)
    (modulus_pos gp) (fun _ hi => modulus_dvd g hi) (fun _ hp pc _ hi => modulus_dvd_mul g hi (by have := hp.1; omega) pc) N
  · intro i hi; simpa [V] using back_recurrence g hi (a.val:Int) (b.val:Int) 1
  · intro p hp pc i hi; exact large i hi p hp (Nat.lt_of_le_of_lt (Nat.le_max_right ..) pc)
  · intro i hi; exact ⟨(test ⟨i,hi⟩).1,(test ⟨i,hi⟩).2.1⟩
  · intro p hp pc i hi; exact (test ⟨i,hi⟩).2.2 ⟨p,by omega⟩ hp.1

end OMA.GcdWords

namespace OMA.GcdWords
open OMA.S_oeis_a351871

private theorem reconstruct (g : Nat→Nat) (L : Nat) (v : Nat→Int)
    (eqn : ∀i<L,(g i:Int)*v (i+2)=v i+v (i+1)+(g i:Int)^2) :
    ∀ i≤L+1, backValue g L (v L) (v (L+1)) 1 i=v i := by
  have rows (j : Nat) (hj : j≤L) : backPair g L (v L) (v (L+1)) 1 j=(v (L-j),v (L-j+1)) := by
    induction j with
    | zero => simp [backPair]
    | succ j ih =>
      let i := L-(j+1)
      have ind : L-j=i+1 := by dsimp [i]; omega
      have e := eqn i (by dsimp [i]; omega)
      simp only [backPair,ih (by omega),ind]
      change ((g i:Int)*(v (i+2)-1*g i)-v (i+1),v (i+1))=(v i,v (i+1))
      congr 1; grind +ring
  intro i hi
  by_cases il : i≤L
  · simp only [backValue,if_pos il,rows (L-i) (by omega),show L-(L-i)=i by omega]
  · have iz : i=L+1 := by omega
    rw [backValue,if_neg il,iz]

/-- Any realized word already passes the bounded endpoint test. -/
theorem finite_necessary {g : Nat→Nat} {L : Nat} (gp : ∀i<L,0<g i) {x y : Nat}
    (word : ∀ i<L, (st x y i).1.gcd (st x y i).2=g i) : finiteTest g L := by
  let u (i : Nat) := (st x y i).1
  have gd (i : Nat) (hi : i<L) : (u i).gcd (u (i+1))=g i := word i hi
  have recu (i : Nat) (hi : i<L) : g i*u (i+2)=u i+u (i+1)+g i*g i := by
    have next : u (i+2)=(u i).gcd (u (i+1))+(u i+u (i+1))/(u i).gcd (u (i+1)) := rfl
    have d : g i∣u i+u (i+1) := gd i hi ▸ Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    rw [next,gd i hi,Nat.mul_add,Nat.mul_div_cancel' d,Nat.add_comm]
  let v (i : Nat) : Int := u i
  have eqv (i : Nat) (hi : i<L) : (g i:Int)*v (i+2)=v i+v (i+1)+(g i:Int)^2 := by
    have e := congrArg (fun n : Nat => (n:Int)) (recu i hi)
    simp only [Int.natCast_add,Int.natCast_mul] at e
    dsimp only [v]; grind +ring
  let M := modulus g L
  have mp : 0<M := modulus_pos gp
  let a : Fin M := ⟨u L%M,Nat.mod_lt _ mp⟩
  let b : Fin M := ⟨u (L+1)%M,Nat.mod_lt _ mp⟩
  let V := backValue g L (a.val:Int) (b.val:Int) 1
  have moddiff (n : Nat) : (M:Int)∣(n:Int)-(n%M:Nat) := by
    rw [←Int.natCast_sub (Nat.mod_le ..)]; exact Int.ofNat_dvd.mpr (Nat.dvd_sub_mod n)
  have congruence (i : Nat) (hi : i≤L+1) : (M:Int)∣(u i:Int)-V i := by
    have t := back_congr g L (c:=1) (ha:=moddiff (u L)) (hb:=moddiff (u (L+1))) i
    rw [reconstruct g L v eqv i hi] at t
    exact t
  refine ⟨a,b,fun i => ?_⟩
  have move (d : Nat) (dm : d∣M) (n : Nat) (hn : n≤L+1) : d∣u n ↔ (d:Int)∣V n := by
    have diff := Int.dvd_trans (Int.ofNat_dvd.mpr dm) (congruence n hn)
    constructor
    · intro dv
      have e := Int.dvd_sub (Int.ofNat_dvd.mpr dv) diff
      rwa [show (u n:Int)-((u n:Int)-V n)=V n by omega] at e
    · intro dv
      have e := Int.dvd_add diff dv
      apply Int.ofNat_dvd.mp
      simpa using e
  have z := gd i i.isLt
  have dv : g i∣M := modulus_dvd g i.isLt
  refine ⟨(move _ dv i (by omega)).mp (z ▸ Nat.gcd_dvd_left ..),
    (move _ dv (i.val+1) (by omega)).mp (z ▸ Nat.gcd_dvd_right ..),?_⟩
  intro j jp bad
  have dj : j.val*g i∣M := modulus_dvd_mul g i.isLt (by omega) (by have := j.isLt; omega)
  have l := (move _ dj i (by omega)).mpr (show ((j.val*g i:Nat):Int)∣V i from bad.1)
  have r := (move _ dj (i.val+1) (by omega)).mpr (show ((j.val*g i:Nat):Int)∣V (i.val+1) from bad.2)
  have mul := Nat.dvd_gcd l r
  rw [z] at mul
  have small := Nat.le_of_dvd (gp i i.isLt) mul
  have big := Nat.mul_le_mul_right (g i) jp
  rw [Nat.succ_mul] at big
  have := gp i i.isLt; omega

/-- The bounded test decides exactly which finite positive gcd words occur. -/
theorem finite_iff {g : Nat→Nat} {L : Nat} (gp : ∀i<L,0<g i) :
    finiteTest g L ↔ ∀ N, ∃ x y : Nat, N<x ∧ N<y ∧ ∀ i<L, (st x y i).1.gcd (st x y i).2=g i := by
  refine ⟨finite_sufficient gp,?_⟩
  intro h
  obtain ⟨x,y,_,_,ok⟩ := h 0
  exact finite_necessary gp ok
end OMA.GcdWords

#print axioms OMA.GcdWords.finite_iff


/-!
# Local tests for words of adjacent gcds in A351871

Reverse a single step modulo a trial divisor. A proposed gcd d must be
divisible by that divisor precisely when both entries of the recovered pair
are. The finite test below examines every terminal residue pair. It detects
a length-eleven word of 1s and 5s modulo 3. Every strict contiguous piece
of that word occurs on one of two explicit positive orbits.
-/

namespace OMA.GcdWordObstruction
open OMA.S_oeis_a351871

def block (x y start count : Nat) : List Nat :=
  (List.range count).map fun i => let v := st x y (start+i); v.1.gcd v.2

/-- For a current pair (a,b), a proposed preceding gcd d fixes the
preceding first entry to d*b - a - d² modulo m. -/
private def previous (m d a b : Nat) : Nat :=
  (((d:Int)*b-a-(d:Int)^2)%(m:Int)).toNat

private def backward (m : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | d :: tail, a, b =>
    let u := previous m d a b
    decide ((u=0 ∧ a=0) ↔ d%m=0) && backward m tail u a

/-- All m² choices are finite. A false result rules out this word anywhere
on any orbit. One may use any positive modulus, including composite moduli. -/
def passes (m : Nat) (word : List Nat) : Bool :=
  (List.range m).any fun a => (List.range m).any fun b => backward m word.reverse a b

private theorem previous_true (m x y : Nat) :
    let d:=x.gcd y
    let z:=d+(x+y)/d
    previous m d (y%m) (z%m) = x%m := by
  let d:=x.gcd y
  let z:=d+(x+y)/d
  have div : d ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hit := Nat.mul_div_cancel' div
  have back : d*z=x+y+d^2 := by dsimp only [z];grind +ring
  have cast := congrArg (fun n : Nat => (n:Int)) back
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow] at cast
  have trueVal : (d:Int)*z-y-(d:Int)^2=x := by omega
  change (((d:Int)*((z:Int)%(m:Int))-((y:Int)%(m:Int))-(d:Int)^2)%(m:Int)).toNat = _
  have prod : ((d:Int)*((z:Int)%(m:Int)))%(m:Int)=((d:Int)*z)%(m:Int) := by
    rw [Int.mul_emod (d:Int) ((z:Int)%(m:Int)),Int.mul_emod (d:Int) (z:Int)]
    simp
  have difference : ((d:Int)*((z:Int)%(m:Int))-((y:Int)%(m:Int)))%(m:Int)=
      ((d:Int)*z-y)%(m:Int) := by
    rw [Int.sub_emod _ ((y:Int)%(m:Int)),Int.sub_emod _ (y:Int),prod]
    simp
  rw [Int.sub_emod _ ((d:Int)^2),difference,←Int.sub_emod,trueVal]
  rfl

private theorem zero_test (m x y : Nat) : (x%m=0 ∧ y%m=0) ↔ (x.gcd y)%m=0 := by
  constructor
  · rintro ⟨hx,hy⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy))
  · intro h
    have d := Nat.dvd_of_mod_eq_zero h
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.gcd_dvd_left x y)),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.gcd_dvd_right x y))⟩

private theorem follow (m x y t n : Nat) : let w:=block x y t n
    let v:=st x y (t+n)
    backward m w.reverse (v.1%m) (v.2%m) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have shift : t+(n+1)=(t+n)+1 := by omega
    simp only [block,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      backward,shift,st,Bool.and_eq_true,decide_eq_true_eq] at *
    have back := previous_true m (st x y (t+n)).1 (st x y (t+n)).2
    dsimp only at back
    rw [show t.add n=t+n from rfl,back]
    exact ⟨zero_test _ _ _,ih⟩

theorem passes_of_block (m : Nat) (pos : 0<m) (x y start n : Nat) : passes m (block x y start n)=true := by
  let v:=st x y (start+n)
  exact List.any_eq_true.mpr ⟨v.1%m,List.mem_range.mpr (Nat.mod_lt _ pos),
    List.any_eq_true.mpr ⟨v.2%m,List.mem_range.mpr (Nat.mod_lt _ pos),follow m x y start n⟩⟩

theorem impossible_of_failing (m : Nat) (pos : 0<m) (word : List Nat)
    (fails : passes m word=false) (x y t : Nat) : block x y t word.length≠word := by
  intro matchWord
  have h := passes_of_block m pos x y t word.length
  rw [matchWord,fails] at h
  contradiction

def exampleWord : List Nat := [1,1,5,1,1,1,1,1,1,1,1]

theorem example_fails : passes 3 exampleWord=false := by decide +kernel

theorem example_impossible (x y t : Nat) : block x y t 11≠exampleWord :=
  impossible_of_failing 3 (by decide) exampleWord example_fails x y t

theorem prefix_occurs : block 99935 1729 0 10 = exampleWord.take 10 := by decide +kernel

theorem suffix_occurs : block 258729 415 0 10 = exampleWord.drop 1 := by decide +kernel

private theorem inside_block (x y t n i k : Nat) (within : i+k≤n) :
    ((block x y t n).drop i).take k = block x y (t+i) k := by
  apply List.ext_getElem
  · simp [block];omega
  · intro j h₁ h₂
    simp only [block,List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range]
    rw [Nat.add_assoc]

/-- Every proper contiguous subword, including the empty one, occurs on
a positive orbit. The two maximal proper subwords suffice. -/
theorem proper_subwords_occur (i k : Nat) (fits : i+k≤11) (proper : k<11) :
    ∃ x y t : Nat, 0<x ∧ 0<y ∧ block x y t k=(exampleWord.drop i).take k := by
  by_cases zero : i=0
  · subst i
    refine ⟨99935,1729,0,by decide,by decide,?_⟩
    have h := inside_block 99935 1729 0 10 0 k (by omega)
    rw [prefix_occurs] at h
    simpa [List.take_take,Nat.min_eq_left (by omega : k≤10)] using h.symm
  · refine ⟨258729,415,i-1,by decide,by decide,?_⟩
    have h := inside_block 258729 415 0 10 (i-1) k (by omega)
    rw [suffix_occurs,List.drop_drop,show 1+(i-1)=i by omega,Nat.zero_add] at h
    exact h.symm

end OMA.GcdWordObstruction

#print axioms OMA.GcdWordObstruction.example_impossible
#print axioms OMA.GcdWordObstruction.proper_subwords_occur
