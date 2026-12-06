import Lean

/-!
# A finite-sieve obstruction for Prime Nim

For any fixed finite set of trial divisors, arbitrarily large even piles
defeat every certificate that uses a legal twin-prime pair and those trial
divisors to exclude all five observed even losing seeds. The main theorem is
`OMA.PrimeNimWheel.no_fixed_twin_sieve`. The game-theoretic implication is
`wins_of_twin`, and `obstruction_seeds_lose` verifies the two required seeds.
This file imports only the standard library bundled with Lean 4.33.1.

Problem source: https://mathoverflow.net/questions/222250
Sequence and the five-even-position conjecture: https://oeis.org/A025043
-/

namespace OMA.PrimeNimWheel.Arithmetic

/-- The elementary divisor characterization of primality. -/
def Atomic (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem atomic_coprime {p x : Nat} (hp : Atomic p) (h : ¬ p ∣ x) : p.Coprime x := by
  rcases hp.2 (p.gcd x) (Nat.gcd_dvd_left _ _) with e|e
  · exact e
  · exact False.elim (h (e ▸ Nat.gcd_dvd_right p x))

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

end OMA.PrimeNimWheel.Arithmetic

namespace OMA.PrimeNimWheel
open OMA.PrimeNimWheel.Arithmetic

private theorem atomic_fin (p : Nat) (hp : 1 < p)
    (trial : ∀ i : Fin (p+1), i.val ∣ p → i.val = 1 ∨ i.val = p) : Atomic p :=
  ⟨hp,fun d hd => trial ⟨d,by have := Nat.le_of_dvd (by omega) hd; omega⟩ hd⟩

private theorem atom2 : Atomic 2 := atomic_fin 2 (by decide) (by decide)
private theorem atom13 : Atomic 13 := atomic_fin 13 (by decide) (by decide)
private theorem atom37 : Atomic 37 := atomic_fin 37 (by decide) (by decide)

/-- Losing positions under the normal-play subtract-a-prime rule. -/
def PrimeNimRule (P : Nat → Prop) : Prop :=
  ∀ n, P n ↔ ∀ p ≤ n, Atomic p → ¬ P (n-p)

def fiveSeeds (e : Nat) : Prop := e=0 ∨ e=10 ∨ e=34 ∨ e=100 ∨ e=310

private abbrev boundedPrime (k : Nat) := 1<k ∧
  ∀ d : Fin (k+1), d.val∣k → d.val=1 ∨ d.val=k

private theorem prime_test (k : Nat) : Atomic k ↔ boundedPrime k :=
  ⟨fun h => ⟨h.1,fun d hd => h.2 d.val hd⟩,fun h => atomic_fin k h.1 h.2⟩

private abbrev opening (e : Nat) := e=0 ∨ e=1 ∨ e=9 ∨ e=10 ∨ e=25 ∨ e=34

private theorem opening_table : ∀ i : Fin 35, opening i ↔
    ∀ q : Fin (i.val+1), boundedPrime q → ¬ opening (i.val-q.val) := by decide

theorem opening_positions (P : Nat → Prop) (rule : PrimeNimRule P) :
    ∀ n ≤ 34, P n ↔ opening n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have tab : opening n ↔ ∀ q : Fin (n+1), boundedPrime q → ¬opening (n-q.val) :=
      opening_table ⟨n,by omega⟩
    rw [rule n,tab]
    constructor
    · intro h q qp
      have pp := (prime_test q).mpr qp
      have := pp.1
      have bound := q.isLt
      exact fun hx => h q (by omega) pp ((ih (n-q) (by omega) (by omega)).mpr hx)
    · intro h q bound qp
      have := qp.1
      exact fun hx => h ⟨q,by omega⟩ ((prime_test q).mp qp)
        ((ih (n-q) (by omega) (by omega)).mp hx)

theorem obstruction_seeds_lose (P : Nat → Prop) (rule : PrimeNimRule P) : P 0 ∧ P 34 :=
  ⟨(opening_positions P rule 0 (by decide)).mpr (by decide),
   (opening_positions P rule 34 (by decide)).mpr (by decide)⟩

private theorem prime_eq {p q : Nat} (hp : Atomic p) (hq : Atomic q) (dvd : p ∣ q) :
    p = q := (hq.2 _ dvd).resolve_left (by have := hp.1; omega)

private theorem no_three {p : Nat} (big : 3<p) (a : Atomic p)
    (b : Atomic (p+2)) (c : Atomic (p+4)) : False := by
  have avoid (k : Nat) (hk : 3<k) (h : Atomic k) : ¬3∣k := by
    intro d
    rcases h.2 3 d with z|z <;> omega
  have h₁ := avoid p big a
  have h₂ := avoid (p+2) (by omega) b
  have h₃ := avoid (p+4) (by omega) c
  omega

private def minusTwo (p : Nat) : Prop := p=37 ∨ (3<p ∧ Atomic (p+2))

/-- If the earlier even losses are among the five observed seeds, a legal
twin-prime pair certifies a win whenever all five differences avoid primes. -/
theorem wins_of_twin (P : Nat → Prop) (rule : PrimeNimRule P) {N p : Nat}
    (even : 2∣N) (hp : Atomic p) (ht : Atomic (p+2)) (legal : p+2≤N)
    (earlier : ∀ e<N, 2∣e → P e → fiveSeeds e)
    (unblocked : ∀ e, fiveSeeds e → e≤N-p → ¬Atomic (N-p-e)) : ¬P N := by
  intro loss
  have noP := (rule N).mp loss
  have first := noP p (by omega) hp
  have second := noP (p+2) legal ht
  apply first
  apply (rule (N-p)).mpr
  intro q le qp prev
  by_cases eq : q=2
  · subst q
    exact second (by rwa [show N-(p+2)=N-p-2 by omega])
  · have pOdd : ¬2 ∣ p := by
      intro d
      rcases hp.2 2 d with hz|hz
      · omega
      · have h4 : 2∣p+2 := by omega
        rcases ht.2 2 h4 with hz|hz <;> omega
    have qOdd : ¬2∣q := by intro d; rcases qp.2 2 d with hz|hz <;> omega
    have := hp.1
    have pp := earlier (N-p-q) (by omega) (by omega) prev
    have small := unblocked (N-p-q) pp (by omega)
    exact small (by rwa [show N-p-(N-p-q)=q by omega])

/-- For every finite sieve bound, arbitrarily large even positions defeat
every twin-prime compositeness certificate based on that sieve. One of the
two confirmed losing seeds 0 and 34 always escapes all the trial divisors. -/
theorem twin_wheel_obstruction (cutoff lower : Nat) :
    ∃ N : Nat, lower ≤ N ∧ 2 ∣ N ∧
      ∀ p : Nat, Atomic p → Atomic (p+2) →
        ∃ e : Nat, (e=0 ∨ (p=3 ∧ e=34)) ∧
          ∀ q : Nat, Atomic q → q ≤ cutoff → ¬ (q : Int) ∣ (N : Int)-p-e := by
  classical
  let c (q : Nat) : Int := if minusTwo q then -2 else 0
  obtain ⟨N,big,res⟩ := crt_above (max 2 cutoff) c lower
  have two := res 2 atom2 (Nat.le_max_left ..)
  have htwo : ¬minusTwo 2 := by simp [minusTwo]
  have even : 2 ∣ N := Int.ofNat_dvd.mp (by simpa [c,htwo] using two)
  refine ⟨N,big,even,?_⟩
  intro p hp ht
  by_cases small : p=3
  · subst p
    refine ⟨34,Or.inr ⟨rfl,rfl⟩,?_⟩
    intro q hq bound bad
    have z := res q hq (Nat.le_trans bound (Nat.le_max_right ..))
    by_cases h : minusTwo q
    · have ok : (q : Int) ∣ (N : Int)+2 := by simpa [c,h] using z
      have diff := Int.dvd_sub ok bad
      have dq : q ∣ 39 := Int.ofNat_dvd.mp (by
        rwa [show (N : Int)+2-((N:Int)-((3:Nat):Int)-((34:Nat):Int)) = 39 by omega] at diff)
      have ds : q ∣ 3 ∨ q ∣ 13 := hq.dvd_mul (show q ∣ 3*13 from dq)
      rcases ds with d|d
      · have eq := prime_eq hq (atomic_fin 3 (by decide) (by decide)) d
        subst q; simp [minusTwo] at h
      · have eq := prime_eq hq atom13 d
        subst q
        have no15 : ¬Atomic 15 := by intro hh; have := hh.2 3 (by decide); omega
        simp [minusTwo,no15] at h
    · have ok : (q : Int) ∣ (N : Int) := by simpa [c,h] using z
      have diff := Int.dvd_sub ok bad
      have dq : q ∣ 37 := Int.ofNat_dvd.mp (by
        rwa [show (N : Int)-((N:Int)-((3:Nat):Int)-((34:Nat):Int)) = 37 by omega] at diff)
      have eq := prime_eq hq atom37 dq
      exact h (Or.inl eq)
  · have gt : 3<p := by
      have := hp.1
      apply Classical.byContradiction
      intro hn
      have eq : p=2 := by omega
      subst p
      have := ht.2 2 (by decide)
      omega
    refine ⟨0,Or.inl rfl,?_⟩
    intro q hq bound bad
    have z := res q hq (Nat.le_trans bound (Nat.le_max_right ..))
    by_cases h : minusTwo q
    · have ok : (q : Int) ∣ (N : Int)+2 := by simpa [c,h] using z
      have diff := Int.dvd_sub ok bad
      have dq : q ∣ p+2 := Int.ofNat_dvd.mp (by
        rwa [show (N : Int)+2-((N:Int)-p-((0:Nat):Int)) = ((p+2:Nat):Int) by omega] at diff)
      have eq := prime_eq hq ht dq
      subst q
      rcases h with hf|⟨_,hnxt⟩
      · have ps : p=35 := by omega
        subst p
        have := hp.2 5 (by decide)
        omega
      · exact no_three gt hp ht hnxt
    · have ok : (q : Int) ∣ (N : Int) := by simpa [c,h] using z
      have diff := Int.dvd_sub ok bad
      have dq : q ∣ p := Int.ofNat_dvd.mp (by
        rwa [show (N : Int)-((N:Int)-p-((0:Nat):Int)) = (p:Int) by omega] at diff)
      have eq := prime_eq hq hp dq
      subst q
      exact h (Or.inr ⟨gt,ht⟩)

/-- Even when the chosen pair may depend on N, no fixed trial-division
cutoff supplies a twin-pair certificate at every large even position. -/
theorem no_fixed_twin_sieve (cutoff lower : Nat) :
    ∃ N : Nat, lower ≤ N ∧ 2 ∣ N ∧
      ¬ ∃ p : Nat, Atomic p ∧ Atomic (p+2) ∧ p+2 ≤ N ∧
        ∀ e : Nat, fiveSeeds e → 1 < N-p-e →
          ∃ q : Nat, Atomic q ∧ q ≤ cutoff ∧ q ∣ N-p-e := by
  obtain ⟨N,size,ev,avoid⟩ := twin_wheel_obstruction cutoff (max 40 lower)
  refine ⟨N,Nat.le_trans (Nat.le_max_right ..) size,ev,?_⟩
  rintro ⟨p,hp,ht,legal,cert⟩
  obtain ⟨e,he,escapes⟩ := avoid p hp ht
  have bound := Nat.le_trans (Nat.le_max_left ..) size
  have hseed : fiveSeeds e := by rcases he with h|⟨_,h⟩ <;> simp [fiveSeeds,h]
  have large : 1 < N-p-e := by rcases he with h|⟨h₁,h₂⟩ <;> omega
  obtain ⟨q,hq,small,dvd⟩ := cert e hseed large
  apply escapes q hq small
  have lifted := Int.ofNat_dvd.mpr dvd
  rwa [show ((N-p-e : Nat):Int) = (N:Int)-p-e by omega] at lifted

end OMA.PrimeNimWheel
