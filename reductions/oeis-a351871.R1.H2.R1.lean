import OMAReductions.R_oeis_a351871_R1

/-!
# Periodic gcds force arithmetic progressions in mixed A351871 orbits

For the shift by a period of the gcds, differences satisfy a homogeneous
integer recurrence. The determinant of successive period translates
contracts at every nonunit gcd, and vanishes. Their coordinate gcd
stabilizes, giving agreement up to sign. Twice the original period thus
gives arithmetic progressions on all residue classes simultaneously.

Source: https://oeis.org/A351871 and Robert Gerbicz's September 2022 conjecture.
-/


namespace OMA.DetShrink

/-- An integer divisible along a tail by an unbounded product must vanish. -/
theorem all_zero (W : Nat → Int) (g : Nat → Nat)
    (positive : ∀ n, 0 < g n)
    (recurrence : ∀ n, W n = -(g n : Int) * W (n+1))
    (often : ∀ n, ∃ m, n ≤ m ∧ 2 ≤ g m) : ∀ n, W n = 0 := by
  have weight (n : Nat) : (W n).natAbs = g n * (W (n+1)).natAbs := by
    have h := congrArg Int.natAbs (recurrence n)
    rw [Int.natAbs_mul, Int.natAbs_neg] at h
    exact h
  have decreases (n : Nat) : (W (n+1)).natAbs ≤ (W n).natAbs := by
    have h := Nat.mul_le_mul_right (W (n+1)).natAbs (positive n)
    simpa only [Nat.one_mul, ← weight] using h
  have tail (n m : Nat) (h : n ≤ m) :
      (W m).natAbs ≤ (W n).natAbs ∧ (W n ≠ 0 → W m ≠ 0) := by
    induction h with
    | refl => exact ⟨Nat.le_refl _, id⟩
    | @step m h ih =>
      refine ⟨Nat.le_trans (decreases m) ih.1, ?_⟩
      intro hn hz
      apply ih.2 hn
      simpa only [hz, Int.mul_zero] using recurrence m
  suffices descent : ∀ b n, (W n).natAbs = b → W n = 0 by
    exact fun n => descent _ n rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro n hn
    apply Classical.byContradiction
    intro bad
    have ⟨m, hm, hg⟩ := often n
    have hpos : 0 < (W (m+1)).natAbs := by
      apply Int.natAbs_pos.mpr
      exact (tail n (m+1) (by omega)).2 bad
    have hmul := Nat.mul_le_mul_right (W (m+1)).natAbs hg
    rw [← weight, Nat.two_mul] at hmul
    have hle := (tail n m hm).1
    have hlt : (W (m+1)).natAbs < b := by omega
    exact (tail n (m+1) (by omega)).2 bad (ih _ hlt _ rfl)

end OMA.DetShrink

namespace OMA.A351871

/-- Collinear integer vectors with equal coordinate gcd agree up to a common sign. -/
theorem same_direction_of_gcd {a b c d : Int}
    (hd : a * d = b * c) (hg : Int.gcd a b = Int.gcd c d) :
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  by_cases hz : Int.gcd a b = 0
  · obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hz
    obtain ⟨hc, he⟩ := Int.gcd_eq_zero_iff.mp (hg ▸ hz)
    exact Or.inl ⟨hc.trans ha.symm, he.trans hb.symm⟩
  have pos : 0 < Int.gcd a b := by omega
  have abs₁ : c.natAbs = a.natAbs := by
    apply Nat.eq_of_mul_eq_mul_right pos
    calc
      c.natAbs * Int.gcd a b = Int.gcd (c * a) (c * b) := (Int.gcd_mul_left ..).symm
      _ = Int.gcd (a * c) (a * d) := by rw [Int.mul_comm c a, Int.mul_comm c b, hd]
      _ = a.natAbs * Int.gcd a b := by rw [Int.gcd_mul_left, ← hg]
  by_cases ha : a = 0
  · have hc : c = 0 := Int.natAbs_eq_zero.mp (by simpa [ha] using abs₁)
    subst a; subst c
    have hb : d.natAbs = b.natAbs := by simpa using hg.symm
    rcases Int.natAbs_eq_natAbs_iff.mp hb with e | e
    · exact Or.inl ⟨rfl, e⟩
    · exact Or.inr ⟨rfl, e⟩
  rcases Int.natAbs_eq_natAbs_iff.mp abs₁ with hc | hc
  · exact Or.inl ⟨hc, Int.eq_of_mul_eq_mul_left ha (hd.trans (by rw [hc, Int.mul_comm b a]))⟩
  · exact Or.inr ⟨hc, Int.eq_of_mul_eq_mul_left ha
      (hd.trans (by rw [hc, Int.mul_neg, Int.mul_comm b a, Int.mul_neg]))⟩

/-- The later coordinate gcd divides the earlier one at every signed recurrence step. -/
theorem difference_gcd_dvd {a b c g : Int} (h : a = g * c - b) :
    Int.gcd b c ∣ Int.gcd a b := by
  apply Int.dvd_gcd
  · rw [h]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right b c))
      (Int.gcd_dvd_left b c)
  · exact Int.gcd_dvd_left b c

end OMA.A351871
namespace OMA.R_oeis_a351871_R1_H2_R1
open OMA.S_oeis_a351871

private theorem step (x y n : Nat) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    a (n+2) = g + (a n+a (n+1))/g := rfl

private theorem multiplied (x y n : Nat) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    g*a (n+2) = g*g+a n+a (n+1) := by
  dsimp only
  rw [step x y n, Nat.mul_add]
  have hd := Nat.dvd_add (Nat.gcd_dvd_left (term x y n) (term x y (n+1)))
    (Nat.gcd_dvd_right (term x y n) (term x y (n+1)))
  have h := Nat.div_mul_cancel hd
  grind

private theorem term_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    0 < term x y n ∧ 0 < term x y (n+1) := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [step]
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem mixed_parity {x y : Nat} (mixed : ¬(Odd x ∧ Odd y)) (n : Nat) :
    term x y n % 2 = 0 ∨ term x y (n+1) % 2 = 0 := by
  induction n with
  | zero =>
    change x%2=0 ∨ y%2=0
    by_cases hx : x%2=0
    · exact Or.inl hx
    by_cases hy : y%2=0
    · exact Or.inr hy
    exact False.elim (mixed ⟨⟨x/2, by omega⟩,⟨y/2, by omega⟩⟩)
  | succ n ih =>
    let a := term x y n
    let b := term x y (n+1)
    let c := term x y (n+2)
    let g := a.gcd b
    change b%2=0 ∨ c%2=0
    change a%2=0 ∨ b%2=0 at ih
    by_cases h : b%2=0
    · exact Or.inl h
    have ha : a%2=0 := ih.resolve_right h
    have hg : g%2=1 := by
      obtain ⟨l,hl⟩ := Nat.gcd_dvd_right a b
      change b=g*l at hl
      have hmod := congrArg (fun t : Nat => t%2) hl
      rw [Nat.mul_mod] at hmod
      by_cases z : g%2=0
      · simp [z] at hmod
        contradiction
      · omega
    have he : g*c = g*g+a+b := multiplied x y n
    have hmod := congrArg (fun t : Nat => t%2) he
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (g*g), Nat.mul_mod g g, hg, ha] at hmod
    simp at hmod
    exact Or.inr (by omega)

private theorem mixed_often {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (mixed : ¬(Odd x ∧ Odd y)) (n : Nat) :
    ∃ m ≥ n, 2 ≤ (term x y m).gcd (term x y (m+1)) := by
  let a := term x y
  have no : ∀ j, (a j).gcd (a (j+1))=1 → a (j+2)=1+a j+a (j+1) := by
    intro j hj
    have h := step x y j
    change a (j+2) = (a j).gcd (a (j+1)) + (a j+a (j+1))/(a j).gcd (a (j+1)) at h
    simpa [hj, Nat.add_assoc] using h
  have both (j : Nat) (h : a j%2=0 ∧ a (j+1)%2=0) :
      2 ≤ (a j).gcd (a (j+1)) := by
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (term_pos hx hy j).1) hdiv
  apply Classical.byContradiction
  intro h
  have one (j : Nat) (hj : n ≤ j) : (a j).gcd (a (j+1))=1 := by
    have u : ¬2 ≤ (a j).gcd (a (j+1)) := fun hh => h ⟨j,hj,hh⟩
    have v := Nat.gcd_pos_of_pos_left (a (j+1)) (term_pos hx hy j).1
    change 0 < (a j).gcd (a (j+1)) at v
    omega
  have h0 := no n (one _ (by omega))
  have h1 := no (n+1) (one _ (by omega))
  have m := mixed_parity mixed n
  change a n%2=0 ∨ a (n+1)%2=0 at m
  have nn (j : Nat) (hj : n ≤ j) : ¬(a j%2=0 ∧ a (j+1)%2=0) :=
    fun e => by have := both j e; have := one j hj; omega
  have q0 := nn n (by omega)
  have q1 := nn (n+1) (by omega)
  have q2 := nn (n+2) (by omega)
  change a (n+3)=1+a (n+1)+a (n+2) at h1
  change ¬(a (n+1)%2=0 ∧ a (n+2)%2=0) at q1
  change ¬(a (n+2)%2=0 ∧ a (n+3)%2=0) at q2
  rcases m with ea | eb
  · by_cases eb : a (n+1)%2=0
    · exact q0 ⟨ea,eb⟩
    · apply q2
      omega
  · apply q1
    omega

/-- Two translates of an integer solution of the difference recurrence have zero
determinant if nonunit coefficients recur. After the coordinate gcd stabilizes,
the translates differ by a single sign. -/
private theorem periodic_displacement (d : Nat → Int) (g : Nat → Nat) (P : Nat)
    (pos : ∀ n, 0 < g n) (per : ∀ n, g (n+P)=g n)
    (rec : ∀ n, (g n : Int)*d (n+2)=d n+d (n+1))
    (often : ∀ n, ∃ m ≥ n, 2 ≤ g m) :
    ∃ N, ∀ n ≥ N, d (n+P+P) = d n := by
  let w := fun n => d n * d (n+P+1) - d (n+1)*d (n+P)
  have det (n : Nat) : w n = -(g n : Int)*w (n+1) := by
    have v := rec n
    have v' := rec (n+P)
    rw [per] at v'
    dsimp only [w]
    rw [show n+1+P=n+P+1 by omega]
    grind
  have zero := OMA.DetShrink.all_zero w g pos det often
  let c := fun n => Int.gcd (d n) (d (n+1))
  have dec (n : Nat) : c (n+1) ≤ c n := by
    have div : c (n+1) ∣ c n := OMA.A351871.difference_gcd_dvd (g := (g n : Int)) (by
      change d n = (g n : Int)*d (n+2)-d (n+1)
      have h := rec n
      omega)
    by_cases h : c n=0
    · obtain ⟨u,v⟩ := Int.gcd_eq_zero_iff.mp h
      have k := rec n
      rw [u,v,Int.zero_add] at k
      have z := (Int.mul_eq_zero.mp k).resolve_left (by have := pos n; omega)
      change Int.gcd (d (n+1)) (d (n+2)) ≤ _
      simp [z,v]
    · exact Nat.le_of_dvd (by omega) div
  have low (i m : Nat) (h : i ≤ m) : c m ≤ c i := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih => exact Nat.le_trans (dec m) ih
  have minimum (b : Nat) : ∀ i, c i=b → ∃ j, ∀ m, c j ≤ c m := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro i hi
      by_cases h : ∃ m, c m < b
      · obtain ⟨m,hm⟩ := h
        exact ih _ hm m rfl
      · exact ⟨i,fun m => by have hh : ¬c m < b := fun e => h ⟨m,e⟩; omega⟩
  obtain ⟨N,min⟩ := minimum _ 0 rfl
  have same : c N = c (N+P) := Nat.le_antisymm (min _) (low _ _ (by omega))
  have aligned := OMA.A351871.same_direction_of_gcd (show d N * d (N+P+1)=d (N+1)*d (N+P) by
    have z := zero N; dsimp only [w] at z; omega) same
  have signed : ∃ s : Int, s*s=1 ∧ d (N+P)=s*d N ∧ d (N+P+1)=s*d (N+1) := by
    rcases aligned with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨1,by decide,by simpa using l,by simpa using r⟩
    · exact ⟨-1,by decide,by simpa using l,by simpa using r⟩
  obtain ⟨s,sq,l,r⟩ := signed
  have signs (j : Nat) (hj : N ≤ j) : d (j+P)=s*d j ∧ d (j+P+1)=s*d (j+1) := by
    induction hj with
    | refl => exact ⟨l,r⟩
    | @step j _ ih =>
      rw [show j+1+P=j+P+1 by omega]
      refine ⟨ih.2,?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (g j : Int)≠0 by have := pos j; omega)
      have main := rec (j+P)
      rw [per,ih.1,ih.2] at main
      have other := rec j
      grind
  exact ⟨N,fun n hn => by
    rw [(signs (n+P) (by omega)).1,(signs n hn).1,←Int.mul_assoc,sq,Int.one_mul]⟩

/-- If consecutive gcds repeat with period P on a mixed-start tail, the terms
on each residue class modulo 2P eventually form an arithmetic progression. -/
theorem periodic_gcd_affine {x y K P : Nat} (hx : 0 < x) (hy : 0 < y)
    (mixed : ¬(Odd x ∧ Odd y))
    (repeats : ∀ n ≥ K, (term x y (n+P)).gcd (term x y (n+P+1)) =
      (term x y n).gcd (term x y (n+1))) :
    ∃ N, ∀ n ≥ N, term x y (n+2*P+2*P) + term x y n = 2*term x y (n+2*P) := by
  let a := fun i => term x y (K+i)
  let g := fun i => (a i).gcd (a (i+1))
  let d := fun i => (a (i+P) : Int) - a i
  have pos (i : Nat) : 0 < g i := Nat.gcd_pos_of_pos_left _ (term_pos hx hy (K+i)).1
  have per (i : Nat) : g (i+P) = g i := by
    dsimp [g,a]
    simpa only [Nat.add_assoc] using repeats (K+i) (by omega)
  have hits (i : Nat) : ∃ j ≥ i, 2 ≤ g j := by
    obtain ⟨m,hm,hh⟩ := mixed_often hx hy mixed (K+i)
    refine ⟨m-K,by omega,?_⟩
    dsimp [g,a]
    simpa only [←Nat.add_assoc,show K+(m-K)=m by omega] using hh
  have eqn (i : Nat) : (g i : Int)*a (i+2) =
      (g i : Int)*g i + a i+a (i+1) := by
    have he := congrArg (fun k : Nat => (k : Int)) (multiplied x y (K+i))
    dsimp only [a,g]
    simpa only [Int.natCast_add,Int.natCast_mul,Nat.add_assoc,Int.add_assoc] using he
  have lin (i : Nat) : (g i : Int)*d (i+2)=d i+d (i+1) := by
    have e := eqn i
    have ep := eqn (i+P)
    rw [per] at ep
    dsimp only [d]
    rw [show i+2+P=i+P+2 by omega,show i+1+P=i+P+1 by omega]
    grind
  obtain ⟨N,periodic⟩ := periodic_displacement d g P pos per lin hits
  refine ⟨K+N,?_⟩
  intro n hn
  let i := n-K
  have hi : N ≤ i := by dsimp [i]; omega
  have u := periodic i hi
  have v := periodic (i+P) (by omega)
  dsimp only [d] at u v
  have aff : a (i+P+P+P+P) + a i = 2*a (i+P+P) := by omega
  dsimp only [a] at aff
  have ki : K+i=n := by dsimp [i]; omega
  simpa only [Nat.two_mul,←Nat.add_assoc,ki] using aff

/-- The sequence of consecutive gcds on every mixed positive orbit eventually repeats. -/
def H1 : Prop := ∀ x y : Nat, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) →
  ∃ K P : Nat, 0 < P ∧ ∀ n ≥ K,
    (term x y (n+P)).gcd (term x y (n+P+1)) = (term x y n).gcd (term x y (n+1))

/-- Among the arithmetic progressions in any affine tail of a mixed positive
orbit, at least one has zero common difference. -/
def H2 : Prop := ∀ x y K Q : Nat, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) → 0 < Q →
  (∀ n ≥ K, term x y (n+Q+Q)+term x y n = 2*term x y (n+Q)) →
  ∃ j ≥ K, term x y (j+Q)=term x y j

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H2 := by
  intro periods flat x y hx hy mixed
  obtain ⟨K,P,hP,rep⟩ := periods x y hx hy mixed
  obtain ⟨N,aff⟩ := periodic_gcd_affine hx hy mixed rep
  let Q := 2*P
  have hQ : 0 < Q := by dsimp [Q]; omega
  obtain ⟨j,hj,zero⟩ := flat x y N Q hx hy mixed hQ aff
  have values (t : Nat) : term x y (j+t*Q)=term x y j ∧
      term x y (j+t*Q+Q)=term x y j := by
    induction t with
    | zero => simpa using zero
    | succ t ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      have e := aff (j+t*Q) (by omega)
      change term x y (j+t*Q+Q+Q)+term x y (j+t*Q) = 2*term x y (j+t*Q+Q) at e
      exact ⟨ih.2, by omega⟩
  refine ⟨term x y j,fun t => ⟨j+t*Q,?_,Nat.le_of_eq (values t).1⟩⟩
  have := Nat.mul_le_mul_left t hQ
  omega

end OMA.R_oeis_a351871_R1_H2_R1
