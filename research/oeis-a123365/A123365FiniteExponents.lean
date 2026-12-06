import Lean

/-!
# Finite exponents for the mixed three-prime case of OEIS A123365

For two positive exponents on distinct odd primes q < r congruent to 2
modulo 3, and a split prime p, the proposed cube-count equality forces the
exponent pair to belong to an explicit list of 44 pairs and forces q ≥ 107.
The final theorem is `OMA.CubeGap.finite_exponents`. It allows composite
bases satisfying the same coprimality and congruence restrictions.

John W. Layman posed A123365. Andrew Howroyd recorded the local count on
A046530; see also Finch and Sebah, “Squares and Cubes Modulo n”.
@sturdy4days formally established the three-step recurrence for the actual
count of cubes in ZMod, and @samyycX gave the two-prime size inequality.
@LDJAI and @PianothShaveck studied prime-power congruences in this branch.
The integer-gap argument and finite certificate were developed for
https://github.com/lefttosolve2/open-math-agents/pull/217275.
This standalone core file starts from the explicit recurrence itself.
-/
namespace OMA.CubeGap

/-- A digit below the base cannot alter the quotient. -/
private theorem coefficient_eq {a b n x y : Nat} (hx : x<n) (hy : y<n)
    (h : a*n+x=b*n+y) : a=b := by
  cases Nat.lt_trichotomy a b with
  | inl ha =>
    have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at hle; omega
  | inr hb =>
    rcases hb with hb|hb
    · exact hb
    · have hle := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at hle; omega

/-- The error from one finite prime power bounds that power if the
limiting two coefficients disagree. -/
private theorem freeze {u v m x y b : Nat} (h : u*m+x=v*m+y)
    (unequal : u≠v) (hx : x≤b) (hy : y≤b) : m≤b := by
  by_cases done : m≤b
  · exact done
  · exact (unequal (coefficient_eq (by omega) (by omega) h)).elim

private theorem cost_small {p q r : Nat} (hq : 5≤q) (hr : r≤(2*q-1)*(q-1))
    (hp : p+2≤2*q) : 5*(p+2)*q^2*r^2 < q^9 := by
  by_cases h7 : 7≤q
  · have rb : r≤2*q^2 := by
      have h := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le q 1)
      calc r ≤ (2*q-1)*(q-1) := hr
           _ ≤ (2*q)*q := h
           _ = 2*q^2 := by grind
    have sq := Nat.pow_le_pow_left rb 2
    have h := Nat.mul_le_mul hp sq
    have hh := Nat.mul_le_mul_left (5*q^2) h
    have base : 40<q^2 := by
      have hsq := Nat.pow_le_pow_left h7 2
      omega
    have lt := Nat.mul_lt_mul_of_pos_right base (Nat.pow_pos (n:=7) (by omega : 0<q))
    calc 5*(p+2)*q^2*r^2 ≤ (5*q^2)*((2*q)*(2*q^2)^2) := by grind +ring
         _ = 40*q^7 := by grind +ring
         _ < q^2*q^7 := lt
         _ = q^9 := by grind +ring
  · have small : q=5 ∨ q=6 := by omega
    rcases small with rfl|rfl
    · have rr : r ≤ 36 := by omega
      have hsq := Nat.pow_le_pow_left rr 2
      have h := Nat.mul_le_mul hp hsq
      grind +ring
    · have rr : r ≤ 55 := by omega
      have hsq := Nat.pow_le_pow_left rr 2
      have h := Nat.mul_le_mul hp hsq
      grind +ring

/-- If both powers are large the remainders fit in a single base-NM
digit. Distinct limiting coefficients then exclude equality. -/
theorem small_exponent (p q r e f C D E F : Nat) (hq : 5≤q) (ord : q≤r)
    (hr : r≤(2*q-1)*(q-1)) (hp : p+2≤2*q)
    (he : E≤2*q^2) (hf : F≤2*r^2)
    (eqC : (q^2+q+1)*C=q^2*q^e+E)
    (eqD : (r^2+r+1)*D=r^2*r^f+F)
    (main : (p+2)*C*D=p*q^e*r^f+2)
    (gap : (p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1)) : e≤8 ∨ f≤8 := by
  by_cases ee : e≤8
  · exact Or.inl ee
  right
  by_cases ff : f≤8
  · exact ff
  exfalso
  let n := q^e
  let m := r^f
  let K := (p+2)*q^2*r^2
  let leftDigit := (p+2)*(q^2*n*F+r^2*m*E+E*F)
  let rightDigit := 2*(q^2+q+1)*(r^2+r+1)
  have qpos : 0<q := by omega
  have rpos : 0<r := by omega
  have nlo : q^9≤n := Nat.pow_le_pow_right qpos (by omega)
  have mlo : q^9≤m := Nat.le_trans (Nat.pow_le_pow_left ord 9) (Nat.pow_le_pow_right rpos (by omega))
  have nfour : 4≤n := by
    have h := Nat.pow_le_pow_left hq 9
    omega
  have mfour : 4≤m := by
    have h := Nat.pow_le_pow_left hq 9
    omega
  have cost : 5*K<q^9 := by
    have h := cost_small hq hr hp
    dsimp [K]; grind +ring
  have le₁ := Nat.mul_le_mul_left (q^2*n) hf
  have le₂ := Nat.mul_le_mul_left (r^2*m) he
  have le₃ := Nat.mul_le_mul he hf
  have sum : q^2*n*F+r^2*m*E+E*F ≤ q^2*r^2*(2*n+2*m+4) := by grind +ring
  have le := Nat.mul_le_mul_left (p+2) sum
  have digit : leftDigit ≤ K*(2*n+2*m+4) := by dsimp [leftDigit,K]; grind +ring
  have lsmall : leftDigit < n*m := by
    rcases Nat.le_total n m with h|h
    · have h' := Nat.mul_le_mul_left K (show 2*n+2*m+4≤5*m by omega)
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le cost nlo) (by omega : 0<m)
      grind +ring
    · have h' := Nat.mul_le_mul_left K (show 2*n+2*m+4≤5*n by omega)
      have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le cost mlo) (by omega : 0<n)
      grind +ring
  have cap (t : Nat) (ht : 2≤t) : t^2+t+1≤2*t^2 := by
    have h := Nat.mul_le_mul_right t ht
    grind +ring
  have rd := Nat.mul_le_mul (cap q (by omega)) (cap r (by omega))
  have kge := Nat.mul_le_mul_right (q^2*r^2) (show 8≤5*(p+2) by omega)
  have rn : rightDigit ≤ 5*K := by dsimp [rightDigit,K]; grind +ring
  have rsmall : rightDigit < n*m := by
    have h := Nat.le_mul_of_pos_right n (by omega : 0<m)
    omega
  have heq := congrArg (fun c : Nat => (q^2+q+1)*(r^2+r+1)*c) main
  have eqn : K*(n*m)+leftDigit = (p*(q^2+q+1)*(r^2+r+1))*(n*m)+rightDigit := by
    dsimp [K,n,m,leftDigit,rightDigit] at *
    grind +ring
  exact gap (coefficient_eq lsmall rsmall eqn)

end OMA.CubeGap

namespace OMA.CubeGap

private theorem one_frozen (p t n m C D F : Nat) (ht : 2≤t) (nn : 0<n)
    (hc : C≤n) (hf : F≤2*t^2) (eqD : (t^2+t+1)*D=t^2*m+F)
    (main : (p+2)*C*D=p*n*m+2) (gap : (p+2)*C*t^2≠p*n*(t^2+t+1)) :
    m ≤ 2*(p+2)*n*t^2 := by
  have heq := congrArg (fun x => (t^2+t+1)*x) main
  have eqn : ((p+2)*C*t^2)*m + (p+2)*C*F =
      (p*n*(t^2+t+1))*m + 2*(t^2+t+1) := by grind +ring
  have le := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul hc hf)
  have cap : t^2+t+1≤2*t^2 := by
    have := Nat.mul_le_mul_right t ht
    grind +ring
  have npos := Nat.le_mul_of_pos_right (p+2) nn
  have cap' := Nat.mul_le_mul_right (2*t^2) (show 2≤(p+2)*n by omega)
  exact freeze eqn gap (by grind +ring) (by grind +ring)

/-- Only finitely many exponent pairs remain: the exponent on the smaller
prime is at most 24 and that on the larger prime is at most 11. -/
theorem bounded_exponents (p q r e f C D E F : Nat) (hq : 5≤q) (ord : q≤r)
    (hr : r≤(2*q-1)*(q-1)) (hp : p+2≤2*q) (hc : C≤q^e) (hd : D≤r^f)
    (he : E≤2*q^2) (hf : F≤2*r^2)
    (eqC : (q^2+q+1)*C=q^2*q^e+E)
    (eqD : (r^2+r+1)*D=r^2*r^f+F)
    (main : (p+2)*C*D=p*q^e*r^f+2)
    (gap : (p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1))
    (gapQ : (p+2)*D*q^2≠p*r^f*(q^2+q+1))
    (gapR : (p+2)*C*r^2≠p*q^e*(r^2+r+1)) :
    e≤24 ∧ f≤11 ∧ (e≤8 ∨ f≤8) := by
  have qp : 0<q := by omega
  have rp : 0<r := by omega
  have small := small_exponent p q r e f C D E F hq ord hr hp he hf eqC eqD main gap
  have leR := one_frozen p r (q^e) (r^f) C D F (by omega) (Nat.pow_pos qp) hc hf eqD main gapR
  have leQ := one_frozen p q (r^f) (q^e) D C E (by omega) (Nat.pow_pos rp) hd he eqC (by grind +ring) gapQ
  have squeeze {a i j : Nat} (ha : 1<a) (h : a^i≤a^j) : i≤j := by
    by_cases hi : i≤j
    · exact hi
    · have := Nat.pow_lt_pow_right ha (show j<i by omega)
      omega
  suffices e≤24 ∧ f≤11 from ⟨this.1,this.2,small⟩
  rcases small with s|s
  · have qs := Nat.pow_le_pow_right qp s
    have rs := Nat.pow_le_pow_left ord 8
    have maxN := Nat.le_trans qs rs
    have hpR : p+2≤2*r := by omega
    have b := Nat.mul_le_mul_right (2*r^2) (Nat.mul_le_mul hpR maxN)
    have a := Nat.mul_lt_mul_of_pos_right (by omega : 4<r) (Nat.pow_pos (n:=11) rp)
    have bound : r^f < r^12 := by grind +ring
    exact ⟨by omega,by have := (Nat.pow_lt_pow_iff_right (by omega : 1<r)).mp bound;omega⟩
  · have sq : r^2 ≤ q^5 := by
      have rbound : r≤2*q^2 := by
        have h := Nat.mul_le_mul (Nat.sub_le (2*q) 1) (Nat.sub_le q 1)
        grind +ring
      have h := Nat.pow_le_pow_left rbound 2
      have hh := Nat.mul_le_mul_right (q^4) (show 4≤q by omega)
      grind +ring
    have eighth := Nat.pow_le_pow_left sq 4
    have maxN : r^f≤q^20 := by
      have h := Nat.pow_le_pow_right rp s
      grind +ring
    have b := Nat.mul_le_mul_right (2*q^2) (Nat.mul_le_mul hp maxN)
    have a := Nat.mul_le_mul_right (q^23) (show 4≤q by omega)
    have bound : q^e ≤ q^24 := by grind +ring
    exact ⟨squeeze (by omega) bound,by omega⟩

end OMA.CubeGap

namespace OMA.CubeGap

/-- The difference from the limiting coefficient is periodic in the exponent;
its value in each of the three residue classes follows from the first three
cube counts. -/
theorem power_error (q : Nat) (hq : 2≤q) (c : Nat → Nat)
    (zero : c 0=1) (one : c 1=q) (two : c 2=q^2-q+1)
    (rec : ∀ i, c (i+3)=q^(i+2)*(q-1)+c i) (e : Nat) :
    ∃ E, E≤2*q^2 ∧ (q^2+q+1)*c e=q^2*q^e+E := by
  have pred : q-1+1=q := by omega
  have sq : 2*q≤q^2 := by have := Nat.mul_le_mul_right q hq; grind +ring
  have sub : q^2-q+q=q^2 := by omega
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => exact ⟨q+1,by omega,by rw [zero]; grind +ring⟩
    | 1 => exact ⟨q^2+q,by omega,by rw [one]; grind +ring⟩
    | 2 => exact ⟨q^2+1,by omega,by rw [two]; grind +ring⟩
    | i+3 =>
      obtain ⟨E,le,eqn⟩ := ih i (by omega)
      refine ⟨E,le,?_⟩
      rw [rec,Nat.pow_add,Nat.pow_add]
      grind +ring

/-- The two-unit-count bound of @samyycX: if q,r are the two nonsplit
primes and the target equality holds, the larger prime is bounded in
terms of the smaller. -/
theorem ordered_bound (p q r x y C D : Nat) (hq : 2≤q) (hr : 2≤r)
    (hx : 0<x) (_hy : 0<y) (pd : p+3≤2*q)
    (lowC : (q-1)*x+1≤C) (lowD : (r-1)*y+1≤D)
    (main : (p+2)*C*D=p*(q*x)*(r*y)+2) : r≤(2*q-1)*(q-1) := by
  cases q with
  | zero => omega
  | succ q =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [Nat.succ_sub_one] at lowC lowD ⊢
      have bound := Nat.mul_le_mul_left (p+2) (Nat.mul_le_mul lowC lowD)
      have slack : 1≤q*x := by have := Nat.mul_pos (show 0<q by omega) hx; omega
      have s := Nat.mul_le_mul_left (p+2) slack
      have suff : 2*(q+1)*(r+1) < (p+2)*(q+r+1) := by
        by_cases h : 2*(q+1)*(r+1) < (p+2)*(q+r+1)
        · exact h
        · have hh := Nat.mul_le_mul_right (x*y) (Nat.le_of_not_gt h)
          grind +ring
      have pp := Nat.mul_le_mul_right (r+1) pd
      have pd' : p+2≤2*(q+1)-1 := by omega
      have h := Nat.mul_le_mul_right q pd'
      grind +ring

end OMA.CubeGap

namespace OMA.CubeGap

theorem three_apart (p q : Nat) (hp : p%3=1) (hq : q%3=2) (h : p<2*q) :
    p+3≤2*q := by omega

private theorem no_self_divisor {t b : Nat} (big : 1<t) (cop : t.Coprime b) : ¬ t∣b := by
  intro bad
  have h := Nat.gcd_eq_left bad
  change t.gcd b = 1 at cop
  omega

private theorem frozen_gap (t b k : Nat) (h : ¬t∣b) : k*t^2≠b*(t^2+t+1) := by
  intro eqn
  have div : t ∣ k*t^2 := ⟨k*t,by grind +ring⟩
  have multiple : t∣b*(t^2+t) := ⟨b*(t+1),by grind +ring⟩
  apply h
  apply (Nat.dvd_add_iff_right multiple).mpr
  rwa [show b*(t^2+t)+b=b*(t^2+t+1) by grind +ring,← eqn]

/-- The joint limiting coefficients already disagree modulo p, and the
two coefficients with one exponent fixed disagree modulo q or r. -/
theorem coefficient_gaps (p q r e f C D : Nat) (hp : 1<p) (hq : 1<q) (hr : 1<r)
    (p2 : p.Coprime 2) (pq : p.Coprime q) (pr : p.Coprime r) (qr : q.Coprime r) :
    ((p+2)*q^2*r^2≠p*(q^2+q+1)*(r^2+r+1)) ∧
    ((p+2)*D*q^2≠p*r^f*(q^2+q+1)) ∧
    ((p+2)*C*r^2≠p*q^e*(r^2+r+1)) := by
  refine ⟨?_,frozen_gap q (p*r^f) ((p+2)*D)
    (no_self_divisor hq (pq.symm.mul_right (qr.pow_right f))),
    frozen_gap r (p*q^e) ((p+2)*C) (no_self_divisor hr (pr.symm.mul_right (qr.symm.pow_right e)))⟩
  intro eqn
  have high : p∣p*(q^2+q+1)*(r^2+r+1) := ⟨(q^2+q+1)*(r^2+r+1),by grind +ring⟩
  have low : p∣p*q^2*r^2 := ⟨q^2*r^2,by grind +ring⟩
  apply no_self_divisor hp ((p2.mul_right (pq.pow_right 2)).mul_right (pr.pow_right 2))
  apply (Nat.dvd_add_iff_right low).mpr
  rwa [show p*q^2*r^2+2*q^2*r^2=(p+2)*q^2*r^2 by grind +ring,eqn]

end OMA.CubeGap

namespace OMA.CubeGap

private theorem prime_dvd_one_class (t : Nat) (c : Nat → Nat) (one : c 1=t)
    (rec : ∀ i, c (i+3)=t^(i+2)*(t-1)+c i) (k : Nat) : t ∣ c (3*k+1) := by
  induction k with
  | zero => simp [one]
  | succ k ih =>
    rw [show 3*(k+1)+1=(3*k+1)+3 by omega,rec]
    apply Nat.dvd_add _ ih
    exact ⟨t^(3*k+1+1)*(t-1),by rw [show 3*k+1+2=(3*k+1+1)+1 by omega,Nat.pow_succ];grind +ring⟩

/-- A prime power whose exponent is 1 modulo 3 would force its base to divide 2. -/
theorem exponent_not_one (p q r e f D : Nat) (hq : 2<q) (he : 0<e) (c : Nat → Nat)
    (one : c 1=q) (rec : ∀ i, c (i+3)=q^(i+2)*(q-1)+c i)
    (eqn : (p+2)*c e*D=p*q^e*r^f+2) : e%3≠1 := by
  intro bad
  have div : q∣c e := by
    have d := prime_dvd_one_class q c one rec (e/3)
    have re := Nat.mod_add_div e 3
    rwa [show 3*(e/3)+1=e by omega] at d
  have all := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd div (p+2)) D
  rw [eqn] at all
  have divpow : q∣q^e := ⟨q^(e-1),by conv => lhs;rw [show e=e-1+1 by omega,Nat.pow_succ];rw [Nat.mul_comm]⟩
  have base := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd divpow p) (r^f)
  have two := (Nat.dvd_add_iff_right base).mpr all
  have := Nat.le_of_dvd (by decide : 0<2) two
  omega

private theorem pow_three (q n : Nat) (hq : q%3=2) :
    q^n%3 = if n%2=0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,hq]
    split <;> rename_i h
    · rw [if_neg (by omega : (i+1)%2 ≠ 0)]
    · rw [if_pos (by omega : (i+1)%2 = 0)]

theorem exponents_match_parity (p q r e f C D : Nat) (hp : p%3=1)
    (hq : q%3=2) (hr : r%3=2) (eqn : (p+2)*C*D=p*q^e*r^f+2) : e%2=f%2 := by
  have h := congrArg (fun x => x%3) eqn
  change ((p+2)*C*D)%3=(p*q^e*r^f+2)%3 at h
  rw [Nat.add_mod (p*q^e*r^f) 2 3,Nat.mul_mod (p*q^e) (r^f) 3,Nat.mul_mod p (q^e) 3,
      hp,pow_three q e hq,pow_three r f hr] at h
  have left : ((p+2)*C*D)%3=0 := by
    have m : 3∣p+2 := by omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd m C) D)
  rw [left] at h
  split at h <;> split at h <;> omega

end OMA.CubeGap

namespace OMA.CubeGap

/-- The list of exponent pairs allowed by the integer gap and modular conditions. -/
def allowedPairs : List (Nat × Nat) :=
  (List.range 25).flatMap fun e => (List.range 12).filterMap fun f =>
    if 2≤e ∧ 2≤f ∧ (e≤8 ∨ f≤8) ∧ e%3≠1 ∧ f%3≠1 ∧ e%2=f%2
    then some (e,f) else none

theorem allowedPairs_length : allowedPairs.length=44 := by decide +kernel

theorem allowedPairs_member {e f : Nat} (he : 2≤e) (hf : 2≤f) (le : e≤24) (lf : f≤11)
    (small : e≤8 ∨ f≤8) (emod : e%3≠1) (fmod : f%3≠1) (parity : e%2=f%2) :
    (e,f) ∈ allowedPairs := by
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_range.mpr (by omega),List.mem_filterMap.mpr ⟨f,List.mem_range.mpr (by omega),?_⟩⟩
  exact if_pos ⟨he,hf,small,emod,fmod,parity⟩

end OMA.CubeGap
namespace OMA.CubeGap.Small

/-- The three-step formula for the cubic residue count at a prime congruent to 2 mod 3. -/
def localCount (q : Nat) : Nat → Nat
  | 0 => 1
  | 1 => q
  | 2 => q^2-q+1
  | k+3 => q^(k+2)*(q-1)+localCount q k

theorem agree (q : Nat) (c : Nat → Nat) (h0 : c 0=1) (h1 : c 1=q) (h2 : c 2=q^2-q+1)
    (hr : ∀ k, c (k+3)=q^(k+2)*(q-1)+c k) (i : Nat) : c i=localCount q i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k+3 => rw [hr,localCount,ih k (by omega)]

def excludes (b c : Nat) : Bool :=
  let d := b-c
  let v := 2*(c-1)
  v%d != 0 || (v/d)%3 != 1

theorem excludes_sound (p b c : Nat) (hb : 1<b) (hp : p%3=1)
    (check : excludes b c = true) : (p+2)*c≠p*b+2 := by
  intro eqn
  have clt : c<b := by
    by_cases h : c<b
    · exact h
    · have big := Nat.mul_le_mul_left p (Nat.le_of_not_gt h)
      grind +ring
  have cpos : 0<c := by by_cases h:c=0 <;> grind +ring
  have cadd : c-1+1=c := by omega
  have diff : b-c+c=b := by omega
  have balance : 2*(c-1)=p*(b-c) := by grind +ring
  have dz : 0<b-c := by omega
  simp [excludes,balance,Nat.mul_div_cancel _ dz,hp] at check

def checkPair (q r : Nat) : Bool :=
  allowedPairs.all fun ⟨e,f⟩ => excludes (q^e*r^f) (localCount q e*localCount r f)

def checkQ (q : Nat) : Bool :=
  let cap := (2*q-1)*(q-1)
  (List.range (cap/6+1)).all fun j => let r:=6*j+5; r≤q || checkPair q r

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked5 : checkQ 5 = true := by decide +kernel
private theorem checked11 : checkQ 11 = true := by decide +kernel
private theorem checked17 : checkQ 17 = true := by decide +kernel
private theorem checked23 : checkQ 23 = true := by decide +kernel
private theorem checked29 : checkQ 29 = true := by decide +kernel
private theorem checked35 : checkQ 35 = true := by decide +kernel
private theorem checked41 : checkQ 41 = true := by decide +kernel
private theorem checked47 : checkQ 47 = true := by decide +kernel
private theorem checked53 : checkQ 53 = true := by decide +kernel
private theorem checked59 : checkQ 59 = true := by decide +kernel
private theorem checked65 : checkQ 65 = true := by decide +kernel
private theorem checked71 : checkQ 71 = true := by decide +kernel
private theorem checked77 : checkQ 77 = true := by decide +kernel
private theorem checked83 : checkQ 83 = true := by decide +kernel
private theorem checked89 : checkQ 89 = true := by decide +kernel
private theorem checked95 : checkQ 95 = true := by decide +kernel
private theorem checked101 : checkQ 101 = true := by decide +kernel
end

/-- No solution has smaller prime q at most 101. The certificate even allows
composite bases in the same two residue classes. -/
theorem exclude_through_101 (p q r e f : Nat) (hq : 5≤q) (le : q≤101) (qr : q<r)
    (q6 : q%6=5) (r6 : r%6=5) (hp : p%3=1) (cap : r≤(2*q-1)*(q-1))
    (hexps : (e,f) ∈ allowedPairs) (hb : 1<q^e*r^f) :
    (p+2)*localCount q e*localCount r f≠p*q^e*r^f+2 := by
  have row : checkQ q = true := by
    have cases : q=5 ∨ q=11 ∨ q=17 ∨ q=23 ∨ q=29 ∨ q=35 ∨ q=41 ∨ q=47 ∨ q=53 ∨ q=59 ∨ q=65 ∨ q=71 ∨ q=77 ∨ q=83 ∨ q=89 ∨ q=95 ∨ q=101 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked5
    · exact checked11
    · exact checked17
    · exact checked23
    · exact checked29
    · exact checked35
    · exact checked41
    · exact checked47
    · exact checked53
    · exact checked59
    · exact checked65
    · exact checked71
    · exact checked77
    · exact checked83
    · exact checked89
    · exact checked95
    · exact checked101
  have indexed := List.all_eq_true.mp row (r/6) (List.mem_range.mpr (by omega))
  have repr : 6*(r/6)+5=r := by omega
  change (decide (6*(r/6)+5≤q) || checkPair q (6*(r/6)+5)) = true at indexed
  rw [repr] at indexed
  have ch : checkPair q r=true := by simpa [Nat.not_le.mpr qr] using indexed
  have good := List.all_eq_true.mp ch (e,f) hexps
  have bad := excludes_sound p (q^e*r^f) (localCount q e*localCount r f) hb hp good
  intro eqn
  apply bad
  simpa only [Nat.mul_assoc] using eqn

end OMA.CubeGap.Small
namespace OMA.CubeGap

open Small

private theorem count_range (q : Nat) (hq : 2≤q) (e : Nat) :
    0<localCount q e ∧ localCount q e≤q^e := by
  have mq : q-1+1=q := by omega
  have qq := Nat.mul_le_mul_right q hq
  have sub : q^2-q+q=q^2 := by grind +ring
  induction e using Nat.strongRecOn with
  | ind e ih =>
    match e with
    | 0 => simp [localCount]
    | 1 => simp [localCount]; omega
    | 2 => dsimp [localCount];grind +ring
    | i+3 =>
      obtain ⟨pos,up⟩ := ih i (by omega)
      have le := Nat.pow_le_pow_right (show 0<q by omega) (show i≤i+2 by omega)
      have d : q-1+1=q := by omega
      have eqn : q^(i+2)*(q-1)+q^(i+2)=q^(i+3) := by
        calc _ = q^(i+2)*(q-1+1) := by grind +ring
             _ = _ := by rw [d,Nat.pow_succ q (i+2)]
      rw [localCount]
      omega

private theorem count_floor (q : Nat) (hq : 2≤q) (e : Nat) (ep : 0<e) :
    (q-1)*q^(e-1)+1 ≤ localCount q e := by
  have mq : q-1+1=q := by omega
  have qq := Nat.mul_le_mul_right q hq
  have sub : q^2-q+q=q^2 := by grind +ring
  match e with
  | 0 => omega
  | 1 => simp [localCount];omega
  | 2 =>
    change (q-1)*q^1+1≤q^2-q+1
    have eqn : (q-1)*q+q=q^2 := by
      calc _ = (q-1+1)*q := by grind +ring
           _ = _ := by rw [mq]; grind +ring
    simp only [Nat.pow_one]; omega
  | i+3 =>
    have prev := (count_range q hq i).1
    change (q-1)*q^(i+2)+1≤q^(i+2)*(q-1)+localCount q i
    rw [Nat.mul_comm (q-1)]
    omega

private theorem count_ceil (q : Nat) (hq : 2≤q) (j : Nat) :
    localCount q (j+2)≤q^j*(q*(q-1)+1) := by
  have mq : q-1+1=q := by omega
  cases j with
  | zero =>
    change q^2-q+1≤q^0*(q*(q-1)+1)
    have mul : q*(q-1)+q=q^2 := by
      calc _ = q*(q-1+1) := by grind +ring
           _ = _ := by rw [mq]; grind +ring
    simp only [Nat.pow_zero,Nat.one_mul]
    omega
  | succ j =>
    have prev := (count_range q hq j).2
    have le := Nat.pow_le_pow_right (show 0<q by omega) (show j≤j+1 by omega)
    change q^(j+2)*(q-1)+localCount q j≤q^(j+1)*(q*(q-1)+1)
    rw [Nat.pow_succ q (j+1)]
    grind +ring

private theorem smaller_base (p q r j f : Nat) (q5 : 5≤q) (r5 : 5≤r) (p6 : p%6=1)
    (hit : (p+2)*localCount q (j+2)*localCount r f=p*q^(j+2)*r^f+2) : p<2*q := by
  have mpos := Nat.pow_pos (n:=f) (show 0<r by omega)
  have npos := Nat.pow_pos (n:=j) (show 0<q by omega)
  have pos := Nat.mul_pos npos mpos
  have lim := Nat.mul_le_mul_left (p+2)
    (Nat.mul_le_mul (count_ceil q (by omega) j) (count_range r (by omega) f).2)
  have le : p*q^2*(q^j*r^f)+2 ≤ ((p+2)*(q*(q-1)+1))*(q^j*r^f) := by
    rw [Nat.pow_add] at hit
    grind +ring
  have bound : p*q^2 < (p+2)*(q*(q-1)+1) := Nat.lt_of_mul_lt_mul_right (by omega :
    p*q^2*(q^j*r^f) < ((p+2)*(q*(q-1)+1))*(q^j*r^f))
  have pred : q-1+1=q := by omega
  have prod : q*(q-1)+q=q^2 := by
    calc _ = q*(q-1+1) := by grind +ring
         _ = _ := by rw [pred];grind +ring
  by_cases good : p<2*q
  · exact good
  · have high : 2*q+1≤p := by omega
    have diff := Nat.mul_le_mul_right (q-1) high
    cases q with
    | zero => omega
    | succ t =>
      simp only [Nat.succ_sub_one] at bound diff
      grind +ring

/-- In the prime-modulus application q,r are distinct odd primes congruent to
2 modulo 3, and p is a prime congruent to 1 modulo 3. The stronger arithmetic
statement below uses just their residue classes and pairwise coprimality. -/
theorem exponent_pair (p q r e f : Nat) (p1 : 1<p) (p6 : p%6=1) (q6 : q%6=5)
    (r6 : r%6=5) (ord : q<r) (pq : p.Coprime q) (pr : p.Coprime r)
    (qr : q.Coprime r) (ep : 0<e) (fp : 0<f)
    (hit : (p+2)*localCount q e*localCount r f=p*q^e*r^f+2) :
    (e,f) ∈ allowedPairs ∧ r≤(2*q-1)*(q-1) := by
  have q5 : 5≤q := by omega
  have r5 : 5≤r := by omega
  have p3 : p%3=1 := by omega
  have q3 : q%3=2 := by omega
  have r3 : r%3=2 := by omega
  have p2 : p.Coprime 2 := by
    apply Nat.Coprime.symm
    change Nat.gcd 2 p=1
    rw [Nat.gcd_rec,show p%2=1 by omega];simp
  have flipped : (p+2)*localCount r f*localCount q e=p*r^f*q^e+2 := by grind +ring
  have emod := exponent_not_one p q r e f (localCount r f) (by omega) ep (localCount q) rfl (fun _=>rfl) hit
  have fmod := exponent_not_one p r q f e (localCount q e) (by omega) fp (localCount r) rfl (fun _=>rfl) flipped
  have he : 2≤e := by omega
  have ef : e-2+2=e := by omega
  have plt := smaller_base p q r (e-2) f q5 r5 p6 (by rwa [ef])
  have apart := three_apart p q p3 q3 plt
  have eqQ : q*q^(e-1)=q^e := by
    calc _ = q^(e-1+1) := by rw [Nat.pow_succ];grind
         _ = _ := by rw [Nat.sub_add_cancel ep]
  have eqR : r*r^(f-1)=r^f := by
    calc _ = r^(f-1+1) := by rw [Nat.pow_succ];grind
         _ = _ := by rw [Nat.sub_add_cancel fp]
  have bound := ordered_bound p q r (q^(e-1)) (r^(f-1)) (localCount q e) (localCount r f)
    (by omega) (by omega) (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) apart
    (count_floor q (by omega) e ep) (count_floor r (by omega) f fp) (by rwa [eqQ,eqR])
  obtain ⟨E,hE,eqE⟩ := power_error q (by omega) (localCount q) rfl rfl rfl (fun _=>rfl) e
  obtain ⟨F,hF,eqF⟩ := power_error r (by omega) (localCount r) rfl rfl rfl (fun _=>rfl) f
  obtain ⟨gap,gq,gr⟩ := coefficient_gaps p q r e f (localCount q e) (localCount r f)
    p1 (by omega) (by omega) p2 pq pr qr
  obtain ⟨eb,fb,sm⟩ := bounded_exponents p q r e f (localCount q e) (localCount r f)
    E F q5 (by omega) bound (by omega) (count_range q (by omega) e).2
    (count_range r (by omega) f).2 hE hF eqE eqF hit gap gq gr
  have parity := exponents_match_parity p q r e f (localCount q e) (localCount r f) p3 q3 r3 hit
  exact ⟨allowedPairs_member he (by omega) eb fb sm emod fmod parity,bound⟩

end OMA.CubeGap
namespace OMA.CubeGap

open Small

/-- The proposed equality for the computational cubic-residue count forces
membership in the explicit 44-element list and a smaller inert base ≥ 107.
The arithmetic proof works under pairwise coprimality. In particular, it
applies to distinct primes in the specified residue classes. -/
theorem finite_exponents (p q r e f : Nat) (p1 : 1<p) (p6 : p%6=1) (q6 : q%6=5)
    (r6 : r%6=5) (ord : q<r) (pq : p.Coprime q) (pr : p.Coprime r)
    (qr : q.Coprime r) (ep : 0<e) (fp : 0<f)
    (hit : (p+2)*localCount q e*localCount r f=p*q^e*r^f+2) :
    (e,f) ∈ allowedPairs ∧ 107≤q := by
  obtain ⟨mem,cap⟩ := exponent_pair p q r e f p1 p6 q6 r6 ord pq pr qr ep fp hit
  refine ⟨mem,?_⟩
  by_cases le : q≤101
  · have qe : 1<q^e := by
      calc 1 < q := by omega
           _ = q^1 := by simp
           _ ≤ q^e := Nat.pow_le_pow_right (by omega) ep
    have prod := Nat.le_mul_of_pos_right (q^e) (Nat.pow_pos (n:=f) (show 0<r by omega))
    exact (exclude_through_101 p q r e f (by omega) le ord q6 r6 (by omega) cap mem (by omega) hit).elim
  · omega

end OMA.CubeGap
