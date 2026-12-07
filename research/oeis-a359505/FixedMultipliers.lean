import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Squarefree

namespace OMA.FixedMultipliers
def binPow (a e m : Nat) : Nat :=
  if h : e=0 then 1%m else
    let b := binPow a (e/2) m
    let sq := b*b%m
    if e%2=0 then sq else sq*a%m
termination_by e
decreasing_by omega

/-- Lucas certificate using a complete factorization of p-1. -/
def lucas (known : List Nat) (p a : Nat) (fs : List Nat) : Bool :=
  p≥2 && fs.all (fun f => known.contains f) && fs.prod=p-1 &&
    binPow a (p-1) p=1 &&
    fs.all (fun f => Nat.gcd ((binPow a ((p-1)/f) p+p-1)%p) p=1)

def primesOK (l : List (Nat × Nat × List Nat)) (known : List Nat) : Bool :=
  match l with
  | [] => true
  | (p,a,fs)::t => lucas known p a fs && primesOK t (p::known)

theorem binPow_mod (a e : Nat) {m : Nat} (_hm : 0<m) : binPow a e m=a^e%m := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [binPow]
    by_cases hz : e=0
    · subst e;simp
    · rw [dif_neg hz,ih (e/2) (by omega)]
      by_cases parity : e%2=0
      · simp only [if_pos parity,Nat.mod_mul_mod,Nat.mul_mod_mod]
        have he : e=e/2+e/2 := by omega
        rw [←Nat.pow_add,←he]
      · simp only [if_neg parity,Nat.mod_mul_mod,Nat.mul_mod_mod]
        have he : e=e/2+e/2+1 := by omega
        rw [←Nat.pow_add,←Nat.pow_succ,Nat.succ_eq_add_one,←he]

/-- Each prime dividing a product of primes occurs on the given factor list. -/
theorem mem_factors {p : Nat} (hp : p.Prime) (fs : List Nat) (prime : ∀ f∈fs,f.Prime)
    (h : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simpa using hp.not_dvd_one h
  | cons f fs ih =>
    obtain hf|ht := hp.dvd_mul.mp (show p∣f*fs.prod from h)
    · have e := (Nat.prime_dvd_prime_iff_eq hp (prime f (by simp))).mp hf
      simp [e]
    · exact List.mem_cons_of_mem _ (ih (fun r hr => prime _ (by simp [hr])) ht)

theorem lucas_sound (known : List Nat) (previous : ∀ r∈known,r.Prime)
    (p a : Nat) (fs : List Nat) (ok : lucas known p a fs=true) : p.Prime := by
  simp only [lucas,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨hp,members⟩,product⟩,pow⟩,tests⟩ := ok
  have pos : 0<p := by omega
  have cast (e : Nat) : (binPow a e p:ZMod p)=(a:ZMod p)^e := by
    rw [binPow_mod _ _ pos,ZMod.natCast_mod,Nat.cast_pow]
  apply lucas_primality p (a:ZMod p)
  · rw [←cast,pow];simp
  · intro q hq hdiv equal
    have mem := mem_factors hq fs (fun r hr => previous r (members r hr)) (product ▸ hdiv)
    have cg := tests q mem
    have m : a^((p-1)/q)%p=1%p :=
      (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using equal)
    rw [binPow_mod _ _ pos,m,Nat.mod_eq_of_lt (by omega : 1<p),
      show 1+p-1=p by omega,Nat.mod_self,Nat.gcd_zero_left] at cg
    omega

theorem primesOK_sound (certs : List (Nat × Nat × List Nat)) (known : List Nat)
    (previous : ∀ r∈known,r.Prime) (ok : primesOK certs known=true) :
    ∀ r∈certs.map (·.1),r.Prime := by
  induction certs generalizing known with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨p,a,fs⟩ := c
    simp only [primesOK,Bool.and_eq_true] at ok
    have hp := lucas_sound known previous p a fs ok.1
    intro r hr
    simp only [List.map_cons,List.mem_cons] at hr
    rcases hr with rfl|h
    · exact hp
    · apply ih (p::known) _ ok.2 r h
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact hp
      · exact previous _ hf

private def certs : List (Nat × Nat × List Nat) := [
  (2,1,[]),
  (3,2,[2]),
  (5,2,[2, 2]),
  (7,3,[2, 3]),
  (11,2,[2, 5]),
  (13,2,[2, 2, 3]),
  (17,3,[2, 2, 2, 2]),
  (19,2,[2, 3, 3]),
  (23,5,[2, 11]),
  (29,2,[2, 2, 7]),
  (31,3,[2, 3, 5]),
  (37,2,[2, 2, 3, 3]),
  (41,6,[2, 2, 2, 5]),
  (43,3,[2, 3, 7]),
  (47,5,[2, 23]),
  (53,2,[2, 2, 13]),
  (59,2,[2, 29]),
  (67,2,[2, 3, 11]),
  (71,7,[2, 5, 7]),
  (73,5,[2, 2, 2, 3, 3]),
  (79,3,[2, 3, 13]),
  (101,2,[2, 2, 5, 5]),
  (127,3,[2, 3, 3, 7]),
  (139,2,[2, 3, 23]),
  (151,6,[2, 3, 5, 5]),
  (163,2,[2, 3, 3, 3, 3]),
  (173,2,[2, 2, 43]),
  (193,5,[2, 2, 2, 2, 2, 2, 3]),
  (293,2,[2, 2, 73]),
  (569,3,[2, 2, 2, 71]),
  (631,3,[2, 3, 3, 5, 7]),
  (821,2,[2, 2, 5, 41]),
  (1291,2,[2, 3, 5, 43]),
  (1613,3,[2, 2, 13, 31]),
  (5227,2,[2, 3, 13, 67]),
  (5861,3,[2, 2, 5, 293]),
  (6343,3,[2, 3, 7, 151]),
  (6569,3,[2, 2, 2, 821]),
  (13883,2,[2, 11, 631]),
  (14947,2,[2, 3, 47, 53]),
  (16433,3,[2, 2, 2, 2, 13, 79]),
  (27767,5,[2, 13883]),
  (46889,3,[2, 2, 2, 5861]),
  (53087,5,[2, 11, 19, 127]),
  (56503,3,[2, 3, 3, 43, 73]),
  (60271,3,[2, 3, 5, 7, 7, 41]),
  (91967,5,[2, 7, 6569]),
  (100699,2,[2, 3, 13, 1291]),
  (481633,5,[2, 2, 2, 2, 2, 3, 29, 173]),
  (538093,5,[2, 2, 3, 3, 14947]),
  (678037,2,[2, 2, 3, 56503]),
  (999613,2,[2, 2, 3, 3, 27767]),
  (2665771,2,[2, 3, 5, 17, 5227]),
  (53165711,11,[2, 5, 13, 13, 163, 193]),
  (1420817351,7,[2, 5, 5, 59, 481633]),
  (3248549741,2,[2, 2, 5, 1613, 100699]),
  (53848574201,3,[2, 2, 2, 5, 5, 101, 2665771]),
  (71989900439,7,[2, 53087, 678037]),
  (1723154374433,3,[2, 2, 2, 2, 2, 53848574201]),
  (16136542740271,3,[2, 3, 5, 538093, 999613]),
  (1039612227998693,2,[2, 2, 46889, 60271, 91967]),
  (24264529397403312181,2,[2, 2, 3, 5, 37, 6343, 1723154374433]),
  (325069253671763638455611,2,[2, 5, 139, 3248549741, 71989900439]),
  (650138507343527276911223,5,[2, 325069253671763638455611]),
  (36474240875275491293419983486427,3,[2, 3, 569, 16433, 650138507343527276911223]),
  (985895737343559946397597108328104114084420237687,5,[2, 13, 1039612227998693, 36474240875275491293419983486427])]
private theorem primes (r : Nat) (hr : r∈certs.map (·.1)) : r.Prime :=
  primesOK_sound certs [] (by simp) (by decide +kernel) r hr

/-- The first twenty-nine positive multipliers all give a nonsquarefree
number for this prime. The thirtieth gives a squarefree number with all
prime factors below the modulus. -/
theorem first_multiplier_thirty :
    let p : Nat := 985895737343559946397597108328104114084420237687
    p.Prime ∧ 65536 < p ∧ p < 2^160 ∧
      (∀ k : Nat, 1 ≤ k → k ≤ 29 → ¬Squarefree (1+k*p)) ∧
      1 < 1+30*p ∧ 1+30*p ≤ p*p ∧ p ∣ (1+30*p)-1 ∧
      Squarefree (1+30*p) ∧ ∀ q∈(1+30*p).primeFactors, q < p := by
  let p : Nat := 985895737343559946397597108328104114084420237687
  change p.Prime ∧ _
  refine ⟨primes _ (by decide +kernel), by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have cert : ∀ k : Fin 29, ∃ q : Fin 68, 1 < q.val ∧ q.val*q.val ∣ 1+(k.val+1)*p := by
      decide +kernel
    intro k hk hk' hsq
    obtain ⟨q,hq,d⟩ := cert ⟨k-1,by omega⟩
    change q.val*q.val ∣ 1+(k-1+1)*p at d
    rw [Nat.sub_add_cancel hk] at d
    have u := Nat.isUnit_iff.mp (hsq q.val d)
    omega
  · change Squarefree (53165711*(1420817351*(16136542740271*24264529397403312181)) : Nat)
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    refine ⟨(primes 53165711 (by decide +kernel)).squarefree, ?_⟩
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    refine ⟨(primes 1420817351 (by decide +kernel)).squarefree, ?_⟩
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    refine ⟨(primes 16136542740271 (by decide +kernel)).squarefree, ?_⟩
    exact (primes 24264529397403312181 (by decide +kernel)).squarefree
  · intro q hq
    have h := Nat.mem_primeFactors.mp hq
    have prod : [53165711,1420817351,16136542740271,24264529397403312181].prod = 1+30*p := by decide +kernel
    have hm := mem_factors h.1 _ (fun f hf => primes _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with h|h|h|h <;> subst f <;> decide +kernel)) (prod ▸ h.2.1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h <;> subst q <;> decide +kernel

end OMA.FixedMultipliers
#print axioms OMA.FixedMultipliers.first_multiplier_thirty
