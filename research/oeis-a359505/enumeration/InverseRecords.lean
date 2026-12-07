import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Obstruction

namespace OMA.SquarefreeInverse
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/- The following binary powering and Lucas-certificate checker was developed in the project Underwood and fixed-multiplier certificates. -/
namespace Lucas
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
  (29,2,[2, 2, 7]),
  (31,3,[2, 3, 5]),
  (41,6,[2, 2, 2, 5]),
  (43,3,[2, 3, 7]),
  (53,2,[2, 2, 13]),
  (61,2,[2, 2, 3, 5]),
  (71,7,[2, 5, 7]),
  (101,2,[2, 2, 5, 5]),
  (103,5,[2, 3, 17]),
  (107,2,[2, 53]),
  (137,3,[2, 2, 2, 17]),
  (151,6,[2, 3, 5, 5]),
  (163,2,[2, 3, 3, 3, 3]),
  (173,2,[2, 2, 43]),
  (181,2,[2, 2, 3, 3, 5]),
  (191,19,[2, 5, 19]),
  (211,2,[2, 3, 5, 7]),
  (313,10,[2, 2, 2, 3, 13]),
  (463,3,[2, 3, 7, 11]),
  (643,11,[2, 3, 107]),
  (761,6,[2, 2, 2, 5, 19]),
  (3461,2,[2, 2, 5, 173]),
  (4567,3,[2, 3, 761]),
  (6029,2,[2, 2, 11, 137]),
  (6841,22,[2, 2, 2, 3, 3, 5, 19]),
  (8863,3,[2, 3, 7, 211]),
  (12671,14,[2, 5, 7, 181]),
  (50021,2,[2, 2, 5, 41, 61]),
  (82207,3,[2, 3, 3, 4567]),
  (83071,14,[2, 3, 3, 5, 13, 71]),
  (328829,2,[2, 2, 82207]),
  (4363969,41,[2, 2, 2, 2, 2, 2, 3, 7, 17, 191]),
  (38266421,2,[2, 2, 5, 151, 12671]),
  (413928679,3,[2, 3, 31, 643, 3461]),
  (730658039,13,[2, 11, 101, 328829]),
  (8747210159,7,[2, 17, 19, 163, 83071]),
  (2274274641341,2,[2, 2, 5, 13, 8747210159]),
  (645903818160889,11,[2, 2, 2, 3, 7, 7, 31, 463, 38266421]),
  (120941376877231699,3,[2, 3, 8863, 2274274641341]),
  (2159409493556740757961991,3,[2, 3, 3, 5, 29, 6841, 120941376877231699]),
  (4119017824214232780009583814399,73,[2, 4363969, 730658039, 645903818160889])]
theorem cert_prime (p : Nat) (h : p ∈ certs.map (·.1)) : p.Prime := primesOK_sound certs [] (by simp) (by decide +kernel) p h
end Lucas

theorem pair_sound {p a b : ℕ} (ha : 1 < a) (hab : a ≤ b) (hb : b < p)
    (inv : a*b ≡ 1 [MOD p]) (sa : Squarefree a) (sb : Squarefree b) (cp : a.Coprime b) :
    ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧ ∀ q ∈ w.primeFactors, q<p := by
  have big : 1 < a*b := Nat.one_lt_mul_iff.mpr ⟨by omega,by omega,Or.inl ha⟩
  refine ⟨a*b,big,Nat.mul_le_mul (by omega) hb.le,
    (Nat.modEq_iff_dvd' big.le).mp inv.symm, (Nat.squarefree_mul cp).mpr ⟨sa,sb⟩,?_⟩
  intro q hq
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  rcases prime.dvd_mul.mp div with d|d
  · exact (Nat.le_of_dvd (by omega) d).trans_lt (by omega)
  · exact (Nat.le_of_dvd (by omega) d).trans_lt hb

private theorem unique_inverse {p a b c : ℕ} (h : a*b ≡ 1 [MOD p]) (s : a*c ≡ 1 [MOD p])
    (hb : b<p) (hc : c<p) : b=c := by
  apply Nat.ModEq.eq_of_lt_of_lt _ hb hc
  calc
    b ≡ (a*c)*b [MOD p] := by simpa using s.symm.mul_right b
    _ = (a*b)*c := by ring
    _ ≡ c [MOD p] := by simpa using h.mul_right c

private def inverse_table : List ℕ := [0, 0, 206964340, 275952453, 103482170, 82785736, 344940566, 118265337, 51741085, 91984151, 41392868, 37629880, 172470283, 254725341, 266097008, 303547698, 232834882, 146092475, 252956415, 21785720, 20696434, 39421779, 18814940, 197965890, 293199481, 99342883, 334327010, 168637610, 133048504, 157007430, 151773849, 400576141, 116417441, 288495746, 280010577, 189224539, 333442547, 55936308, 10892860, 84908447, 10348217, 252395536, 226675229, 192524967, 9407470, 101182566, 98982945, 361086720, 353564080, 135160385, 256635781, 186673718, 167163505, 101529676, 84318805, 7525976, 66524252, 145238133, 78503715, 217487950, 282851264, 135714321, 407252410, 13140593, 265173060, 133730804, 144247873, 6178040, 346969628, 65988630]

theorem hardest_minimum {a b : ℕ} (ha : 1 < a) (hb : b < 413928679)
    (inv : a*b ≡ 1 [MOD 413928679]) (sa : Squarefree a) (sb : Squarefree b)
    (cp : a.Coprime b) : 70 ≤ a := by
  by_contra! small
  let i : Fin 70 := ⟨a,small⟩
  have rows : ∀ i : Fin 70, 1 < i.val →
      let c := inverse_table[i.val]!
      c < 413928679 ∧ i.val*c ≡ 1 [MOD 413928679] ∧
      (¬ i.val.Coprime c ∨ ¬ Squarefree i.val ∨ ¬ Squarefree c) := by decide +kernel
  obtain ⟨lt,cong,bad⟩ := rows i ha
  have eq := unique_inverse inv cong hb lt
  rcases bad with e|e|e
  · exact e (eq ▸ cp)
  · exact e sa
  · exact e (eq ▸ sb)


/-- The unique computational record prime and its optimal inverse pair. -/
theorem hardest_witness :
    Nat.Prime 413928679 ∧ 70 * 301576609 ≡ 1 [MOD 413928679] ∧
    Squarefree (70 : ℕ) ∧ Squarefree (301576609 : ℕ) ∧ Nat.Coprime 70 301576609 := by
  refine ⟨Lucas.cert_prime _ (by decide +kernel),by decide,by decide +kernel,?_,by decide⟩
  change Squarefree (6029*50021 : ℕ)
  apply (Nat.squarefree_mul (by decide +kernel)).mpr
  exact ⟨(Lucas.cert_prime 6029 (by decide +kernel)).squarefree,
    (Lucas.cert_prime 50021 (by decide +kernel)).squarefree⟩

/-- On this explicit 31-digit prime, 71 is the exact least inverse coordinate. -/
theorem record_seventy_one :
    let p : ℕ := 4119017824214232780009583814399
    let b : ℕ := 348086013313878826479683139245
    p.Prime ∧ b<p ∧ 71≤b ∧ 71*b ≡ 1 [MOD p] ∧
    Squarefree (71:ℕ) ∧ Squarefree b ∧ Nat.Coprime 71 b ∧
    ∀ a c : ℕ, 2≤a → a≤70 → c<p → a*c ≡ 1 [MOD p] → ¬Squarefree c := by
  let p : ℕ := 4119017824214232780009583814399
  let b : ℕ := 348086013313878826479683139245
  change p.Prime ∧ _
  refine ⟨Lucas.cert_prime _ (by decide +kernel),by decide +kernel, by decide +kernel,
    by decide +kernel,(Lucas.cert_prime 71 (by decide +kernel)).squarefree,?_,by decide +kernel,?_⟩
  · change Squarefree (5*(103*(313*2159409493556740757961991)) : ℕ)
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    refine ⟨(Lucas.cert_prime 5 (by decide +kernel)).squarefree,?_⟩
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    refine ⟨(Lucas.cert_prime 103 (by decide +kernel)).squarefree,?_⟩
    apply (Nat.squarefree_mul (by decide +kernel)).mpr
    exact ⟨(Lucas.cert_prime 313 (by decide +kernel)).squarefree,
      (Lucas.cert_prime 2159409493556740757961991 (by decide +kernel)).squarefree⟩
  · apply common_multiple_obstruction (M:=79211881234889091923261227200) (by decide +kernel)
    · have h : ∀ x : Fin 71, 2≤x.val → x.val ∣ 79211881234889091923261227200 := by decide +kernel
      exact fun a ha al => h ⟨a, by omega⟩ ha
    · decide +kernel

end OMA.SquarefreeInverse
