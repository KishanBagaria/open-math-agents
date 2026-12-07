import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! Exact decimal suffixes of powers of eleven. -/
namespace OMA.ElevenSuffix

def period (d : ℕ) : ℕ := 50*10^d
def modulus (d : ℕ) : ℤ := 1000*(10:ℤ)^d

private theorem expand (a : ℤ) (n : ℕ) :
    ∃ b : ℤ, (1+a)^n=1+(n:ℤ)*a+a^2*b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨n+b+a*b,?_⟩;rw [pow_succ,h];push_cast;ring

private theorem last (k : ℕ) : ∃ b : ℤ, (11:ℤ)^k=1+10*b := by
  induction k with
  | zero => exact ⟨0,by decide⟩
  | succ k ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨1+11*b,by rw [pow_succ,h];ring⟩

/-- Each additional decimal place has the same leading lift coefficient three. -/
theorem period_lift (d : ℕ) : ∃ b : ℤ, (11:ℤ)^period d=1+modulus d*(3+10*b) := by
  induction d with
  | zero =>
    refine ⟨((11:ℤ)^50-3001)/10000,?_⟩
    decide +kernel
  | succ d ih =>
    obtain ⟨b,h⟩ := ih
    have e : period (d+1)=period d*10 := by unfold period;ring
    obtain ⟨v,ev⟩ := expand (modulus d*(3+10*b)) 10
    refine ⟨b+10*(10:ℤ)^d*(3+10*b)^2*v,?_⟩
    rw [e,pow_mul,h,ev]
    dsimp [modulus];ring

/-- Raising the exponent by a multiple of the preceding period translates the
next digit by three times that multiple. -/
theorem translate (d k u : ℕ) :
    (11:ℤ)^(k+period d*u) ≡ 11^k+modulus d*(3*(u:ℤ)) [ZMOD 10*modulus d] := by
  obtain ⟨b,h⟩ := period_lift d
  obtain ⟨v,ev⟩ := expand (modulus d*(3+10*b)) u
  obtain ⟨f,ef⟩ := last k
  rw [pow_add,pow_mul,h,ev,ef]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(3*f*u+(1+10*f)*u*b+(1+10*f)*(100*(10:ℤ)^d)*(3+10*b)^2*v),?_⟩
  dsimp [modulus];ring

private theorem base : ∀ i : Fin 1000, i.val%40=1 ∨ i.val%40=11 →
    ∃ k : Fin 50, ((11:ℤ)^k.val)%1000=(i.val:ℤ) := by decide +kernel

/-- Every prescribed admissible suffix is attained within the specified period. -/
theorem covers (d : ℕ) (r : ℤ) (admissible : r%40=1 ∨ r%40=11) :
    ∃ k : ℕ, k<period d ∧ (11:ℤ)^k ≡ r [ZMOD modulus d] := by
  induction d with
  | zero =>
    let i : Fin 1000 := ⟨(r%1000).toNat,by omega⟩
    have ei : (i.val:ℤ)=r%1000 := Int.toNat_of_nonneg (by omega)
    have hmod := Int.emod_emod_of_dvd r (show (40:ℤ)∣1000 by decide)
    have ha : i.val%40=1 ∨ i.val%40=11 := by omega
    obtain ⟨k,hk⟩ := base i ha
    exact ⟨k.val,k.isLt,hk.trans ei⟩
  | succ d ih =>
    obtain ⟨k,hk,eq⟩ := ih
    obtain ⟨s,es⟩ := eq.dvd
    let u := ((7*s)%10).toNat
    have eqU : (u:ℤ)=(7*s)%10 := Int.toNat_of_nonneg (by omega)
    have ub : u<10 := by omega
    have delta : 10∣s-3*(u:ℤ) := by omega
    obtain ⟨v,ev⟩ := delta
    have next : modulus (d+1)=10*modulus d := by unfold modulus;ring
    refine ⟨k+period d*u,?_,?_⟩
    · have cnt : period (d+1)=period d*10 := by unfold period;ring
      rw [cnt]
      have := Nat.mul_le_mul_left (period d) (show u+1≤10 by omega)
      rw [Nat.mul_add,Nat.mul_one] at this
      omega
    · rw [next];apply (translate d k u).trans
      apply Int.modEq_iff_dvd.mpr
      refine ⟨v,?_⟩
      linear_combination es + modulus d*ev

abbrev Coordinates (d : ℕ) := Fin 50 × Fin (10^d)

/-- Decimal digits above the last three are arbitrary. The allowed three-digit
endings are the numbers 40j+1 and 40j+11, for 0 ≤ j < 25. -/
def encode (d : ℕ) (w : Coordinates d) : ℤ :=
  1000*(w.2.val:ℤ)+40*((w.1.val/2:ℕ):ℤ)+1+10*((w.1.val%2:ℕ):ℤ)

private theorem encode_mod (d : ℕ) (w : Coordinates d) :
    encode d w%40=1 ∨ encode d w%40=11 := by
  unfold encode; omega

private theorem encode_bound (d : ℕ) (w : Coordinates d) :
    0≤encode d w ∧ encode d w<modulus d := by
  unfold encode modulus
  have h₁ := w.1.isLt
  have h₂ : (w.2.val:ℤ)<(10:ℤ)^d := by exact_mod_cast w.2.isLt
  omega

private theorem encode_inj (d : ℕ) : Function.Injective (encode d) := by
  intro x y h
  unfold encode at h
  have hx := x.1.isLt
  have hy := y.1.isLt
  apply Prod.ext <;> apply Fin.ext <;> omega

noncomputable def exponent (d : ℕ) (w : Coordinates d) : Fin (period d) :=
  ⟨(covers d _ (encode_mod d w)).choose,(covers d _ (encode_mod d w)).choose_spec.1⟩

theorem exponent_spec (d : ℕ) (w : Coordinates d) :
    (11:ℤ)^(exponent d w).val % modulus d=encode d w := by
  have e := (covers d _ (encode_mod d w)).choose_spec.2
  exact Eq.trans e (Int.emod_eq_of_lt (encode_bound d w).1 (encode_bound d w).2)

/-- Each attainable suffix occurs exactly once in the first complete period. -/
theorem exponent_bijective (d : ℕ) : Function.Bijective (exponent d) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y e
    apply encode_inj d
    rw [←exponent_spec d x,←exponent_spec d y,e]
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin];rfl

/-- Later complete periods give the same decimal suffixes. -/
theorem repeats (d k u : ℕ) :
    (11:ℤ)^(k+period d*u) ≡ 11^k [ZMOD modulus d] := by
  have h := (translate d k u).of_dvd (show modulus d ∣ 10*modulus d from dvd_mul_left _ _)
  apply h.trans
  rw [Int.modEq_iff_dvd]
  exact ⟨-(3*(u:ℤ)),by ring⟩

end OMA.ElevenSuffix
