import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
namespace OMA.QuarticSections
open Finset
abbrev G := Fin 16

/-- Encode h^j c^e as j+8e. -/
def mul (x y : G) : G := Fin.ofNat 16
  (((x.val%8+(if x.val<8 then 1 else 3)*(y.val%8))%8)+8*((x.val/8+y.val/8)%2))
def z : G := 4
def evenRef : Finset G := {8,10,12,14}

theorem finite_laws :
    (∀ x y w : G,mul (mul x y) w=mul x (mul y w)) ∧
    (∀ x : G,mul 0 x=x ∧ mul x 0=x ∧ ∃ y : G,mul x y=0 ∧ mul y x=0) ∧
    (∀ x y w : G,mul x y=mul x w → y=w) := by decide +kernel

theorem central_dichotomy (H : Finset G) (e : 0∈H)
    (closed : ∀ x∈H,∀y∈H,mul x y∈H) (hz : z∉H) :
    H={0} ∨ ∃ g∈evenRef,H={0,g} := by
  have classify : ∀x:G,x=0 ∨ x∈evenRef ∨ x=z ∨ mul x x=z ∨ mul (mul x x) (mul x x)=z := by
    decide +kernel
  have small (x) (hx : x∈H) : x=0 ∨ x∈evenRef := by
    rcases classify x with h|h|h|h|h
    · exact .inl h
    · exact .inr h
    · exact (hz (h ▸ hx)).elim
    · exact (hz (h ▸ closed x hx x hx)).elim
    · exact (hz (h ▸ closed _ (closed x hx x hx) _ (closed x hx x hx))).elim
  have collision : ∀a∈evenRef,∀b∈evenRef,a≠b → mul a b≠0 ∧ mul a b∉evenRef := by decide +kernel
  by_cases extant : ∃g∈H,g∈evenRef
  · obtain ⟨g,hg,hr⟩ := extant
    refine .inr ⟨g,hr,?_⟩
    ext x; simp only [mem_insert,mem_singleton]
    constructor
    · intro hx
      rcases small x hx with hh|hh
      · exact .inl hh
      · right
        by_contra ne
        exact (small _ (closed x hx g hg)).elim (collision x hh g hr ne).1 (collision x hh g hr ne).2
    · rintro (rfl|rfl) <;> assumption
  · left
    ext x; simp only [mem_singleton]
    exact ⟨fun hx => (small x hx).elim id (fun he => (extant ⟨x,hx,he⟩).elim),fun eq => eq ▸ e⟩

def signI (x : G) : ℤ := if x.val<8 then 1 else -1
def signS (x : G) : ℤ := if x.val%2=0 then 1 else -1

/-- Trace of the six-dimensional representation indexed by the explicit group elements. -/
def tr (x : G) : ℤ :=
  if x.val=0 then 6 else if x.val=4 then -2 else if x.val<8 then
    (if x.val%2=0 then 2 else 0) else (if x.val%2=0 then 0 else -2)

theorem character_laws :
    (∀x y : G,signI (mul x y)=signI x*signI y ∧ signS (mul x y)=signS x*signS y) ∧
    (∀x:G,tr (mul z x)+tr x=2*(signI x+signS x)) := by decide +kernel

theorem translate (H : Finset G) (closed : ∀ x∈H,∀y∈H,mul x y∈H)
    (g : G) (hg : g∈H) (f : G→ℤ) : ∑x∈H,f (mul g x)=∑x∈H,f x := by
  have inj : Function.Injective (mul g) := fun x y h => finite_laws.2.2 g x y h
  have range : H.image (mul g)=H := by
    apply eq_of_subset_of_card_le (fun y hy => ?_) (by simp [card_image_of_injective H inj])
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact closed _ hg _ hx
  calc _ = ∑x∈H.image (mul g),f x := (sum_image (fun x _ y _ eq => inj eq)).symm
       _ = _ := by rw [range]

theorem sign_sum (H : Finset G) (closed : ∀ x∈H,∀y∈H,mul x y∈H)
    (s : G→ℤ) (values : ∀ x,s x=1 ∨ s x= -1) (prod : ∀x y,s (mul x y)=s x*s y) :
    ∑x∈H,s x = if ∀x∈H,s x=1 then (H.card:ℤ) else 0 := by
  split
  · rename_i all
    simp [sum_congr rfl (fun i hi => all i hi)]
  · rename_i neg
    push Not at neg
    obtain ⟨g,hg,ng⟩ := neg
    have eq := (values g).resolve_left ng
    have trn := translate H closed g hg s
    simp only [prod,eq,neg_one_mul,sum_neg_distrib] at trn
    omega

theorem rank_formula (H : Finset G) (e : 0∈H) (closed : ∀ x∈H,∀y∈H,mul x y∈H) :
    ∑x∈H,tr x = (H.card:ℤ) *
      (if z∉H then (if H={0} then 6 else 3) else
        ((if ∀x∈H,signI x=1 then 1 else 0)+(if ∀x∈H,signS x=1 then 1 else 0))) := by
  by_cases h : z∉H
  · rw [if_pos h]
    rcases central_dichotomy H e closed h with rfl|⟨g,hg,rfl⟩
    · decide +kernel
    · exact (by decide +kernel : ∀g∈evenRef, ∑x∈({0,g}:Finset G),tr x =
        (({0,g}:Finset G).card:ℤ)*(if ({0,g}:Finset G)={0} then 6 else 3)) g hg
  · rw [if_neg h]
    have hz : z∈H := not_not.mp h
    have same := translate H closed z hz tr
    have summed := sum_congr (s₁:=H) rfl (fun i _ => character_laws.2 i)
    rw [sum_add_distrib,←mul_sum,sum_add_distrib,same] at summed
    rw [sign_sum H closed signI (by decide +kernel) (fun a b => (character_laws.1 a b).1),
        sign_sum H closed signS (by decide +kernel) (fun a b => (character_laws.1 a b).2)] at summed
    split <;> split <;> simp_all <;> omega

/-- The primitive anti-invariant generator in the plane spanned by P and its CM image. -/
theorem plane_vectors (a b : ℤ) :
    ((a-b,-b)=(a,b) ↔ b=0) ∧ ((b-a,b)=(a,b) ↔ b=2*a) := by
  constructor
  · constructor
    · intro h
      have h₂ := congrArg Prod.snd h
      change -b=b at h₂
      omega
    · rintro rfl
      simp
  · constructor
    · intro h
      have h₁ := congrArg Prod.fst h
      change b-a=a at h₁
      omega
    · intro h
      apply Prod.ext
      · change b-a=a
        omega
      · rfl

theorem short_lattice_vector (x y : ℚ) (hx : |x|≤1/2) (hy : |y|≤1/2) :
    4/3*(x^2-x*y+y^2)<4/3 := by
  obtain ⟨lx,ux⟩ := abs_le.mp hx
  obtain ⟨ly,uy⟩ := abs_le.mp hy
  nlinarith [mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy),
    mul_nonneg (by linarith : 0≤x+1/2) (by linarith : 0≤y+1/2),
    mul_nonneg (sub_nonneg.mpr ux) (by linarith : 0≤x+1/2),
    mul_nonneg (sub_nonneg.mpr uy) (by linarith : 0≤y+1/2),
    mul_nonneg (sub_nonneg.mpr ux) (by linarith : 0≤y+1/2),
    mul_nonneg (sub_nonneg.mpr uy) (by linarith : 0≤x+1/2)]

theorem real_section {K : Type*} [Field K] [CharZero K] (s t : K) (hs : s^2=3) :
    (-s*t^2*(9+8*t^4))^2 = (9:K)^2*((1+4*t^4/3)^3-(t^4+1)) := by
  linear_combination (norm := ring) t^4*(9+8*t^4)^2*hs

/-- The two radicands exchanged by conjugating the square root of three. -/
theorem radicands {K : Type*} [Field K] [CharZero K] (u i : K)
    (hu : u^2=3) (hi : i^2= -1) :
    (8*u-12)*(1+i)^4=(-8*u-12)*(u-1)^4 ∧
    (1+i)^2 = -i*((u-1)*(-u-1)) := by
  constructor <;> ring_nf <;> simp only [show u^4=9 by linear_combination (u^2+3)*hu,
    show u^5=9*u by linear_combination u*(u^2+3)*hu,
    show i^3= -i by linear_combination i*hi,show i^4=1 by linear_combination (i^2-1)*hi,hu,hi] <;> ring

theorem octic {K : Type*} [Field K] [CharZero K] (a u : K) (ha : a^4=8*u-12)
    (hu : u^2=3) : a^8+24*a^4-48=0 := by
  linear_combination (a^4+8*u+12)*ha +64*hu

/-- The GCD that controls the geometric rank after a monomial substitution. -/
theorem rank_index (n : ℕ) : Nat.gcd (4*n) 360 = 4*Nat.gcd n 90 := by
  exact Nat.gcd_mul_left 4 n 90

theorem coprime_index (n : ℕ) (h : Nat.Coprime n 15) :
    Nat.gcd n 90=1 ∨ Nat.gcd n 90=2 := by
  have h9 : Nat.Coprime n 45 := by
    have h3 : Nat.Coprime n 3 := Nat.Coprime.coprime_dvd_right (by decide : 3∣15) h
    exact h3.mul_right h
  have hh : Nat.gcd n (2*45) = Nat.gcd n 2 := by
    exact Nat.Coprime.gcd_mul_right_cancel_right 2 h9.symm
  change Nat.gcd n (2*45)=1 ∨ Nat.gcd n (2*45)=2
  rw [hh]
  have dv := Nat.gcd_dvd_right n 2
  have lo := Nat.pos_of_dvd_of_pos dv (by decide)
  have hi := Nat.le_of_dvd (by decide) dv
  omega

#print axioms rank_formula
#print axioms real_section
#print axioms coprime_index
end OMA.QuarticSections
