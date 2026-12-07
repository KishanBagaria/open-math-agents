import SectionRanks
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Fintype.Card

/-! The finite character identity for the quartic–Mordell surface, together with the
two exceptional prime-power lifting permutations. -/
namespace OMA.QuarticLocal
open Finset OMA.QuarticSections

/-- Action on h^j(α), and on its quotient modulo the sign of α. -/
def rootAction (m : ℕ) [NeZero m] (g : G) (j : Fin m) : Fin m :=
  Fin.ofNat m (g.val%8+(if g.val<8 then 1 else 3)*j.val)

def fixed (m : ℕ) [NeZero m] (g : G) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => rootAction m g j=j)).card

theorem trace_factor :
    ∀g:G, tr g = signI g + signS g + (fixed 8 g:ℤ) - (fixed 4 g:ℤ) := by decide +kernel

theorem roots_form_actions :
    (∀g h:G,∀j:Fin 8,rootAction 8 (mul g h) j=rootAction 8 g (rootAction 8 h j)) ∧
    (∀g h:G,∀j:Fin 4,rootAction 4 (mul g h) j=rootAction 4 g (rootAction 4 h j)) := by decide +kernel

def cyclicRank (g : G) : ℕ :=
  if g=0 then 6 else if g∈evenRef then 3 else
   (if signI g=1 then 1 else 0)+(if signS g=1 then 1 else 0)
def frequency (f : G→ℤ) (v : ℤ) := (Finset.univ.filter (fun g => f g=v)).card

theorem distributions :
    (frequency tr (-2),frequency tr 0,frequency tr 2,frequency tr 6)=(5,8,2,1) ∧
    (frequency (fun g => (cyclicRank g:ℤ)) 0,frequency (fun g => (cyclicRank g:ℤ)) 1,
      frequency (fun g => (cyclicRank g:ℤ)) 2,frequency (fun g => (cyclicRank g:ℤ)) 3,
      frequency (fun g => (cyclicRank g:ℤ)) 6)=(4,4,3,4,1) := by decide +kernel

theorem unipotent_factor (p k : ℕ) (v : ZMod (p^k)) : IsUnit (1+(p:ZMod (p^k))*v) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨k, ?_⟩
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

def liftTwo {R : Type*} [CommRing R] (x:R) : R := 3*x+6*x^2+4*x^3
def liftThree {R : Type*} [CommRing R] (x:R) : R := x+3*x^2+3*x^3

theorem local_expansions {R : Type*} [CommRing R] (s a b : R) :
    (1+2*s)^3=1+2*liftTwo s ∧
    (1+3*s)^3-((3*b)^2+(3*a)^4+1)=9*(liftThree s-b^2-9*a^4) := by
  constructor <;> simp only [liftTwo, liftThree] <;> ring

theorem liftTwo_bijective (k : ℕ) : Function.Bijective (liftTwo : ZMod (2^k)→_) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have hu := unipotent_factor 2 k (1+3*(x+y)+2*(x^2+x*y+y^2))
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  rw [zero_mul]
  calc (x-y)*(1+(2:ℕ)*(1+3*(x+y)+2*(x^2+x*y+y^2))) = liftTwo x-liftTwo y := by unfold liftTwo;push_cast;ring
       _ = 0 := sub_eq_zero.mpr h

theorem liftThree_bijective (k : ℕ) : Function.Bijective (liftThree : ZMod (3^k)→_) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have hu := unipotent_factor 3 k (x+y+x^2+x*y+y^2)
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  rw [zero_mul]
  calc (x-y)*(1+(3:ℕ)*(x+y+x^2+x*y+y^2)) = liftThree x-liftThree y := by unfold liftThree;push_cast;ring
       _ = 0 := sub_eq_zero.mpr h

#print axioms trace_factor
#print axioms distributions
#print axioms liftTwo_bijective
#print axioms liftThree_bijective
end OMA.QuarticLocal
