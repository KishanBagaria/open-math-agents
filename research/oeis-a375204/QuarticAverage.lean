import Aubry
import QuarticGap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A quartic moment criterion for a short coordinate in three squares.

The external spectral input is the bound for the Hurwitz Hecke
operator on the invariant quartic harmonic. This file proves the geometric
and arithmetic implications of that bound and the corresponding moment identity.
The family index has cardinality p+1, with repetitions permitted. -/

namespace OMA.ThreeSquareQuartic
open OMA.S_oeis_a375204 OMA.ThreeSquareAubry
open scoped BigOperators

abbrev RPoint := ℝ × ℝ × ℝ
abbrev IPoint := ℤ × ℤ × ℤ

def norm (u : RPoint) : ℝ := u.1^2+u.2.1^2+u.2.2^2
def fourth (u : RPoint) : ℝ := u.1^4+u.2.1^4+u.2.2^4
noncomputable def harmonic (u : RPoint) : ℝ := fourth u-(3/5)*(norm u)^2
def Short (u : RPoint) : Prop :=
  6*u.1^2≤norm u ∨ 6*u.2.1^2≤norm u ∨ 6*u.2.2^2≤norm u

/-- Off the three short-coordinate regions, the fourth moment lies between
one third and one half of the squared norm squared. -/
theorem fourth_bounds (u : RPoint) (no : ¬ Short u) :
    (norm u)^2/3 ≤ fourth u ∧ fourth u ≤ (norm u)^2/2 := by
  obtain ⟨x,y,z⟩ := u
  dsimp [Short,norm] at no
  push Not at no
  let S := x^2+y^2+z^2
  change S^2/3 ≤ x^4+y^4+z^4 ∧ x^4+y^4+z^4 ≤ S^2/2
  obtain ⟨hx,hy,hz⟩ := no
  have a : 0≤6*x^2-S := by dsimp [S];linarith only [hx]
  have b : 0≤6*y^2-S := by dsimp [S];linarith only [hy]
  have c : 0≤6*z^2-S := by dsimp [S];linarith only [hz]
  constructor
  · dsimp [S]
    nlinarith only [sq_nonneg (x^2-y^2),sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2)]
  · have ab := mul_nonneg a b
    have bc := mul_nonneg b c
    have ca := mul_nonneg c a
    dsimp [S] at ab bc ca ⊢
    nlinarith only [ab,bc,ca]

/-- On the sphere of squared radius N, either the starting point has a short
coordinate, or a member of the finite family does. Only the
eigenvalue estimate and its exact quartic moment identity are required. -/
theorem finite_quartic (p : ℕ) (large : 29≤p) (N : ℝ) (pos : 0<N)
    (u : RPoint) (sphere : norm u=N) (points : Fin (p+1) → RPoint)
    (onSphere : ∀ i,norm (points i)=N) (lam : ℝ)
    (bound : |lam|≤2*Real.sqrt p)
    (moment : ∑ i,harmonic (points i)=lam*harmonic u) :
    Short u ∨ ∃ i,Short (points i) := by
  by_contra! no
  obtain ⟨base,images⟩ := no
  obtain ⟨low,hi⟩ := fourth_bounds u base
  rw [sphere] at low hi
  have hsize : |harmonic u| ≤ (4/15)*N^2 := by
    rw [abs_le,harmonic,sphere]
    constructor <;> nlinarith only [low,hi,sq_nonneg N]
  have den : 0<N^2 := sq_pos_of_pos pos
  have point (i : Fin (p+1)) : harmonic (points i)/N^2≤ -(1/10) := by
    have cap := (fourth_bounds _ (images i)).2
    rw [onSphere i] at cap
    rw [harmonic,onSphere i]
    apply (div_le_iff₀ den).mpr
    linarith only [cap]
  have hv : |harmonic u/N^2|≤4/15 := by
    rw [abs_div,abs_of_pos den]
    exact (div_le_iff₀ den).mpr hsize
  apply OMA.HurwitzRotation.neighbor_gap large _ point hv bound
  simp only [div_eq_mul_inv,←Finset.sum_mul,moment]
  ring

def castPoint (v : IPoint) : RPoint := (v.1,v.2.1,v.2.2)
def iNorm (v : IPoint) : ℤ := v.1^2+v.2.1^2+v.2.2^2

private theorem cast_norm (v : IPoint) : norm (castPoint v)=(iNorm v:ℝ) := by
  simp [norm,iNorm,castPoint]

private theorem least_le (n : ℕ) (x y z : ℤ) (eq : (n:ℤ)=x^2+y^2+z^2)
    (small : 6*x^2≤n) : 6*(a n).toNat^2≤n := by
  classical
  have e : (n:ℤ)=(x.natAbs:ℤ)^2+y^2+z^2 := by simpa [Int.natCast_natAbs] using eq
  have ex : ∃ i:ℕ,∃ v w:ℤ,(n:ℤ)=(i:ℤ)^2+v^2+w^2 := ⟨x.natAbs,y,z,e⟩
  have cap := Nat.find_min' ex (show ∃ v w:ℤ,(n:ℤ)=(x.natAbs:ℤ)^2+v^2+w^2 from ⟨y,z,e⟩)
  have sn : 6*x.natAbs^2≤n := by
    exact_mod_cast (show 6*(x.natAbs:ℤ)^2≤n by simpa [Int.natCast_natAbs] using small)
  rw [a,dif_pos ex,Int.toNat_natCast]
  exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left cap 2)).trans sn

private theorem short_lifts (n : ℕ) (v : IPoint) (on : iNorm v=n) (h : Short (castPoint v)) :
    6*(a n).toNat^2≤n := by
  rw [Short,cast_norm,on] at h
  obtain ⟨x,y,z⟩ := v
  change x^2+y^2+z^2=(n:ℤ) at on
  dsimp [castPoint] at h
  rcases h with h|h|h
  · apply least_le n x y z on.symm
    exact_mod_cast h
  · apply least_le n y x z (by linarith only [on])
    exact_mod_cast h
  · apply least_le n z x y (by linarith only [on])
    exact_mod_cast h

/-- The consequent for the actual least-coordinate sequence. The hypothesis
supplies the integral norm-p neighbors, quartic identity and spectral bound.
Unrepresentable values are included through the sequence's natural-height convention. -/
theorem large_prime_square_of_hecke (p : ℕ) (large : 29≤p)
    (hecke : ∀ v : IPoint, ∃ pts : Fin (p+1) → IPoint, ∃ lam : ℝ,
      (∀ i, iNorm (pts i)=(p:ℤ)^2*iNorm v) ∧
      |lam|≤2*Real.sqrt p ∧
      (∑ i,harmonic (castPoint (pts i)))=lam*
        harmonic (castPoint ((p:ℤ)*v.1,(p:ℤ)*v.2.1,(p:ℤ)*v.2.2))) (n : ℕ) :
    6*(a (p^2*n)).toNat^2≤p^2*n := by
  classical
  by_cases ex : ∃ i:ℕ,∃ y z:ℤ,((p^2*n:ℕ):ℤ)=(i:ℤ)^2+y^2+z^2
  · by_cases nz : n=0
    · subst n;simp only [mul_zero];exact least_le 0 0 0 0 (by norm_num) (by norm_num)
    obtain ⟨i,j,k,e⟩ := ex
    obtain ⟨x,y,z,ve⟩ := descend (n:ℤ) p (by omega) i j k (by exact_mod_cast e)
    let v : IPoint := (x,y,z)
    let u : IPoint := ((p:ℤ)*x,(p:ℤ)*y,(p:ℤ)*z)
    have nv : iNorm v=n := ve.symm
    have nu : iNorm u=(p^2*n:ℕ) := by dsimp [iNorm,u];linear_combination -(p:ℤ)^2*ve
    obtain ⟨pts,lam,on,bound,moment⟩ := hecke v
    have ni (i) : iNorm (pts i)=(p^2*n:ℕ) := by rw [on i,nv];push_cast;rfl
    have lifted (w : IPoint) (h : iNorm w=(p^2*n:ℕ)) : norm (castPoint w)=(p^2*n:ℕ) := by
      rw [cast_norm,h];norm_cast
    have pos : 0<((p^2*n:ℕ):ℝ) := by
      have h : 0<p^2*n := by positivity
      exact_mod_cast h
    rcases finite_quartic p large _ pos _ (lifted u nu) (fun i => castPoint (pts i))
      (fun i => lifted _ (ni i)) lam bound moment with h|⟨i,h⟩
    · exact short_lifts _ _ nu h
    · exact short_lifts _ _ (ni i) h
  · rw [a,dif_neg ex];simp

#print axioms finite_quartic
#print axioms large_prime_square_of_hecke
end OMA.ThreeSquareQuartic
