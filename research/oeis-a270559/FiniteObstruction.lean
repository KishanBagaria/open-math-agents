import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.QuarticWitness

private theorem good_product (ps : List ℕ)
    (h : ∀ p∈ps, p%8=1 ∨ p%8=3) : ps.prod%8=1 ∨ ps.prod%8=3 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have tail := ih (fun q hq => h q (by simp [hq]))
    have head := h p (by simp)
    rw [List.prod_cons,Nat.mul_mod]
    rcases head with e|e <;> rcases tail with f|f <;> rw [e,f] <;> decide

/-- At least one prime congruent to five or seven modulo eight is coprime
to any prescribed positive modulus. -/
theorem fresh_prime (d : ℕ) (hd : 0<d) :
    ∃ p : ℕ, p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ ¬ p∣d := by
  let N := 8*d-1
  have v : N+1=8*d := by dsimp [N];omega
  have res : N%8=7 := by omega
  have nz : N≠0 := by omega
  have bad : ∃ p∈N.primeFactorsList, p%8=5 ∨ p%8=7 := by
    by_contra! none
    have ok (p : ℕ) (h : p∈N.primeFactorsList) : p%8=1 ∨ p%8=3 := by
      have dvd := Nat.dvd_of_mem_primeFactorsList h
      have odd : ¬2∣p := fun dp => by have hh := dp.trans dvd; omega
      have no := none p h
      omega
    have impossible := good_product _ ok
    rw [Nat.prod_primeFactorsList nz] at impossible
    omega
  obtain ⟨p,hp,residue⟩ := bad
  have prime := Nat.prime_of_mem_primeFactorsList hp
  refine ⟨p,prime,residue,?_⟩
  intro divides
  have a : p∣N := Nat.dvd_of_mem_primeFactorsList hp
  have b : p∣N+1 := v ▸ dvd_mul_of_dvd_right divides 8
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right a).mpr b)

private theorem norm_divisibility {p A B : ℕ} (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (h : p∣A^2+2*B^2) : p^2∣A^2+2*B^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at eq
  have notSq : ¬IsSquare (-2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have bz : (B : ZMod p)=0 := by
    by_contra b
    apply notSq
    refine ⟨(A:ZMod p)/(B:ZMod p),?_⟩
    field_simp
    linear_combination -eq
  have az : (A:ZMod p)=0 := by
    rw [bz] at eq
    simpa using eq
  have da := (ZMod.natCast_eq_zero_iff _ _).mp az
  have db := (ZMod.natCast_eq_zero_iff _ _).mp bz
  exact dvd_add (pow_dvd_pow_of_dvd da 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db 2) _)

private def offset (p : ℕ) := (p^2-1)/8 + p

private theorem offset_identity {p : ℕ} (hr : p%8=5 ∨ p%8=7) :
    8*offset p+1=p^2+8*p := by
  have sq : p^2%8=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases hr with e|e <;> rw [e]
  dsimp [offset]
  omega

private theorem blocks_one {p n s y z : ℕ} (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (h : n≡s+offset p [MOD p^2]) : n≠s+y^2+z*(z+1)/2 := by
  intro en
  rw [en,Nat.add_assoc] at h
  have s1 := Nat.ModEq.add_left_cancel' s h
  have s8 := (s1.mul_left 8).add_right 1
  have tri := Nat.mul_div_cancel' (Nat.even_mul_succ_self z).two_dvd
  have eq : 8*(y^2+z*(z+1)/2)+1=(2*z+1)^2+2*(2*y)^2 := by nlinarith only [tri]
  rw [eq,offset_identity hr] at s8
  have dp : p∣p^2 := by exact dvd_pow_self _ (by decide : 2≠0)
  have da := (s8.dvd_iff dp).mpr (dvd_add dp (dvd_mul_left p 8))
  have strong := norm_divisibility hp hr da
  have cb := (s8.dvd_iff (dvd_refl _)).mp strong
  have one := (Nat.dvd_add_iff_right (dvd_refl (p^2))).mpr cb
  rw [pow_two,Nat.mul_comm 8 p] at one
  have e := Nat.dvd_of_mul_dvd_mul_left hp.pos one
  have p2 : p∣2 := (hp.dvd_of_dvd_pow (n:=3) (by exact e : p∣2^3))
  have := Nat.le_of_dvd (by decide : 0<2) p2
  omega

/-- Any finite collection of shifts of square-plus-triangular numbers misses
a complete arithmetic progression. The conclusion even permits z=0. -/
theorem finite_offsets (S : Finset ℕ) : ∃ a d : ℕ, 0<d ∧
    ∀ n : ℕ, n≡a [MOD d] → ∀ s∈S, ∀ y z : ℕ, n≠s+y^2+z*(z+1)/2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,by simp⟩
  | @insert s S hs ih =>
    obtain ⟨a,d,hd,old⟩ := ih
    obtain ⟨p,hp,hr,nd⟩ := fresh_prime d hd
    have cop := (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right 2
    obtain ⟨b,bd,bp⟩ := Nat.chineseRemainder cop a (s+offset p)
    refine ⟨b,d*(p^2),Nat.mul_pos hd (pow_pos hp.pos _),?_⟩
    intro n hn t ht y z
    rcases Finset.mem_insert.mp ht with rfl | mem
    · exact blocks_one hp hr ((hn.of_mul_left d).trans bp)
    · exact old n ((hn.of_mul_right _).trans bd) t mem y z

private theorem quartic_nonneg (x : ℤ) : 0≤x^4+x^3 := by
  rw [show x^4+x^3=x^2*(x*(x+1)) by ring]
  apply mul_nonneg (sq_nonneg _)
  by_cases h : 0≤x
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The finite-witness obstruction directly in the OEIS integer convention. -/
theorem finite_quartic_witnesses (X : Finset ℤ) : ∃ a d : ℕ, 0<d ∧
    ∀ n : ℕ, n≡a [MOD d] → ∀ x∈X, ∀ y z : ℕ,
      (n : ℤ) ≠ x^4+x^3+(y:ℤ)^2+(z*(z+1)/2:ℕ) := by
  obtain ⟨a,d,hd,block⟩ := finite_offsets (X.image fun x => (x^4+x^3).toNat)
  refine ⟨a,d,hd,?_⟩
  intro n hn x hx y z eq
  have h := block n hn _ (Finset.mem_image_of_mem _ hx) y z
  apply h
  exact_mod_cast (by simpa only [Int.toNat_of_nonneg (quartic_nonneg x)] using eq :
    (n:ℤ)=((x^4+x^3).toNat:ℤ)+(y:ℤ)^2+(z*(z+1)/2:ℕ))

end OMA.QuarticWitness
