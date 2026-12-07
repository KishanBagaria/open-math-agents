import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace OMA.SunGaussian

private theorem five_shape (n : ℕ) (hn : n%8=5) (rep : ∃ a b : ℕ, n=a^2+b^2) :
    ∃ a b : ℤ, (n:ℤ)=(2*a+1)^2+(4*b+2)^2 := by
  obtain ⟨a,b,h⟩ := rep
  have mod8 : (a^2+b^2)%8=5 := by simpa [h] using hn
  have modulus : (a%8)^2+(b%8)^2 ≡ 5 [MOD 8] := by
    simpa [Nat.ModEq,Nat.add_mod,Nat.pow_mod] using mod8
  have table : ∀ a b : Fin 8, (a.val^2+b.val^2)%8=5 →
        (a.val%2=1 ∧ b.val%4=2) ∨ (b.val%2=1 ∧ a.val%4=2) := by decide
  have shape := table ⟨_,Nat.mod_lt a (by decide)⟩ ⟨_,Nat.mod_lt b (by decide)⟩ modulus
  change ((a%8)%2=1 ∧ (b%8)%4=2) ∨ ((b%8)%2=1 ∧ (a%8)%4=2) at shape
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2∣8), Nat.mod_mod_of_dvd _ (by decide : 4∣8)] at shape
  have H : (n:ℤ)=(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast h
  rcases shape with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · refine ⟨(a:ℤ)/2,(b:ℤ)/4,?_⟩
    rw [show 2*((a:ℤ)/2)+1=a by omega,show 4*((b:ℤ)/4)+2=b by omega]; exact H
  · refine ⟨(b:ℤ)/2,(a:ℤ)/4,?_⟩
    rw [show 2*((b:ℤ)/2)+1=b by omega,show 4*((a:ℤ)/4)+2=a by omega, add_comm]; exact H

/-- The product of two binary norms congruent to 5 modulo 8 is represented
by the binary quadratic form of discriminant −256. -/
theorem gaussian_product (r s : ℕ) (hr : r%8=5) (hs : s%8=5)
    (R : ∃ a b : ℕ, r=a^2+b^2) (S : ∃ a b : ℕ, s=a^2+b^2) :
    ∃ x y : ℤ, ((r*s:ℕ):ℤ)=x^2+64*y^2 := by
  obtain ⟨a,b,ha⟩ := five_shape r hr R
  obtain ⟨c,d,hc⟩ := five_shape s hs S
  let A:=2*a+1; let B:=4*b+2; let C:=2*c+1; let D:=4*d+2
  have H₁ : A*D=4*(2*a*d+a+d)+2 := by dsimp [A,D]; ring
  have H₂ : B*C=4*(2*b*c+b+c)+2 := by dsimp [B,C]; ring
  change (r:ℤ)=A^2+B^2 at ha
  change (s:ℤ)=C^2+D^2 at hc
  push_cast
  rw [ha,hc]
  by_cases sign : 8 ∣ A*D+B*C
  · obtain ⟨y,hy⟩ := sign
    exact ⟨A*C-B*D,y,by linear_combination ((A*D+B*C)+8*y)*hy⟩
  · obtain ⟨y,hy⟩ : 8 ∣ A*D-B*C := by omega
    exact ⟨A*C+B*D,y,by linear_combination ((A*D-B*C)+8*y)*hy⟩

/-- Among binary norms congruent to 1 modulo 8 a single prime divisor
congruent to 5 modulo 8 forces the smaller binary form. -/
theorem five_prime_factor {n p : ℕ} (hn : n%8=1) (hp : p.Prime) (hp5 : p%8=5)
    (hd : p∣n) (rep : ∃ a b : ℕ, n=a^2+b^2) :
    ∃ x y : ℤ, (n:ℤ)=x^2+64*y^2 := by
  obtain ⟨m,rfl⟩ := hd
  have m0 : m≠0 := by rintro rfl; simp at hn
  have m5 : m%8=5 := by rw [Nat.mul_mod,hp5] at hn; omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := Nat.Prime.sq_add_sq (show p%4≠3 by omega)
  apply gaussian_product p m hp5 m5 ⟨a,b,h.symm⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hqm hq3
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hq' : q ∈ (p*m).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq,dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqm) _,Nat.mul_ne_zero hp.ne_zero m0⟩
  have E := Nat.eq_sq_add_sq_iff.mp rep q hq' hq3
  let : Fact q.Prime := ⟨hq⟩
  have nd : ¬q∣p := fun d => (hp.eq_one_or_self_of_dvd _ d).elim hq.ne_one (by intro eq; subst q; omega)
  simpa [padicValNat.mul hp.ne_zero m0,padicValNat.eq_zero_of_not_dvd nd] using E

theorem fixed_form_of_five_prime {n p : ℕ} (hn : n%8=1) (hp : p.Prime)
    (hp5 : p%8=5) (hd : p∣n) (rep : ∃ a b : ℕ, n=a^2+b^2) :
    ∃ w y z : ℤ, (n:ℤ)=w^2+32*y^2+32*z^2 := by
  obtain ⟨w,y,H⟩ := five_prime_factor hn hp hp5 hd rep
  exact ⟨w,y,y,by linarith only [H]⟩
end OMA.SunGaussian
#print axioms OMA.SunGaussian.five_prime_factor
