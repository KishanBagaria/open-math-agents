import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.QuaternionAxes

-- Reuse the four-square reordering argument from the companion PrimeRotation.

private theorem norm_with_cross (p : ℕ) (hp : p.Prime) :
    ∃ a b c d : ℕ, 0<a ∧ 0<c ∧ a^2+b^2+c^2+d^2=p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have nonsq (n : ℕ) : n^2≠p := by
    intro eq
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨n,by simpa only [pow_two] using eq.symm⟩
  by_cases ab : 0<a ∧ 0<b
  · exact ⟨a,c,b,d,ab.1,ab.2,by omega⟩
  by_cases ac : 0<a ∧ 0<c
  · exact ⟨a,b,c,d,ac.1,ac.2,h⟩
  by_cases ad : 0<a ∧ 0<d
  · exact ⟨a,b,d,c,ad.1,ad.2,by omega⟩
  by_cases bc : 0<b ∧ 0<c
  · exact ⟨b,a,c,d,bc.1,bc.2,by omega⟩
  by_cases bd : 0<b ∧ 0<d
  · exact ⟨b,a,d,c,bd.1,bd.2,by omega⟩
  by_cases cd : 0<c ∧ 0<d
  · exact ⟨c,a,d,b,cd.1,cd.2,by omega⟩
  exfalso
  rcases Nat.eq_zero_or_pos a with ha|ha
  · rcases Nat.eq_zero_or_pos b with hb|hb
    · rcases Nat.eq_zero_or_pos c with hc|hc
      · exact nonsq d (by simpa [ha,hb,hc] using h)
      · have hd : d=0 := by omega
        exact nonsq c (by simpa [ha,hb,hd] using h)
    · have hc : c=0 := by omega
      have hd : d=0 := by omega
      exact nonsq b (by simpa [ha,hc,hd] using h)
  · have hb : b=0 := by omega
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    exact nonsq a (by simpa [hb,hc,hd] using h)


private theorem rotate (a b c d i j l : ℤ) :
    (a^2+b^2+c^2+d^2)^2*(i^2+j^2+l^2) =
    (i*(a^2+b^2-c^2-d^2)+j*(2*(b*c-a*d))+l*(2*(b*d+a*c)))^2+
    (i*(2*(b*c+a*d))+j*(a^2-b^2+c^2-d^2)+l*(2*(c*d-a*b)))^2+
    (i*(2*(b*d-a*c))+j*(2*(c*d+a*b))+l*(a^2-b^2-c^2+d^2))^2 := by ring

/-- At an odd prime a sum-of-three-squares representation with a unit coordinate
can be witnessed after multiplication by p² with a coordinate still prime to p. -/
theorem primitive_lift (p : ℕ) (hp : p.Prime) (po : 2<p)
    (i j l : ℤ) (unit : ¬(p:ℤ)∣l) :
    ∃ x y z : ℤ, (p:ℤ)^2*(i^2+j^2+l^2)=x^2+y^2+z^2 ∧ ¬(p:ℤ)∣x := by
  obtain ⟨a,b,c,d,ha,hc,hn⟩ := norm_with_cross p hp
  have nZ : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast hn
  let v : ℤ := i*((a:ℤ)^2+(b:ℤ)^2-(c:ℤ)^2-(d:ℤ)^2)+j*(2*((b:ℤ)*c-(a:ℤ)*d))
  let w : ℤ := 2*((b:ℤ)*d+(a:ℤ)*c)
  have pos : 0<w := by
    dsimp [w]
    have ap : (0:ℤ)<a := by exact_mod_cast ha
    have cp : (0:ℤ)<c := by exact_mod_cast hc
    nlinarith [Int.mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg d), mul_pos ap cp]
  have le : w≤p := by dsimp [w];nlinarith [sq_nonneg ((a:ℤ)-c), sq_nonneg ((b:ℤ)-d)]
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have ko : (p:ℤ)=2*(k:ℤ)+1 := by exact_mod_cast hk
  have lt : w<p := by dsimp [w] at le ⊢;omega

  have coeff : ¬ (p:ℤ) ∣ w := by
    intro hd
    exact (not_lt_of_ge (Int.le_of_dvd pos hd)) lt
  have two : ¬(p:ℤ)∣2 := by
    intro hd
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    omega
  have hpp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have some : (¬(p:ℤ)∣v+l*w) ∨ (¬(p:ℤ)∣v+(-l)*w) := by
    by_contra! bad
    have dvd := dvd_sub bad.1 bad.2
    have alg : v+l*w-(v+(-l)*w)=2*(l*w) := by ring
    rw [alg] at dvd
    rcases hpp.dvd_or_dvd dvd with t|t
    · exact two t
    · exact (hpp.dvd_or_dvd t).elim unit coeff
  rcases some with h|h
  · obtain eq := rotate a b c d i j l
    rw [nZ] at eq
    exact ⟨_,_,_,eq,h⟩
  · obtain eq := rotate a b c d i j (-l)
    rw [nZ,neg_sq] at eq
    exact ⟨_,_,_,eq,h⟩

theorem axes_disjoint (s t : ℕ) (hs : 0<s) (ht : 0<t) : 22*s^2 ≠ 43*t^2 := by
  intro eq
  have v := congrArg (fun n : ℕ => n.factorization 11) eq
  have v22 : (22:ℕ).factorization 11=1 := by
    rw [show 22=2*11 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(11:ℕ)∣2),
      (show Nat.Prime 11 by decide).factorization,Finsupp.single_eq_same,zero_add]
  have v43 : (43:ℕ).factorization 11=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  simp only [Nat.factorization_mul (by decide : (22:ℕ)≠0) (pow_ne_zero _ hs.ne'),
    Nat.factorization_mul (by decide : (43:ℕ)≠0) (pow_ne_zero _ ht.ne'),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,v22,v43] at v
  omega


theorem scaled_lift (p k : ℕ) (hp : p.Prime) (po : 2<p) (kp : 0<k)
    (i j l : ℤ) (unit : ¬(p:ℤ)∣l) :
    ∃ x y z : ℤ, ((p*k:ℕ):ℤ)^2*(i^2+j^2+l^2)=x^2+y^2+z^2 ∧ ¬((p*k:ℕ):ℤ)∣x := by
  obtain ⟨a,b,c,norm,nd⟩ := primitive_lift p hp po i j l unit
  have kpos : (0:ℤ)<k := by exact_mod_cast kp
  refine ⟨k*a,k*b,k*c,?_,?_⟩
  · push_cast
    linear_combination (k:ℤ)^2*norm
  · rintro ⟨r,hr⟩
    apply nd
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ (ne_of_gt kpos)
    push_cast at hr
    calc (k:ℤ)*a=((p:ℤ)*k)*r := hr
         _ = k*((p:ℤ)*r) := by ring

/-- A representation of either proposed exceptional norm at a scale with an odd
prime factor has another representation with some coordinate not divisible by the scale. -/
theorem outside_axes (m : ℕ) (p : ℕ) (hp : p.Prime) (po : 2<p) (pm : p∣m) (mp : 0<m)
    (d : ℕ) (hd : d=22 ∨ d=43) : ∃ x y z : ℤ, (d:ℤ)*(m:ℤ)^2=x^2+y^2+z^2 ∧ ¬(m:ℤ)∣x := by
  obtain ⟨k,rfl⟩ := pm
  have kp : 0<k := Nat.pos_of_mul_pos_left mp
  have two : ¬ (p:ℤ)∣2 := by intro h;have := Int.le_of_dvd (by decide : (0:ℤ)<2) h;omega
  obtain rfl|rfl := hd
  · obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 3 2 two
    exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩
  · by_cases three : (p:ℤ)∣3
    · have pe : p=3 := by have := Int.le_of_dvd (by decide : (0:ℤ)<3) three;omega
      have five : ¬ (p:ℤ)∣5 := by rw [pe];decide
      obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 3 5 five
      exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩
    · obtain ⟨x,y,z,e,nd⟩ := scaled_lift p k hp po kp 3 5 3 three
      exact ⟨x,y,z,by norm_num at e ⊢;linarith only [e],nd⟩

#print axioms outside_axes
#print axioms primitive_lift
#print axioms axes_disjoint
end OMA.QuaternionAxes
