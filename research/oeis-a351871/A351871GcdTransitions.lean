import Lean
/-!
# Which adjacent gcds can occur in the A351871 recurrence?

Positive integers g and h can occur as consecutive gcds exactly when
g is coprime to h / gcd(g,h). Equivalently, for each prime already
dividing g, its exponent in h cannot exceed its exponent in g.

The construction attains the least possible middle term, lcm(g,h),
and allows the first term to exceed any prescribed bound.
-/
namespace OMA.S_oeis_a351871
def st (x y : Nat) : Nat → Nat × Nat
  | 0 => (x, y)
  | k + 1 =>
    ((st x y k).2,
      Nat.gcd (st x y k).1 (st x y k).2 + ((st x y k).1 + (st x y k).2) / Nat.gcd (st x y k).1 (st x y k).2)

/-- `term x y k = a(k+1)`. -/
def term (x y k : Nat) : Nat := (st x y k).1

end OMA.S_oeis_a351871
namespace OMA.A351871Transitions
open OMA.S_oeis_a351871

/-- A prime already dividing the first gcd cannot gain a power at the next step. -/
theorem necessary {g h x y : Nat} (hg : 0<g) (first : x.gcd y=g)
    (second : y.gcd (g+(x+y)/g)=h) : g.gcd (h/(g.gcd h))=1 := by
  let k := g.gcd h
  let r := h/k
  have kp : 0<k := Nat.gcd_pos_of_pos_left _ hg
  have kr : k*r=h := Nat.mul_div_cancel' (Nat.gcd_dvd_right g h)
  obtain ⟨u,hu⟩ := first ▸ Nat.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := first ▸ Nat.gcd_dvd_right x y
  have cop : u.gcd v=1 := by
    rw [hu,hv,Nat.gcd_mul_left] at first
    exact Nat.eq_of_mul_eq_mul_left hg (by rwa [Nat.mul_one])
  have hy : h ∣ g*v := by rw [←hv,←second]; exact Nat.gcd_dvd_left ..
  have hz : h ∣ g+(u+v) := by
    have z := Nat.gcd_dvd_right y (g+(x+y)/g)
    rwa [second,hu,hv,←Nat.mul_add,Nat.mul_div_cancel_left _ hg] at z
  have rv : r ∣ v := by
    apply Nat.dvd_of_mul_dvd_mul_left kp
    have z := Nat.dvd_gcd hy (Nat.dvd_mul_right h v)
    rwa [Nat.gcd_mul_right,kr] at *
  let d := g.gcd r
  have dg : d ∣ g := Nat.gcd_dvd_left ..
  have dr : d ∣ r := Nat.gcd_dvd_right ..
  have dv : d ∣ v := Nat.dvd_trans dr rv
  have dh : d ∣ h := by rw [←kr]; exact Nat.dvd_mul_left_of_dvd dr k
  have du : d ∣ u := (Nat.dvd_add_iff_left dv).mpr ((Nat.dvd_add_iff_right dg).mpr (Nat.dvd_trans dh hz))
  exact Nat.eq_one_of_dvd_one (cop ▸ Nat.dvd_gcd du dv)

/-- Every possible middle term is divisible by the least common multiple of the two gcds. -/
theorem lcm_dvd_middle {g h x y z : Nat} (first : x.gcd y=g) (second : y.gcd z=h) :
    g.lcm h ∣ y := Nat.lcm_dvd (first ▸ Nat.gcd_dvd_right x y) (second ▸ Nat.gcd_dvd_left y z)

/-- Every admissible pair of gcds can start at arbitrarily large first terms, with
middle term exactly their least common multiple. -/
theorem construct {g h : Nat} (hg : 0<g) (hh : 0<h) (allowed : g.gcd (h/(g.gcd h))=1)
    (B : Nat) : ∃ x, B<x ∧ x.gcd (g.lcm h)=g ∧
      (g.lcm h).gcd (g+(x+g.lcm h)/g)=h := by
  let k := g.gcd h
  let r := h/k
  let s := g/k
  have kp : 0<k := Nat.gcd_pos_of_pos_left _ hg
  have kr : k*r=h := Nat.mul_div_cancel' (Nat.gcd_dvd_right g h)
  have ks : k*s=g := Nat.mul_div_cancel' (Nat.gcd_dvd_left g h)
  have sr : g*r=h*s := by rw [←ks,←kr]; grind
  have mid : g.lcm h=g*r := by
    apply Nat.eq_of_mul_eq_mul_left kp
    change g.gcd h * g.lcm h = _
    rw [Nat.gcd_mul_lcm, ←kr]; grind
  let w := g+r+B+1
  let t := 1+g*w
  let u := h*t-g-r
  have lower : g+r+B<h*t := by
    have z := Nat.le_mul_of_pos_left w hg
    have z' := Nat.le_mul_of_pos_left t hh
    dsimp only [w,t] at z z' ⊢; omega
  have sum : g+(u+r)=h*t := by dsimp only [u]; omega
  have gt : B<u := by dsimp only [u]; omega
  have cop : u.gcd r=1 := by
    let d := u.gcd r
    have du : d ∣ u := Nat.gcd_dvd_left ..
    have dr : d ∣ r := Nat.gcd_dvd_right ..
    have dh : d ∣ h := by rw [←kr]; exact Nat.dvd_mul_left_of_dvd dr k
    have div := Nat.dvd_mul_right_of_dvd dh t
    rw [←sum] at div
    have dg : d ∣ g := (Nat.dvd_add_iff_left (Nat.dvd_add du dr)).mpr div
    exact Nat.eq_one_of_dvd_one (allowed ▸ Nat.dvd_gcd dg dr)
  have st : s.gcd t=1 := by
    let d := s.gcd t
    have ds : d ∣ s := Nat.gcd_dvd_left ..
    have dt : d ∣ t := Nat.gcd_dvd_right ..
    have dg : d ∣ g := by rw [←ks]; exact Nat.dvd_mul_left_of_dvd ds k
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd dg w)).mpr dt)
  refine ⟨g*u,Nat.lt_of_lt_of_le gt (Nat.le_mul_of_pos_left u hg),?_,?_⟩
  · rw [mid,Nat.gcd_mul_left,cop,Nat.mul_one]
  · rw [mid,←Nat.mul_add,Nat.mul_div_cancel_left _ hg,sum,sr,Nat.gcd_mul_left,st,Nat.mul_one]

/-- Classification of the first two consecutive gcds in the original A351871 recurrence. -/
theorem consecutive_gcd_iff {g h : Nat} (hg : 0<g) (hh : 0<h) :
    (∃ x y : Nat, 0<x ∧ 0<y ∧ (term x y 0).gcd (term x y 1)=g ∧
      (term x y 1).gcd (term x y 2)=h) ↔ g.gcd (h/(g.gcd h))=1 := by
  change (∃ x y : Nat, 0<x ∧ 0<y ∧ x.gcd y=g ∧ y.gcd (x.gcd y+(x+y)/x.gcd y)=h) ↔ _
  constructor
  · intro ⟨x,y,_,_,first,second⟩
    rw [first] at second
    exact necessary hg first second
  · intro allowed
    obtain ⟨x,hx,first,second⟩ := construct hg hh allowed 0
    have yp : 0<g.lcm h := Nat.lcm_pos hg hh
    exact ⟨x,g.lcm h,hx,yp,first,by rwa [first]⟩

end OMA.A351871Transitions

#print axioms OMA.A351871Transitions.consecutive_gcd_iff
#print axioms OMA.A351871Transitions.construct
