import Lean

namespace OMA.TotientDivisorIteration

/-- All lifts of the named residue satisfy Y. -/
def Cylinder (Y : Int → Prop) (j : Nat) (r : Int) : Prop :=
  ∀ t : Int, Y (r + 2^j*t)

private theorem dyadic_split (j : Nat) (r : Int) :
    (2:Int)^j ∣ r ∨ ∃ a : Nat, ∃ u : Int, a < j ∧ u%2=1 ∧ r=2^a*u := by
  induction j generalizing r with
  | zero => exact Or.inl (by simp)
  | succ j ih =>
    by_cases e : r%2=1
    · exact Or.inr ⟨0,r,by omega,e,by simp⟩
    have h : r=2*(r/2) := by omega
    rcases ih (r/2) with ⟨b,hb⟩ | ⟨a,u,ha,hu,he⟩
    · exact Or.inl ⟨b,by rw [h,hb,Int.pow_succ];grind +ring⟩
    · exact Or.inr ⟨a+1,u,by omega,hu,by rw [h,he,Int.pow_succ];grind +ring⟩

private theorem odd_inverse (c : Int) (hc : c%2=1) (k : Nat) :
    ∃ v q : Int, c*v=1+2^k*q := by
  induction k with
  | zero => exact ⟨0,-1,by simp⟩
  | succ k ih =>
    obtain ⟨v,q,h⟩ := ih
    have hb : 1-c=2*((1-c)/2) := by omega
    refine ⟨v-2^k*q,q*((1-c)/2),?_⟩
    rw [Int.mul_sub,h,Int.pow_succ]
    grind +ring

/-- An odd factor in a progression step can be removed modulo a power of two. -/
theorem odd_slope_covers {Y : Int → Prop} {k j : Nat} {r c : Int}
    (periodic : ∀ x t : Int, Y x → Y (x+2^k*t)) (hc : c%2=1)
    (h : ∀ t : Int, Y (r+2^j*(c*t))) : Cylinder Y j r := by
  obtain ⟨v,q,e⟩ := odd_inverse c hc k
  intro t
  have hi := periodic _ (-(2^j)*q*t) (h (v*t))
  have eq : r+2^j*(c*(v*t))+2^k*(-(2^j)*q*t) = r+2^j*t := by
    rw [← Int.mul_assoc c v t,e]
    grind +ring
  exact eq ▸ hi

/-- The coefficient for a semiprime with exponent a+1 at 2. -/
def coefficient (a : Nat) : Int := 3 * 2^a - 1

private theorem branch {Y : Int → Prop} {a d : Nat} {u : Int}
    (step : ∀ a : Nat, ∀ w : Int, w%2=1 → Y (2^(a+1)*w) → Y (coefficient a*(w+1)))
    (hd : 0<d) (hu : u%2=1)
    (h : Cylinder Y (a+1+d) (2^(a+1)*u)) :
    ∀ t : Int, Y (coefficient a*(u+1)+2^d*(coefficient a*t)) := by
  obtain ⟨e,rfl⟩ : ∃ e, d=e+1 := ⟨d-1,by omega⟩
  intro t
  have odd : (u+2^(e+1)*t)%2=1 := by
    rw [Int.pow_succ]
    have : (2:Int)^e*2*t=2*(2^e*t) := by grind +ring
    rw [this];omega
  have member := h t
  rw [Int.pow_add (2:Int) (a+1) (e+1)] at member
  have eq : 2^(a+1)*u+2^(a+1)*2^(e+1)*t = 2^(a+1)*(u+2^(e+1)*t) := by grind +ring
  have output := step a _ odd (eq ▸ member)
  have final : coefficient a*(u+2^(e+1)*t+1) =
      coefficient a*(u+1)+2^(e+1)*(coefficient a*t) := by grind +ring
  exact final ▸ output

/-- A nonempty periodic set of even integers closed under the projected
semiprime transitions for the totient–divisor map contains zero. -/
theorem closed_even_reaches_zero {Y : Int → Prop} {k : Nat}
    (periodic : ∀ x t : Int, Y x → Y (x+2^k*t))
    (even : ∀ x : Int, Y x → x%2=0)
    (step : ∀ a : Nat, ∀ w : Int, w%2=1 → Y (2^(a+1)*w) → Y (coefficient a*(w+1)))
    (nonempty : ∃ x, Y x) : Y 0 := by
  have descent : ∀ j : Nat, ∀ r : Int, Cylinder Y j r → Y 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have zeroC (s : Int) (hc : Cylinder Y j s) (h : (2:Int)^j ∣ s) : Y 0 := by
        obtain ⟨z,rfl⟩ := h
        have eq : (2:Int)^j*z+2^j*(-z)=0 := by grind +ring
        exact eq ▸ hc (-z)
      have shrink (a : Nat) (u : Int) (hp : 1≤a) (hj : a+1<j) (hu : u%2=1)
          (hc : Cylinder Y j (2^(a+1)*u)) : Y 0 := by
        let d := j-(a+1)
        have hsum : a+1+d=j := by dsimp [d];omega
        have pred : ∃ b, a=b+1 := ⟨a-1,by omega⟩
        obtain ⟨b,hb⟩ := pred
        have odd : coefficient a%2=1 := by
          rw [coefficient,hb,Int.pow_succ]
          have : 3*((2:Int)^b*2)-1=2*(3*2^b)-1 := by grind +ring
          rw [this];omega
        have prod := branch step (by dsimp [d];omega : 0<d) hu (hsum.symm ▸ hc)
        exact ih d (by dsimp [d];omega) _ (odd_slope_covers periodic odd prod)
      have four (s : Int) (hs : s%4=0) (hc : Cylinder Y j s) : Y 0 := by
        rcases dyadic_split j s with hd | ⟨b,u,hj,hu,he⟩
        · exact zeroC _ hc hd
        · cases b with
          | zero => simp at he;omega
          | succ a =>
            cases a with
            | zero => simp at he;omega
            | succ a => exact shrink (a+1) u (by omega) hj hu (he ▸ hc)
      intro r hc
      rcases dyadic_split j r with hd | ⟨b,u,hj,hu,he⟩
      · exact zeroC _ hc hd
      · cases b with
        | zero =>
          have mem : Y r := by simpa using hc 0
          have := even r mem
          simp at he
          omega
        | succ a =>
          cases a with
          | succ a => exact shrink (a+1) u (by omega) hj hu (he ▸ hc)
          | zero =>
            let d := j-1
            have hsum : 0+1+d=j := by dsimp [d];omega
            have cov : Cylinder Y (0+1+d) (2^(0+1)*u) := hsum.symm ▸ (he ▸ hc)
            have prod := branch step (by dsimp [d];omega : 0<d) hu cov
            apply four (2*(u+1)) (by omega)
            intro t
            have h := prod t
            have pe : (2:Int)^j = 2^d*2 := by rw [← hsum, show 0+1+d=d+1 by omega,Int.pow_succ]
            rw [pe]
            have cc : coefficient 0=2 := by decide
            rw [cc] at h
            have eq : 2*(u+1)+2^d*(2*t)=2*(u+1)+2^d*2*t := by grind +ring
            exact eq ▸ h
  obtain ⟨r,hr⟩ := nonempty
  exact descent k r (fun t => periodic r t hr)

end OMA.TotientDivisorIteration
