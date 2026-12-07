import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CubeRecordTransfer
variable {G : Type*} [AddCommGroup G]

def Comparable (f : G → ℕ) (K : ℕ) (u : G) : Prop :=
  ∀ z, f z ≤ K * f (z+u) ∧ f (z+u) ≤ K * f z

def addTwo (f : G → ℕ) (a b z : G) : ℕ :=
  f z + f (z+a) + f (z+b) + f (z+a+b)

theorem comparable_add {f : G → ℕ} {K L : ℕ} {u v : G}
    (hu : Comparable f K u) (hv : Comparable f L v) :
    Comparable f (K*L) (u+v) := by
  intro z
  obtain ⟨a,b⟩ := hu z
  obtain ⟨c,d⟩ := hv (z+u)
  rw [add_assoc] at c d
  constructor
  · exact a.trans ((Nat.mul_le_mul_left K c).trans_eq (by ring))
  · exact d.trans ((Nat.mul_le_mul_left L b).trans_eq (by ring))

theorem comparable_neg {f : G → ℕ} {K : ℕ} {u : G}
    (h : Comparable f K u) : Comparable f K (-u) := by
  intro z
  obtain ⟨a,b⟩ := h (z+ -u)
  rw [show z + -u + u = z by abel] at a b
  exact ⟨b,a⟩

/-- Two pure-class witnesses alone give a uniform factor of two. -/
theorem two_pure (f : G → ℕ) (r : G) (order : r+r+r=0) :
    Comparable (addTwo f r r) 2 r := by
  intro z
  have cy : z+r+r+r=z := by simpa only [← add_assoc,add_zero] using congrArg (z+·) order
  simp only [addTwo,cy]
  omega

/-- Two positions of class r+u and r+v give bounds in the r-direction, once
the residual count is comparable in both cofactor directions. -/
theorem two_multiples {f : G → ℕ} {K L : ℕ} {u v : G} (r : G)
    (order : r+r+r=0) (kpos : 0<K) (lpos : 0<L)
    (hu : Comparable f K u) (hv : Comparable f L v) :
    Comparable (addTwo f (r+u) (r+v)) (2*(K*L)) r := by
  let C := K*L
  have kC : K ≤ C := by
    exact Nat.le_mul_of_pos_right K lpos
  have lC : L ≤ C := by
    exact Nat.le_mul_of_pos_left L kpos
  have uv := comparable_add hu hv
  intro z
  have cy : z+r+(r+u)+(r+v) = z+(u+v) := by
    calc
      _ = z+(r+r+r)+(u+v) := by abel
      _ = _ := by rw [order,add_zero]
  simp only [addTwo,cy]
  have zu : z+(r+u) = (z+r)+u := by abel
  have zv : z+(r+v) = (z+r)+v := by abel
  have zuu : z+r+(r+u) = (z+r+r)+u := by abel
  have zvv : z+r+(r+v) = (z+r+r)+v := by abel
  have z2 : z+(r+u)+(r+v) = ((z+r+r)+u)+v := by abel
  rw [z2,zu,zv,zuu,zvv]
  obtain ⟨a0,b0⟩ := uv z
  have a1 := (hu (z+r)).2.trans (Nat.mul_le_mul_right _ kC)
  have a2 := (hv (z+r)).2.trans (Nat.mul_le_mul_right _ lC)
  have a3 := (hv ((z+r+r)+u)).2.trans (Nat.mul_le_mul_right _ lC)
  have b1 := (hu (z+r)).1.trans (Nat.mul_le_mul_right _ kC)
  have b2 := (hv ((z+r+r)+u)).1.trans (Nat.mul_le_mul_right _ lC)
  have b3 := (hu ((z+r+r)+v)).1.trans (Nat.mul_le_mul_right _ kC)
  rw [show z+r+r+v+u=z+r+r+u+v by abel] at b3
  change f z ≤ C*f (z+(u+v)) at a0
  change f (z+(u+v)) ≤ C*f z at b0
  change _ ≤ 2*C*_ ∧ _ ≤ 2*C*_
  constructor <;> nlinarith only [a0,b0,a1,a2,a3,b1,b2,b3,
    Nat.zero_le (C*f (z+r+r+v)),Nat.zero_le (C*f (z+r+r+u)),
    Nat.zero_le (C*f (z+(u+v))),Nat.zero_le (C*f z),
    Nat.zero_le (C*f (z+r+u)),Nat.zero_le (C*f (z+r+v)),
    Nat.zero_le (C*f (z+r+r+u+v)),Nat.zero_le (C*f (z+r))]
end CubeRecordTransfer
