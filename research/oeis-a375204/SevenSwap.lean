import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.IntervalCases

namespace OMA.SevenSwap
open Matrix
open scoped Matrix

abbrev Index := Fin 3
abbrev Vec := Index → ℤ
abbrev Mat := Matrix Index Index ℤ
abbrev V7 := Index → ZMod 7
def red (v : Vec) : V7 := fun i => v i

theorem lift_dot {w v : Vec} (hw : (49:ℤ) ∣ w ⬝ᵥ w) (hv : (49:ℤ) ∣ v ⬝ᵥ v)
    (c : Fin 7) (hc : c≠0) (equiv : ∀ i, red w i = (c.val : ZMod 7) * red v i) :
    (49:ℤ) ∣ w ⬝ᵥ v := by
  have diff (i) : (7:ℤ) ∣ w i - (c:ℤ)*v i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact sub_eq_zero.mpr (equiv i)
  obtain ⟨t0,h0⟩ := diff 0
  obtain ⟨t1,h1⟩ := diff 1
  obtain ⟨t2,h2⟩ := diff 2
  obtain ⟨a,ha⟩ := hw
  obtain ⟨b,hb⟩ := hv
  simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
  let D := w 0*v 0+w 1*v 1+w 2*v 2
  have identity :
      2*(c:ℤ)*D = 49*(a+(c:ℤ)^2*b-(t0^2+t1^2+t2^2)) := by
    dsimp [D]
    linear_combination ha+(c:ℤ)^2*hb-(w 0-(c:ℤ)*v 0+7*t0)*h0-
      (w 1-(c:ℤ)*v 1+7*t1)*h1-(w 2-(c:ℤ)*v 2+7*t2)*h2
  have hd : (49:ℤ) ∣ 2*(c:ℤ)*D := ⟨_,identity⟩
  change (49:ℤ) ∣ D
  apply Int.dvd_of_dvd_mul_right_of_gcd_one hd
  exact (by decide : ∀ j : Fin 7, j≠0 → Int.gcd 49 (2*(j:ℤ))=1) c hc

theorem reduced_dot (u v : Vec) : ((u ⬝ᵥ v : ℤ) : ZMod 7) = red u ⬝ᵥ red v := by
  simp [dotProduct, Fin.sum_univ_three, red]

def basis (mask : Fin 8) : Mat := fun i j =>
  let base : Mat := ![![3,-2,6],![6,3,-2],![-2,6,3]]
  let row : Index := if mask.val/4=0 then i else ![0,2,1] i
  (if i=0 then 1 else if i=1 then (if mask.val%2=0 then 1 else -1)
   else (if (mask.val/2)%2=0 then 1 else -1)) * base row j

theorem basis_gram : ∀ k : Fin 8, (basis k)ᵀ * basis k = (49:ℤ) • 1 ∧
    basis k * (basis k)ᵀ = (49:ℤ) • 1 := by decide

def prop7 (w v : V7) : Prop := ∃ c : Fin 7, c ≠ 0 ∧ ∀ i, w i = (c.val : ZMod 7)*v i
instance (w v : V7) : Decidable (prop7 w v) := by unfold prop7; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem basis_covers : ∀ a b c : ZMod 7, a ≠ 0 → a*a+b*b+c*c=0 →
    ∃ k : Fin 8, ∀ j : Index, prop7 ![a,b,c] (red (fun i => basis k i j)) := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem same_line_norm : ∀ y z a b c : ZMod 7,
    1+y*y+z*z=0 → a≠0 → a*a+b*b+c*c=0 → a+y*b+z*c=0 →
    b=a*y ∧ c=a*z := by decide

theorem all_nonzero : ∀ a b c : ZMod 7, a*a+b*b+c*c=0 →
    a≠0 ∨ b≠0 ∨ c≠0 → a≠0 ∧ b≠0 ∧ c≠0 := by decide

end OMA.SevenSwap

namespace OMA.SevenSwap
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
open Matrix
open scoped Matrix

private theorem nonzero_coordinates (v : V7) (iso : v ⬝ᵥ v=0) (h : ∃ i, v i≠0) :
    ∀ i, v i≠0 := by
  rw [dotProduct,Fin.sum_univ_three] at iso
  obtain ⟨i,hi⟩ := h
  have h' : v 0≠0 ∨ v 1≠0 ∨ v 2≠0 := by fin_cases i <;> aesop
  obtain ⟨h0,h1,h2⟩ := all_nonzero _ _ _ iso h'
  intro j
  fin_cases j <;> assumption

private theorem proportional (u w : V7) (hu : u 0≠0) (hw : w 0≠0)
    (h1 : u ⬝ᵥ u=0) (h2 : w ⬝ᵥ w=0) (h3 : u ⬝ᵥ w=0) :
    ∃ c : ZMod 7, c≠0 ∧ ∀ i, w i=c*u i := by
  simp only [dotProduct,Fin.sum_univ_three] at h1 h2 h3
  let y := u 1/u 0
  let z := u 2/u 0
  have eq1 : 1+y*y+z*z=0 := by
    dsimp [y,z]
    field_simp [hu]
    linear_combination h1
  have eq2 : w 0+y*w 1+z*w 2=0 := by
    dsimp [y,z]
    field_simp [hu]
    linear_combination h3
  obtain ⟨b,c⟩ := same_line_norm y z (w 0) (w 1) (w 2) eq1 hw h2 eq2
  refine ⟨w 0/u 0,div_ne_zero hw hu,?_⟩
  intro i
  fin_cases i
  · field_simp; rfl
  · exact b.trans (by dsimp [y]; ring)
  · exact c.trans (by dsimp [z]; ring)

theorem clearing_matrix (W : Mat)
    (rows : ∀ i j, (49:ℤ) ∣ W i ⬝ᵥ W j)
    (cols : ∀ j, (49:ℤ) ∣ (fun i => W i j) ⬝ᵥ (fun i => W i j))
    (primitive : ∃ i j, ¬(7:ℤ) ∣ W i j) :
    ∃ k : Fin 8, (∀ i j, (49:ℤ) ∣ (W*basis k) i j) ∧
      ∀ j, ∃ s : ZMod 7, s≠0 ∧ ∀ i, red (W 0) i=s*red (fun t => basis k t j) i := by
  have reduce {v w : Vec} (h : (49:ℤ) ∣ v ⬝ᵥ w) : red v ⬝ᵥ red w = 0 := by
    rw [← reduced_dot]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (dvd_trans (by decide : (7:ℤ)∣49) h)
  obtain ⟨i,j,hij⟩ := primitive
  have nonzero : red (fun t => W t j) i ≠ 0 := fun h => hij ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h)
  have nzj := nonzero_coordinates (red (fun t => W t j)) (reduce (cols j)) ⟨i,nonzero⟩
  have nz (i' : Index) := nonzero_coordinates (red (W i')) (reduce (rows i' i')) ⟨j,nzj i'⟩
  let u := red (W 0)
  have hu := reduce (rows 0 0)
  obtain ⟨k,hk⟩ := basis_covers (u 0) (u 1) (u 2) (nz 0 0)
      (by simpa [u,dotProduct,Fin.sum_univ_three] using hu)
  have cover (j' : Index) : ∃ s : ZMod 7, s≠0 ∧ ∀ i', u i'=s*red (fun t => basis k t j') i' := by
    obtain ⟨c,hc,eq⟩ := hk j'
    refine ⟨(c.val:ZMod 7),?_,?_⟩
    · exact (by decide : ∀ t : Fin 7, t ≠ 0 → (t.val : ZMod 7) ≠ 0) c hc
    · intro i'
      fin_cases i'
      · exact eq 0
      · exact eq 1
      · exact eq 2
  refine ⟨k,?_,cover⟩
  intro i' j'
  obtain ⟨c,hc,he⟩ := proportional u (red (W i')) (nz 0 0) (nz i' 0)
    hu (reduce (rows i' i')) (reduce (rows 0 i'))
  obtain ⟨s,hs,ha⟩ := cover j'
  have hf : (c*s).val<7 := ZMod.val_lt _
  let f : Fin 7 := ⟨(c*s).val, hf⟩
  have castf : (f.val : ZMod 7)=c*s := ZMod.natCast_zmod_val (c*s)
  have fnz : f ≠ 0 := by
    intro hz
    have : (f.val : ZMod 7)=0 := by simp [hz]
    exact mul_ne_zero hc hs (castf.symm.trans this)
  have bnorm : (fun t => basis k t j') ⬝ᵥ (fun t => basis k t j') = 49 := by
    have e := congrFun (congrFun (basis_gram k).1 j') j'
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using e
  apply lift_dot (w:=W i') (v:=fun t => basis k t j') (rows i' i') (by simp [bnorm]) f fnz
  intro t
  rw [castf,he,ha,mul_assoc]
end OMA.SevenSwap

namespace OMA.SevenSwap
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
open Matrix
open scoped Matrix

private theorem cancel_mat {r : ℤ} (hn : r≠0) {A B : Mat} (h : r • A=r • B) : A=B := by
  ext i j
  exact Int.eq_of_mul_eq_mul_left hn (congrFun (congrFun h i) j)

private theorem norm_mul {M : Mat} {s : ℤ} (h : Mᵀ*M=s • 1) (v : Vec) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = s*(v ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  -- Transposing the second matrix in the vector product returns the first column action.
  change (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v = _
  rw [Matrix.mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct]
  rfl

private theorem clear_norm {W B R : Mat} {p : ℤ}
    (col : Wᵀ*W=(49*p^2) • 1) (bg : Bᵀ*B=(49:ℤ) • 1) (hr : W*B=(49:ℤ) • R) :
    Rᵀ*R=p^2 • 1 := by
  have h : (W*B)ᵀ*(W*B) = (49*(49*p^2)) • (1:Mat) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᵀ, col, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, bg, smul_smul]
    congr 1; ring
  rw [hr,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
  apply cancel_mat (r:=49*49) (by decide)
  rw [smul_smul]
  convert h using 1; congr 1; ring

private theorem clear_row {W B R : Mat} {p : ℤ}
    (row : W*Wᵀ=(49*p^2) • 1) (bg : B*Bᵀ=(49:ℤ) • 1) (hr : W*B=(49:ℤ) • R) :
    R*Rᵀ=p^2 • 1 := by
  have h : (W*B)*(W*B)ᵀ = (49*(49*p^2)) • (1:Mat) := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc W, bg, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, row, smul_smul]
  rw [hr,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at h
  apply cancel_mat (r:=49*49) (by decide)
  rw [smul_smul]
  convert h using 1; congr 1; ring

theorem swap_primitive_uniform (W : Mat) (p : ℤ) (col : Wᵀ*W=(49*p^2) • 1)
    (row : W*Wᵀ=(49*p^2) • 1) (prim : ∃ i j, ¬(7:ℤ) ∣ W i j) :
    ∃ R : Mat, Rᵀ*R=p^2 • 1 ∧ R*Rᵀ=p^2 • 1 ∧ ∀ e : Vec, (∀ i, (7:ℤ) ∣ (W *ᵥ e) i) →
      ∃ f : Vec, f ⬝ᵥ f=e ⬝ᵥ e ∧ (7:ℤ) • (R *ᵥ f)=W *ᵥ e := by
  have rows (i j) : (49:ℤ)∣ W i ⬝ᵥ W j := by
    have h := congrFun (congrFun row i) j
    change W i ⬝ᵥ W j = (49*p^2)*((1:Mat) i j) at h
    exact ⟨_, h.trans (mul_assoc ..)⟩
  have cols (j) : (49:ℤ) ∣ (fun i => W i j) ⬝ᵥ (fun i => W i j) := by
    have h := congrFun (congrFun col j) j
    change (fun i => W i j) ⬝ᵥ (fun i => W i j) = (49*p^2)*((1:Mat) j j) at h
    exact ⟨_, h.trans (mul_assoc ..)⟩
  obtain ⟨k,clears,covers⟩ := clearing_matrix W rows cols prim
  let B := basis k
  let R : Mat := fun i j => (W*B) i j / 49
  have hr : W*B=(49:ℤ) • R := by
    ext i j
    exact (Int.mul_ediv_cancel' (clears i j)).symm
  obtain ⟨bg,bg'⟩ := basis_gram k
  change Bᵀ*B=(49:ℤ) • 1 at bg
  change B*Bᵀ=(49:ℤ) • 1 at bg'
  refine ⟨R,clear_norm col bg hr,clear_row row bg' hr,?_⟩
  intro e integral
  have eclear (j) : (7:ℤ)∣ (Bᵀ *ᵥ e) j := by
    obtain ⟨s,hs,cover⟩ := covers j
    have e0 : red (W 0) ⬝ᵥ red e=0 := by
      rw [← reduced_dot]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (integral 0)
    have rel : red (W 0) = s • red (fun t => B t j) := funext cover
    rw [rel,smul_dotProduct] at e0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    change (((fun t => B t j) ⬝ᵥ e : ℤ) : ZMod 7)=0
    rw [reduced_dot]
    exact (mul_eq_zero.mp e0).resolve_left hs
  let f : Vec := fun i => (Bᵀ *ᵥ e) i / 7
  have hf : Bᵀ *ᵥ e=(7:ℤ) • f := by
    funext i
    exact (Int.mul_ediv_cancel' (eclear i)).symm
  have n3 := norm_mul (M:=Bᵀ) (s:=49) (by simpa only [Matrix.transpose_transpose] using bg') e
  rw [hf,smul_dotProduct,dotProduct_smul] at n3
  change 7*(7*(f ⬝ᵥ f))=49*(e ⬝ᵥ e) at n3
  refine ⟨f,by omega,?_⟩
  have corr : (W*B) *ᵥ (Bᵀ *ᵥ e) = (49:ℤ) • (W *ᵥ e) := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,bg',Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mulVec]
  rw [hr,hf,Matrix.smul_mulVec,Matrix.mulVec_smul] at corr
  funext i
  exact Int.eq_of_mul_eq_mul_left (by decide : (49:ℤ)≠0) (congrFun corr i)

/-- One choice of the integral frame works simultaneously for every vector
whose image under the scaled rational frame is integral. -/
theorem denominator_seven (W : Mat) (p : ℤ) (col : Wᵀ*W=(49*p^2) • 1)
    (row : W*Wᵀ=(49*p^2) • 1) :
    ∃ R : Mat, Rᵀ*R=p^2 • 1 ∧ R*Rᵀ=p^2 • 1 ∧ ∀ e : Vec, (∀ i, (7:ℤ) ∣ (W *ᵥ e) i) →
      ∃ f : Vec, f ⬝ᵥ f=e ⬝ᵥ e ∧ (7:ℤ) • (R *ᵥ f)=W *ᵥ e := by
  by_cases primitive : ∃ i j, ¬(7:ℤ) ∣ W i j
  · exact swap_primitive_uniform W p col row primitive
  push Not at primitive
  let R : Mat := fun i j => W i j / 7
  have hr : W=(7:ℤ) • R := by
    ext i j
    exact (Int.mul_ediv_cancel' (primitive i j)).symm
  rw [hr,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul] at col row
  refine ⟨R,?_,?_,?_⟩
  · apply cancel_mat (r:=7*7) (by decide)
    rw [smul_smul]
    exact col
  · apply cancel_mat (r:=7*7) (by decide)
    rw [smul_smul]
    exact row
  · intro e _
    exact ⟨e,rfl,by rw [hr,Matrix.smul_mulVec]⟩

theorem integral_rotation (L Q : Mat) (p : ℤ)
    (lc : Lᵀ*L=(49:ℤ) • 1) (lr : L*Lᵀ=(49:ℤ) • 1)
    (qc : Qᵀ*Q=p^2 • 1) (qr : Q*Qᵀ=p^2 • 1) :
    ∃ R : Mat, Rᵀ*R=p^2 • 1 ∧ R*Rᵀ=p^2 • 1 ∧
      ∀ e : Vec, (∀ i, (7:ℤ) ∣ (L *ᵥ (Q *ᵥ e)) i) →
      ∃ f : Vec, f ⬝ᵥ f=e ⬝ᵥ e ∧ (7:ℤ) • (R *ᵥ f)=L *ᵥ (Q *ᵥ e) := by
  simp only [Matrix.mulVec_mulVec]
  apply denominator_seven
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ, lc, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, qc, smul_smul]
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc L, qr, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, lr, smul_smul, mul_comm (p^2) 49]

/-- The integer sphere of squared length three consists of the eight cube vertices. -/
theorem cube_iff (e : Vec) : e ⬝ᵥ e=3 ↔ ∀ i, e i=1 ∨ e i= -1 := by
  rw [dotProduct,Fin.sum_univ_three]
  constructor
  · intro h
    have endpoint (x y z : ℤ) (eq : x*x+y*y+z*z=3) : x=1 ∨ x= -1 := by
      have bound (a b c : ℤ) (sum : a*a+b*b+c*c=3) : -1≤a ∧ a≤1 := by
        constructor
        · by_contra! ha
          have le : a≤ -2 := by omega
          nlinarith [mul_nonneg (show 0≤ -2-a by omega) (show 0≤ -2-a by omega),
            sq_nonneg b,sq_nonneg c]
        · by_contra! ha
          have le : 2≤a := by omega
          nlinarith [mul_nonneg (show 0≤a-2 by omega) (show 0≤a-2 by omega),
            sq_nonneg b,sq_nonneg c]
      obtain ⟨_,_⟩ := bound x y z eq
      obtain ⟨_,_⟩ := bound y z x (by linarith)
      obtain ⟨_,_⟩ := bound z x y (by linarith)
      interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *
    intro i
    fin_cases i
    · exact endpoint _ _ _ h
    · exact endpoint _ (e 2) (e 0) (by change e 1*e 1+e 2*e 2+e 0*e 0=3; linarith)
    · exact endpoint _ (e 0) (e 1) (by change e 2*e 2+e 0*e 0+e 1*e 1=3; linarith)
  · intro h
    rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;> rcases h 2 with h2|h2 <;>
      rw [h0,h1,h2] <;> decide

theorem cube_rotation (L Q : Mat) (p : ℤ)
    (lc : Lᵀ*L=(49:ℤ) • 1) (lr : L*Lᵀ=(49:ℤ) • 1)
    (qc : Qᵀ*Q=p^2 • 1) (qr : Q*Qᵀ=p^2 • 1) :
    ∃ R : Mat, Rᵀ*R=p^2 • 1 ∧ R*Rᵀ=p^2 • 1 ∧
      ∀ e : Vec, (∀ i, e i=1 ∨ e i= -1) → (∀ i, (7:ℤ) ∣ (L *ᵥ (Q *ᵥ e)) i) →
      ∃ f : Vec, (∀ i, f i=1 ∨ f i= -1) ∧ (7:ℤ) • (R *ᵥ f)=L *ᵥ (Q *ᵥ e) := by
  obtain ⟨R,hc,hr,rotate⟩ := integral_rotation L Q p lc lr qc qr
  refine ⟨R,hc,hr,?_⟩
  intro e he hi
  obtain ⟨f,hn,eq⟩ := rotate e hi
  exact ⟨f,(cube_iff _).mp (hn.trans ((cube_iff _).mpr he)),eq⟩

end OMA.SevenSwap
