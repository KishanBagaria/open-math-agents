import UniversalMultipliers
import Sharp

/-! Equality in the sharp bound for the OEIS three-square height. -/
namespace OMA.ThreeSquareSharpEquality
open OMA.S_oeis_a375204

-- The dyadic identity and the height of 3·4^j were established by @Air-crypto
-- in the R2 reduction. Its lemmas are private, so replay their argument here.
private def Rep (n x : ℕ) : Prop := ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2

private noncomputable def h (n : ℕ) : ℕ := (a n).toNat

private theorem h_rep {n : ℕ} (ex : ∃ x, Rep n x) :
    Rep n (h n) ∧ ∀ x, Rep n x → h n ≤ x := by
  classical
  have ha : a n = (Nat.find ex : ℕ) := by
    unfold a
    simp [Rep] at ex ⊢
    split <;> rename_i hh
    · rfl
    · exact (hh ex).elim
  simp only [h, ha, Int.toNat_natCast]
  exact ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩

private theorem h_zero {n : ℕ} (no : ¬ ∃ x, Rep n x) : h n = 0 := by
  classical
  have hno : ¬ ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 := no
  simp [h, a, hno]

private theorem even_coords {x y z : ℤ} (hm : (x^2 + y^2 + z^2)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 := by
  have sq (v : ℤ) : v^2 % 4 = v%2 := by
    have h : v%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have h' : 0 ≤ v%4 := Int.emod_nonneg _ (by decide)
    rw [pow_two, Int.mul_emod]
    have e : v%4%2 = v%2 := Int.emod_emod_of_dvd _ (by decide)
    rw [←e]
    interval_cases v%4 <;> decide
  rw [Int.add_emod, Int.add_emod (x^2), sq, sq, sq] at hm
  omega

private theorem rep_four {n x : ℕ} :
    Rep (4*n) x ↔ 2 ∣ x ∧ Rep n (x/2) := by
  constructor
  · rintro ⟨y,z,he⟩
    push_cast at he
    obtain ⟨hx, hy, hz⟩ := even_coords (x := (x:ℤ)) (y := y) (z := z) (by rw [← he]; omega)
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    have h1 : y/2*2 = y := by omega
    have h2 : z/2*2 = z := by omega
    refine ⟨by omega, y/2, z/2, ?_⟩
    rw [←hh, ←h1, ←h2] at he
    nlinarith
  · rintro ⟨hd,y,z,he⟩
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    refine ⟨2*y,2*z,?_⟩
    push_cast
    rw [←hh]
    nlinarith

private theorem h_four (n : ℕ) : h (4*n) = 2*h n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨hr,hl⟩ := h_rep ex
    have lift : Rep (4*n) (2*h n) := rep_four.mpr ⟨by simp, by simpa using hr⟩
    obtain ⟨hr',hl'⟩ := h_rep ⟨_,lift⟩
    obtain ⟨he,hq⟩ := rep_four.mp hr'
    have lo := hl _ hq
    have hi := hl' _ lift
    omega
  · rw [h_zero ex, h_zero (n := 4*n) (by rintro ⟨x,hx⟩; exact ex ⟨_,(rep_four.mp hx).2⟩)]



/-- The norm-13 Euler row has no nondiagonal equality direction. -/
theorem strict_thirteen {x y z t : ℤ} (tp : 0<t) (xy : x≤y) (yz : y≤z)
    (norm : x^2+y^2+z^2=3*t^2)
    (scaled_min : 5*t≤13*x) (rotated_min : 5*t≤|12*x-3*y-4*z|) :
    x=t ∧ y=t ∧ z=t := by
  rcases le_abs.mp rotated_min with pos|neg
  · have sum : 3*t≤x+y+z := by linarith only [pos,xy,yz]
    have pin := mul_le_mul_of_nonneg_left sum tp.le
    have zero : (x-t)^2+(y-t)^2+(z-t)^2≤0 := by nlinarith only [norm,pin]
    have coord (u v w : ℤ) (h : u^2+v^2+w^2≤0) : u=0 := by
      nlinarith only [h,sq_nonneg v,sq_nonneg w,sq_nonneg u]
    have X := coord _ _ _ zero
    have Y := coord (y-t) (z-t) (x-t) (by linarith only [zero])
    have Z := coord (z-t) (x-t) (y-t) (by linarith only [zero])
    omega
  · have sum : 10*t≤x+3*y+4*z := by linarith only [neg,scaled_min]
    have low := pow_le_pow_left₀ (show 0≤10*t by omega) sum 2
    have high : (x+3*y+4*z)^2≤26*(x^2+y^2+z^2) := by
      nlinarith only [sq_nonneg (3*x-y),sq_nonneg (4*x-z),sq_nonneg (4*y-3*z)]
    nlinarith only [low,high,norm,sq_pos_of_pos tp]

private theorem bound_rep {n : ℕ} (x y z : ℤ) (e : (n:ℤ)=x^2+y^2+z^2) :
    (h n:ℤ)≤|x| := by
  have r : Rep n x.natAbs := ⟨y,z,by simpa only [Int.natCast_natAbs,sq_abs] using e⟩
  have bnd := (h_rep ⟨_,r⟩).2 _ r
  simpa only [Int.natCast_natAbs] using (show (h n:ℤ)≤(x.natAbs:ℤ) by exact_mod_cast bnd)

private theorem middle_represented (t : ℕ) :
    ∃ x y z : ℤ, x=(h (t^2*3):ℤ) ∧ 0≤x ∧ x≤y ∧ y≤z ∧ x^2+y^2+z^2=3*(t:ℤ)^2 := by
  let d:=t^2*3
  have castd : (d:ℤ)=3*(t:ℤ)^2 := by dsimp [d];ring
  have ex : ∃ k, Rep d k := ⟨t,t,t,by rw [castd];ring⟩
  obtain ⟨v,w,r⟩ := (h_rep ex).1
  let x : ℤ:=h d
  have x0 : 0≤x := by dsimp [x];positivity
  have vmin := bound_rep v x w (show (d:ℤ)=v^2+x^2+w^2 by dsimp [x];linarith only [r])
  have wmin := bound_rep w x v (show (d:ℤ)=w^2+x^2+v^2 by dsimp [x];linarith only [r])
  rcases le_total |v| |w| with le|le
  · exact ⟨x,|v|,|w|,rfl,x0,vmin,le,by rw [sq_abs,sq_abs,←castd];exact r.symm⟩
  · exact ⟨x,|w|,|v|,rfl,x0,wmin,le,by rw [sq_abs,sq_abs,←castd];dsimp [x];linarith only [r]⟩

private theorem diagonal_seed (t : ℕ) (tp : 0<t) (height : h (507*t^2)=5*t) :
    h (t^2*3)=t := by
  obtain ⟨x,y,z,hx,x0,xy,yz,norm⟩ := middle_represented t
  let n := 507*t^2
  have castn : (n:ℤ)=169*(x^2+y^2+z^2) := by dsimp [n];rw [norm];ring
  have least (i j k : ℤ) (e : (n:ℤ)=i^2+j^2+k^2) : 5*(t:ℤ)≤|i| := by
    have bnd := bound_rep i j k e
    change (h (507*t^2):ℤ)≤_ at bnd
    rw [height] at bnd
    exact_mod_cast bnd
  have scaled := least (13*x) (13*y) (13*z) (by rw [castn];ring)
  rw [abs_of_nonneg (by omega : 0≤13*x)] at scaled
  have rotated := least (12*x-3*y-4*z) (-3*x+4*y-12*z) (4*x+12*y+3*z) (by rw [castn];ring)
  have eq := (strict_thirteen (by exact_mod_cast tp) xy yz norm scaled rotated).1
  exact_mod_cast hx.symm.trans eq

/-- Directly verified value of the OEIS height at the primitive sharp example. -/
theorem height_507 : (a 507).toNat=5 := by
  change h 507=5
  have rep : Rep 507 5 := ⟨11,19,by decide⟩
  obtain ⟨⟨v,w,eq⟩,least⟩ := h_rep ⟨_,rep⟩
  have upper := least _ rep
  have lower := OMA.ThreeSquareFinite.sharp_thirteen (h 507) v w (eq.symm.trans (by decide))
  by_contra! no
  have lim : h 507≤4 := by omega
  have limZ : (h 507:ℤ)≤4 := by exact_mod_cast lim
  have sq := pow_le_pow_left₀ (by positivity : 0≤(h 507:ℤ)) limZ 2
  nlinarith only [lower,sq]

theorem dyadic_507_height (j : ℕ) : (a (507*4^j)).toNat=5*2^j := by
  change h (507*4^j)=_
  induction j with
  | zero => simpa [h] using height_507
  | succ j ih =>
    rw [show 507*4^(j+1)=4*(507*4^j) by ring,h_four,ih,pow_succ];ring

/-- Equality is classified for every positive index, without a square-factor hypothesis. -/
theorem equality_iff (n : ℕ) (hn : 0<n) :
    507*(a n).toNat^2=25*n ↔ ∃ j : ℕ, n=507*4^j := by
  constructor
  · change 507*(h n)^2=25*n → _
    intro eq
    have div : 5∣507*(h n)^2 := by omega
    have prime : Nat.Prime 5 := by decide
    have d := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp div).resolve_left (by decide))
    obtain ⟨t,e⟩ := d
    rw [e] at eq
    have ne : n=507*t^2 := by nlinarith only [eq]
    have tp : 0<t := by
      by_contra! u
      have : t=0 := by omega
      simp [this] at ne
      omega
    have seed := diagonal_seed t tp (by rw [←ne];exact e)
    have dy : ∃ j : ℕ, t=2^j := by
      by_contra no
      have good := (OMA.UniversalMultipliers.seed_iff_not_two_power t).mpr no
      change 6*(h (t^2*3))^2≤t^2*3 at good
      rw [seed] at good
      nlinarith only [good,Nat.pow_pos tp (n:=2)]
    obtain ⟨j,ej⟩ := dy
    exact ⟨j,by rw [ne,ej,←pow_mul,Nat.mul_comm j 2,pow_mul];rfl⟩
  · rintro ⟨j,rfl⟩
    rw [dyadic_507_height,mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul]
    ring

end OMA.ThreeSquareSharpEquality
