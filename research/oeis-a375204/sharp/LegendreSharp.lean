import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.ThreeSquareLegendre
open Finset

/-- Rational coefficients of (25/507-X²)(1-X²)^25 in the Legendre basis. -/
def coefficients : List ℚ := [(115123265474658304/21654468710628816699 : ℚ),
  0,
  (-77968568548851712/5809735507729682529 : ℚ),
  0,
  (3059632996844830720/167621628167460099633 : ℚ),
  0,
  (-10273836649938944000/477676661307270015591 : ℚ),
  0,
  (3125287035162591232000/136876440957282355139811 : ℚ),
  0,
  (-515518605095799357440/23504035315896970074513 : ℚ),
  0,
  (4030665371501251788800/211536317843072730670617 : ℚ),
  0,
  (-51186601691301585879040/3421052864427624506362737 : ℚ),
  0,
  (6160326155917328384000/580178555955562050786663 : ℚ),
  0,
  (-4013094296080089088000/589402380374569396586133 : ℚ),
  0,
  (2510202286554931527680/636535717469696897312733 : ℚ),
  0,
  (-17360671750171578597376/8423152536464084339572197 : ℚ),
  0,
  (346842859685793111212032/357382329047119006978991787 : ℚ),
  0,
  (-1531714343452886958080000/3728913735152015299233631287 : ℚ),
  0,
  (71832697783335935541248000/461142331913799225338559069159 : ℚ),
  0,
  (-10262925227430759146455040/194727711667387236477051229317 : ℚ),
  0,
  (597187162213512642560/37739966930831254150529559 : ℚ),
  0,
  (-7989010565180926921277440/1908128534693169228600313333089 : ℚ),
  0,
  (67314248099144138752000/69558592649580328225952349693 : ℚ),
  0,
  (-391672430092877824000/2027207352605054920304756661 : ℚ),
  0,
  (405202932223359057920/12341443615086875872847705987 : ℚ),
  0,
  (-162549043410381842677760/34907675879419737763857195979089 : ℚ),
  0,
  (8067286753509701058560/15041222243314122699921744491643 : ℚ),
  0,
  (-2544111576999264256000/52779055828690057789331139273543 : ℚ),
  0,
  (1034596461272104960000/326225271813261052521509579642283 : ℚ),
  0,
  (-89483428371107938304/658580862939238467517155427400697 : ℚ),
  0,
  (562949953421312/197883231015743646919693516017 : ℚ)]
def weight (j : ℕ) : ℚ := coefficients[j]?.getD 0

private def plus : List ℚ → List ℚ → List ℚ
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::plus as bs
private def scale (r : ℚ) (a : List ℚ) : List ℚ := a.map (r * ·)
private def shift (a : List ℚ) : List ℚ := 0::a
private noncomputable def ev (t : ℝ) : List ℚ → ℝ
  | [] => 0
  | a::as => a+t*ev t as

private theorem ev_plus (t : ℝ) (u v : List ℚ) : ev t (plus u v) = ev t u+ev t v := by
  induction u generalizing v with
  | nil => simp [plus,ev]
  | cons a as ih =>
    cases v with
    | nil => simp [plus,ev]
    | cons b bs => simp only [plus,ev,Rat.cast_add,ih]; ring

private theorem ev_scale (t : ℝ) (r : ℚ) (u : List ℚ) :
    ev t (scale r u) = (r:ℝ)*ev t u := by
  induction u with
  | nil => simp [scale,ev]
  | cons a as ih =>
    change ((r*a:ℚ):ℝ)+t*ev t (scale r as)=(r:ℝ)*(a+t*ev t as)
    rw [Rat.cast_mul,ih]; ring

private theorem ev_shift (t : ℝ) (u : List ℚ) : ev t (shift u)=t*ev t u := by simp [shift,ev]

/-- Rodrigues's monomial coefficient, in ascending degree. -/
private def monomial (n i : ℕ) : ℚ :=
  if i≤n ∧ (n-i)%2=0 then
    let k := (n-i)/2
    (-1:ℚ)^k * (n+i).factorial /
      ((2^n * k.factorial * (n-k).factorial * i.factorial : ℕ) : ℚ)
  else 0
private def basis (j : ℕ) : List ℚ := (List.range (j+1)).map (monomial j)

private def step (j : ℕ) : Prop := scale (j+2) (basis (j+2)) =
    plus (scale (2*j+3) (shift (basis (j+1)))) (scale (-(j+1:ℚ)) (basis j))
private instance (j : ℕ) : Decidable (step j) := by unfold step; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem recurrence_table : ∀ j : Fin 51, step j.val := by decide +kernel

private noncomputable def P (n : ℕ) (t : ℝ) := ev t (basis n)
private theorem recP (j : ℕ) (hj : j<51) (t : ℝ) :
    ((j:ℝ)+2)*P (j+2) t = (2*j+3)*t*P (j+1) t-((j:ℝ)+1)*P j t := by
  have h := congrArg (ev t) (recurrence_table ⟨j,hj⟩)
  change ev t (scale _ _) = ev t (plus _ _) at h
  rw [ev_scale,ev_plus,ev_scale,ev_shift,ev_scale] at h
  push_cast at h
  dsimp [P]
  linarith only [h]

private def weighted : ℕ → List ℚ
  | 0 => []
  | n+1 => plus (weighted n) (scale (weight n) (basis n))
private def difference (u : List ℚ) := plus u (scale (-1) (shift (shift u)))
private def power : ℕ → List ℚ
  | 0 => [1]
  | n+1 => difference (power n)
private def target := plus (scale (25/507) (power 25)) (scale (-1) (shift (shift (power 25))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem expansion_table : weighted 53 = target := by decide +kernel

private theorem ev_weighted (n : ℕ) (t : ℝ) :
    ev t (weighted n) = ∑ j ∈ range n, (weight j:ℝ)*P j t := by
  induction n with
  | zero => simp [weighted,ev]
  | succ n ih => rw [weighted,ev_plus,ev_scale,ih,sum_range_succ]; rfl

private theorem ev_power (n : ℕ) (t : ℝ) : ev t (power n)=(1-t^2)^n := by
  induction n with
  | zero => simp [power,ev]
  | succ n ih =>
    rw [power,difference,ev_plus,ev_scale,ev_shift,ev_shift,ih,pow_succ]
    norm_num; ring

private theorem ev_target (t : ℝ) : ev t target=(25/507-t^2)*(1-t^2)^25 := by
  rw [target,ev_plus,ev_scale,ev_scale,ev_shift,ev_shift,ev_power]
  norm_num; ring

/-- The expansion holds for the standard Legendre normalization P₀=1, P₁=t.
Only the first 51 instances of the three-term recurrence are needed. -/
theorem legendre_expansion (t : ℝ) (L : ℕ → ℝ) (zero : L 0=1) (one : L 1=t)
    (rec : ∀ (j : ℕ), j<51 → ((j:ℝ)+2)*L (j+2)=(2*(j:ℝ)+3)*t*L (j+1)-((j:ℝ)+1)*L j) :
    (25/507-t^2)*(1-t^2)^25 = ∑ j ∈ range 53, (weight j:ℝ)*L j := by
  have matchP (j : ℕ) (hj : j<53) : P j t=L j := by
    induction j using Nat.strong_induction_on with
    | h n ih =>
      obtain _|n := n
      · rw [zero]; change ev t (basis 0)=1
        rw [show basis 0=[1] by decide +kernel]; simp [ev]
      obtain _|n := n
      · rw [one]; change ev t (basis 1)=t
        rw [show basis 1=[0,1] by decide +kernel]; simp [ev]
      have jlt : n<51 := by omega
      have h := recP n jlt t
      rw [ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)] at h
      exact (mul_left_cancel₀ (by positivity : (n:ℝ)+2≠0)) (h.trans (rec n jlt).symm)
  rw [←ev_target,←expansion_table,ev_weighted]
  exact sum_congr rfl (fun j hj => by rw [matchP j (mem_range.mp hj)])

/-- The positive constant term and the exact error bound for the spectral estimate. -/
theorem coefficient_bound_3489 : 0<weight 0 ∧
    4*(∑ j ∈ range 52, |weight (j+1)|)^2 < 3489*(weight 0)^2 := by decide +kernel

theorem coefficient_bound : 0<weight 0 ∧
    4*(∑ j ∈ range 52, |weight (j+1)|)^2 < 4000*(weight 0)^2 :=
  ⟨coefficient_bound_3489.1,by nlinarith only [coefficient_bound_3489.2,sq_pos_of_pos coefficient_bound_3489.1]⟩

theorem coefficient_values :
    weight 0=115123265474658304/21654468710628816699 ∧
    (∑ j ∈ range 52, |weight (j+1)|)=2010313670293890494215456030720/12804027189014303355843760859829 := by
  decide +kernel

end OMA.ThreeSquareLegendre
