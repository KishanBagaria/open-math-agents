import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! An odious power for every decimal integer whose four binary ones occur at
0, a, b, and a+b. The disjoint-block lemmas below follow @mythintios,
reductions/oeis-a178253.R1.H1.R2.lean. Polynomial list evaluation is from
@ayame-aqua, reductions/oeis-a178253.R1.H1.R1.lean. -/
set_option maxRecDepth 16000
namespace OMA.RectangleWeights

private theorem wt_shift (x k : ℕ) :
    (Nat.digits 2 (2^k*x)).sum = (Nat.digits 2 x).sum := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hx)]
  simp

private theorem wt_pack_pair (x y w : ℕ) (hx : x < 2^w) :
    (Nat.digits 2 (x + 2^w*y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  by_cases hy : y = 0
  · simp [hy]
  have hlen : (Nat.digits 2 x).length ≤ w :=
    (Nat.digits_length_le_iff (by decide) x).mpr hx
  have he := Nat.digits_append_zeroes_append_digits (b := 2) (n := x) (m := y)
    (k := w - (Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [Nat.add_sub_of_le hlen] at he
  rw [← he]
  simp

private theorem wt_packed (w : ℕ) (xs : List (ℕ × ℕ))
    (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    have hp : p.2 < 2^w := hsmall p (by simp)
    have hsmall' : ∀ q ∈ xs, q.2 < 2^w := fun q hq => hsmall q (by simp [hq])
    let z := (xs.map fun q => 2^(q.1 - (p.1 + w)) * q.2).sum
    have hz : (xs.map fun q => 2^q.1 * q.2).sum = 2^(p.1 + w) * z := by
      unfold z
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hh := hhead q hq
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
    have hpow : (((p :: xs).map fun q => 2^q.1 * q.2).sum) = 2^p.1 * (p.2 + 2^w * z) := by
      change 2^p.1 * p.2 + (xs.map fun q => 2^q.1 * q.2).sum = _
      rw [hz, pow_add, mul_add, mul_assoc]
    rw [hpow, wt_shift, wt_pack_pair _ _ _ hp]
    have hzwt := congrArg (fun x => (Nat.digits 2 x).sum) hz
    rw [wt_shift] at hzwt
    rw [← hzwt, ih hsmall' htail]
    rfl

private theorem wt_packed_unordered (w : ℕ) (xs : List (ℕ × ℕ))
    (hw : 0 < w) (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1 ∨ q.1 + w ≤ p.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  let le : (ℕ × ℕ) → (ℕ × ℕ) → Bool := fun p q => decide (p.1 ≤ q.1)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hsorted : ys.Pairwise fun p q => p.1 ≤ q.1 := by
    have hh := List.pairwise_mergeSort (le := le)
      (fun p q r hpq hqr => decide_eq_true (Nat.le_trans (of_decide_eq_true hpq) (of_decide_eq_true hqr)))
      (fun p q => by simpa [le] using le_total p.1 q.1) xs
    simpa [le, ys] using hh
  have hsep' := (hp.pairwise_iff (fun {x y} h => h.symm)).mpr hsep
  have hy : ys.Pairwise fun p q => p.1 + w ≤ q.1 := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h₁ := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
    have h₂ := List.pairwise_iff_getElem.mp hsep' i j hi hj hij
    omega
  have hwt := wt_packed w ys (fun p h => hsmall p (hp.mem_iff.mp h)) hy
  rw [(hp.map (fun p => 2^p.1 * p.2)).sum_eq,
    (hp.map (fun p => (Nat.digits 2 p.2).sum)).sum_eq] at hwt
  exact hwt

private def fastWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => if n=0 then 0 else n%2 + fastWeight fuel (n/2)

private theorem fastWeight_eq {n fuel : ℕ} (bound : n<2^fuel) :
    fastWeight fuel n = (Nat.digits 2 n).sum := by
  induction fuel generalizing n with
  | zero =>
    have : n=0 := by simpa using bound
    subst n; rfl
  | succ fuel ih =>
    by_cases hn : n=0
    · simp [hn,fastWeight]
    simp only [fastWeight,if_neg hn]
    rw [pow_succ] at bound
    have bound' : n/2<2^fuel := by omega
    rw [ih bound']
    have h := wt_pack_pair (n%2) (n/2) 1 (by omega)
    have eq : n%2 + 2^1*(n/2)=n := Nat.mod_add_div _ _
    rw [eq] at h
    rw [h]
    have residue : n%2=0 ∨ n%2=1 := by omega
    rcases residue with r|r <;> rw [r] <;> rfl

private theorem horner_weight (c : List ℕ) (k : ℕ) (h : ∀ n∈c, n<2^k) :
    (Nat.digits 2 (c.foldr (fun n v => n + 2^k*v) 0)).sum =
      (c.map (fun n => (Nat.digits 2 n).sum)).sum := by
  induction c with
  | nil => simp
  | cons n c ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [wt_pack_pair _ _ _ (h n (by simp)),ih (fun m hm => h m (by simp [hm]))]

private theorem plus_two (k : ℕ) (hk : 12≤k) :
    (Nat.digits 2 (((1+2^k)*(1+4*2^k))^4)).sum = 29 := by
  let cs : List ℕ := [1, 20, 166, 740, 1921, 2960, 2656, 1280, 256]
  have mx (n : ℕ) (hn : n∈cs) : n<2^12 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2^k)*(1+4*2^k))^4 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  calc
    _ = (cs.map (fastWeight _)).sum := congrArg List.sum (List.map_congr_left
      (fun n hn => (fastWeight_eq (mx n hn)).symm))
    _ = _ := by decide

private theorem double_plus (k : ℕ) (hk : 6≤k) :
    (Nat.digits 2 (((1+2^k)*(1+2*(2^k)^2))^3)).sum = 23 := by
  let cs : List ℕ := [1, 3, 9, 19, 30, 42, 44, 36, 24, 8]
  have mx (n : ℕ) (hn : n∈cs) : n<2^6 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2^k)*(1+2*(2^k)^2))^3 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  calc
    _ = (cs.map (fastWeight _)).sum := congrArg List.sum (List.map_congr_left
      (fun n hn => (fastWeight_eq (mx n hn)).symm))
    _ = _ := by decide

private theorem double_minus (k : ℕ) (hk : 8≤k) :
    (Nat.digits 2 (((1+2*2^k)*(1+2*(2^k)^2))^3)).sum = 23 := by
  let cs : List ℕ := [1, 6, 18, 44, 84, 120, 152, 144, 96, 64]
  have mx (n : ℕ) (hn : n∈cs) : n<2^8 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2*2^k)*(1+2*(2^k)^2))^3 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  calc
    _ = (cs.map (fastWeight _)).sum := congrArg List.sum (List.map_congr_left
      (fun n hn => (fastWeight_eq (mx n hn)).symm))
    _ = _ := by decide

private def polyEval (P : List ℕ) (X : ℕ) : ℕ :=
  P.foldr (fun c acc => c + X * acc) 0

private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => (a + b) :: polyAdd P Q

private def polyScale (a : ℕ) (P : List ℕ) : List ℕ :=
  P.map (fun c => a * c)

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: P, Q => polyAdd (polyScale a Q) (0 :: polyMul P Q)

private def polyPow (P : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => polyMul P (polyPow P m)

lemma polyEval_add : ∀ P Q X, polyEval (polyAdd P Q) X = polyEval P X + polyEval Q X
  | [], Q, X => by simp [polyAdd, polyEval]
  | a :: P, [], X => by simp [polyAdd, polyEval]
  | a :: P, b :: Q, X => by
    simp only [polyAdd, polyEval, List.foldr_cons]
    have ih := polyEval_add P Q X
    simp only [polyEval] at ih
    rw [ih]; ring

lemma polyEval_scale : ∀ a P X, polyEval (polyScale a P) X = a * polyEval P X
  | a, [], X => by simp [polyScale, polyEval]
  | a, b :: P, X => by
    have ih := polyEval_scale a P X
    simp only [polyScale, List.map_cons, polyEval, List.foldr_cons] at ih ⊢
    rw [ih]; ring

lemma polyEval_mul : ∀ P Q X, polyEval (polyMul P Q) X = polyEval P X * polyEval Q X
  | [], Q, X => by simp [polyMul, polyEval]
  | a :: P, Q, X => by
    simp only [polyMul, polyEval_add, polyEval_scale]
    have hcons : polyEval (0 :: polyMul P Q) X = X * polyEval (polyMul P Q) X := by
      simp [polyEval]
    rw [hcons, polyEval_mul P Q X]
    simp only [polyEval, List.foldr_cons]
    ring

lemma polyEval_pow : ∀ P m X, polyEval (polyPow P m) X = (polyEval P X) ^ m
  | P, 0, X => by simp [polyPow, polyEval]
  | P, m + 1, X => by
    rw [polyPow, polyEval_mul, polyEval_pow P m X, pow_succ']

set_option maxHeartbeats 1800000 in
private theorem base_one (k : ℕ) (hk : 34≤k) :
    (Nat.digits 2 ((3*(1+2^k))^14)).sum = 227 := by
  let cs : List ℕ := [4782969, 66961566, 435250179, 1741000716, 4787751969, 9575503938, 14363255907, 16415149608, 14363255907, 9575503938, 4787751969, 1741000716, 435250179, 66961566, 4782969]
  have mx (n : ℕ) (hn : n∈cs) : n<2^34 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = (3*(1+2^k))^14 := by
    have fc0 : polyPow [3,3] 0=[1] := rfl
    have fc1 : polyPow [3,3] 1=[3,3] := by
      rw [show 1=0+1 by decide,polyPow,fc0]
      decide
    have fc2 : polyPow [3,3] 2=[9,18,9] := by
      rw [show 2=1+1 by decide,polyPow,fc1]
      decide
    have fc3 : polyPow [3,3] 3=[27,81,81,27] := by
      rw [show 3=2+1 by decide,polyPow,fc2]
      decide
    have fc4 : polyPow [3,3] 4=[81,324,486,324,81] := by
      rw [show 4=3+1 by decide,polyPow,fc3]
      decide
    have fc5 : polyPow [3,3] 5=[243,1215,2430,2430,1215,243] := by
      rw [show 5=4+1 by decide,polyPow,fc4]
      decide
    have fc6 : polyPow [3,3] 6=[729,4374,10935,14580,10935,4374,729] := by
      rw [show 6=5+1 by decide,polyPow,fc5]
      decide
    have fc7 : polyPow [3,3] 7=[2187,15309,45927,76545,76545,45927,15309,2187] := by
      rw [show 7=6+1 by decide,polyPow,fc6]
      decide
    have fc8 : polyPow [3,3] 8=[6561,52488,183708,367416,459270,367416,183708,52488,6561] := by
      rw [show 8=7+1 by decide,polyPow,fc7]
      decide
    have fc9 : polyPow [3,3] 9=[19683,177147,708588,1653372,2480058,2480058,1653372,708588,177147,19683] := by
      rw [show 9=8+1 by decide,polyPow,fc8]
      decide
    have fc10 : polyPow [3,3] 10=[59049,590490,2657205,7085880,12400290,14880348,12400290,7085880,2657205,590490,59049] := by
      rw [show 10=9+1 by decide,polyPow,fc9]
      decide
    have fc11 : polyPow [3,3] 11=[177147,1948617,9743085,29229255,58458510,81841914,81841914,58458510,29229255,9743085,1948617,177147] := by
      rw [show 11=10+1 by decide,polyPow,fc10]
      decide
    have fc12 : polyPow [3,3] 12=[531441,6377292,35075106,116917020,263063295,420901272,491051484,420901272,263063295,116917020,35075106,6377292,531441] := by
      rw [show 12=11+1 by decide,polyPow,fc11]
      decide
    have fc13 : polyPow [3,3] 13=[1594323,20726199,124357194,455976378,1139940945,2051893701,2735858268,2735858268,2051893701,1139940945,455976378,124357194,20726199,1594323] := by
      rw [show 13=12+1 by decide,polyPow,fc12]
      decide
    have fc14 : polyPow [3,3] 14=cs := by
      rw [show 14=13+1 by decide,polyPow,fc13]
      decide
    have lin : polyEval [3,3] (2^k) = 3*(1+2^k) := by
      simp [polyEval]
      ring
    change polyEval cs (2^k) = _
    exact (congrArg (fun l => polyEval l (2^k)) fc14.symm).trans
      ((polyEval_pow [3,3] 14 (2^k)).trans (congrArg (fun n : ℕ => n^14) lin))
  rw [←eval,v]
  calc
    _ = (cs.map (fastWeight _)).sum := congrArg List.sum (List.map_congr_left
      (fun n hn => (fastWeight_eq (mx n hn)).symm))
    _ = _ := by decide

private theorem square_weight (a b : ℕ) (ha : 2≤a) (hb : a<b)
    (e1 : b≠a+2) (e2 : b+1≠2*a) (e3 : b≠2*a+1) :
    (Nat.digits 2 (((1+2^a)*(1+2^b))^2)).sum = 9 := by
  let xs : List (ℕ×ℕ) := [(0,1),(a+1,1),(a+a,1),(b+1,1),(a+b+2,1),(a+a+b+1,1),(b+b,1),(a+b+b+1,1),(a+a+b+b,1)]
  have sep : xs.Pairwise (fun p q => p.1+1≤q.1 ∨ q.1+1≤p.1) := by
    simp [xs,List.pairwise_cons]
    repeat' apply And.intro <;> omega
  have small (p : ℕ×ℕ) (hp : p∈xs) : p.2<2^1 := by
    simp [xs] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (by decide : 1<2^1)
  have wt := wt_packed_unordered 1 xs (by decide) small sep
  have ex : (xs.map (fun p => 2^p.1*p.2)).sum = ((1+2^a)*(1+2^b))^2 := by
    simp [xs,pow_add]
    ring
  rw [←ex,wt]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_case (a b : ℕ) (ha : a<12) (hb : b<34) (ap : 0<a) (ab : a<b) :
    ∃ m : ℕ, 1≤m ∧ m≤17 ∧ Odd (Nat.digits 2 (((1+2^a)*(1+2^b))^m)).sum := by
  let tab : Array (Array ℕ) := #[#[2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[4,2,4,5,2,3,3,7,4,6,5,6,6,6,7,8,9,10,9,12,9,10,11,12,11,11,14,14,17,14,14,13,14,15],
    #[2,4,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,5,3,4,2,2,2,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,2,2,2,4,2,3,9,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,3,3,2,2,4,2,3,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,3,2,2,3,2,4,2,3,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,7,2,7,9,3,2,4,2,5,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,4,2,2,2,2,3,2,4,2,4,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,6,2,2,3,3,2,5,2,4,2,5,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,5,2,2,2,2,2,2,4,2,4,2,4,2,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,6,2,2,2,3,3,2,2,5,2,4,2,4,2,2,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2]]
  have cert : ∀ i : Fin 12, ∀ j : Fin 34, 0<i.val → i.val<j.val →
      let m := tab[i.val]![j.val]!
      1≤m ∧ m≤17 ∧ (Nat.digits 2 (((1+2^i.val)*(1+2^j.val))^m)).sum%2=1 := by decide
  obtain ⟨lo,hi,odd⟩ := cert ⟨a,ha⟩ ⟨b,hb⟩ ap ab
  exact ⟨_,lo,hi,Nat.odd_iff.mpr odd⟩

/-- Every four-bit rectangle has an odious power of exponent at most 17. -/
theorem has_odious_power (a b : ℕ) (ha : 0<a) (hb : a<b) :
    ∃ m : ℕ, 1≤m ∧ m≤17 ∧ Odd (Nat.digits 2 (((1+2^a)*(1+2^b))^m)).sum := by
  by_cases sm : a<12 ∧ b<34
  · exact small_case a b sm.1 sm.2 ha hb
  by_cases one : a=1
  · subst a
    refine ⟨14,by decide,by decide,?_⟩
    change Odd (Nat.digits 2 ((3*(1+2^b))^14)).sum
    rw [base_one b (by omega)]
    decide
  by_cases d1 : b=a+2
  · have p : 2^b=4*2^a := by rw [d1,pow_add];ring
    refine ⟨4,by decide,by decide,?_⟩
    rw [p,plus_two a (by omega)]
    decide
  by_cases d2 : b+1=2*a
  · let k := a-1
    have u : a=k+1 := by dsimp [k];omega
    have v : b=k*2+1 := by dsimp [k];omega
    have p : 2^a=2*2^k := by rw [u,pow_add];ring
    have q : 2^b=2*(2^k)^2 := by rw [v,pow_add,pow_mul];ring
    refine ⟨3,by decide,by decide,?_⟩
    rw [p,q,double_minus k (by dsimp [k];omega)]
    decide
  by_cases d3 : b=2*a+1
  · have q : 2^b=2*(2^a)^2 := by rw [show b=a*2+1 by omega,pow_add,pow_mul];ring
    refine ⟨3,by decide,by decide,?_⟩
    rw [q,double_plus a (by omega)]
    decide
  refine ⟨2,by decide,by decide,?_⟩
  rw [square_weight a b (by omega) hb d1 d2 d3]
  decide

theorem exponent_seventeen_is_needed :
    (∀ m : Fin 17, 0<m.val → Even (Nat.digits 2 (((1+2^1)*(1+2^28))^m.val)).sum) ∧
    Odd (Nat.digits 2 (((1+2^1)*(1+2^28))^17)).sum := by decide

end OMA.RectangleWeights

#print axioms OMA.RectangleWeights.has_odious_power
#print axioms OMA.RectangleWeights.exponent_seventeen_is_needed
