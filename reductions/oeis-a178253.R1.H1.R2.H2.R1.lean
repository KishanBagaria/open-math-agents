import OMAReductions.R_oeis_a178253_R1_H1_R2
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
/-!
# Four-bit odious powers in separated binary coordinates

The parent by @mythintios supplies the 42-bit separation for the lower
exponents. We prove 43 affine planes for the remaining fourth exponent.
Seven have c=a+b+s with s in {-4,-2,-1,0,1,2,4}. Another 36 have one
of c-2a, c-2b and a+c-2b between -5 and 6. In each case an exponent
between two and eight suffices. The expansion in two indeterminates
has coefficients below 2^42 and odd total binary weight.

The two remaining hypotheses separate the distance-three planes from the
outer range of distance at least five. On the distance-three planes the
twenty-second power has odd weight 8575 unless a nonzero pair i,j≤22
has 42≤|ia-jb|≤97. The distance-three hypothesis is finite: along each exceptional lattice line,
polynomial coefficients eventually occupy disjoint binary blocks. Its witness
can therefore be transferred from a bounded sample. The outer hypothesis excludes
the three solved bands of almost equally spaced binary positions. The disjoint-block
lemmas follow the merged parent proof.
-/
namespace OMA.R_oeis_a178253_R1_H1_R2_H2_R1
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

/-- A finite coefficient certificate for an arbitrary polynomial in the two separated positions. -/
theorem accept_grid {a b z t m width limit : ℕ} (wpos : 0<width)
    (lo : ∀ i j i' j' : ℕ, i+j ≤ limit → i'+j' ≤ limit → (i ≠ i' ∨ j ≠ j') →
      j*b+i*a+width ≤ j'*b+i'*a ∨ j'*b+i'*a+width ≤ j*b+i*a)
    (P : ℕ→ℕ→ℕ) (L : List ((ℕ×ℕ)×ℕ))
    (evaluation : 2^t*z = P (2^a) (2^b))
    (expansion : ∀ x y : ℕ, P x y ^ m = (L.map (fun p => p.2*x^p.1.1*y^p.1.2)).sum)
    (box : L.all (fun p => decide (p.1.1+p.1.2≤limit ∧ p.2<2^width)) = true)
    (distinct : (L.map Prod.fst).Nodup)
    (weight : Odd (L.map (fun p => (Nat.digits 2 p.2).sum)).sum) :
    Odd (Nat.digits 2 (z^m)).sum := by
  let basis (p : (ℕ×ℕ)×ℕ) := (p.1.2*b+p.1.1*a,p.2)
  let xs := L.map basis
  have bounds (p) (hp:p∈L) := of_decide_eq_true (List.all_eq_true.mp box p hp)
  have small (p : ℕ×ℕ) (hp:p∈xs) : p.2<2^width := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (bounds v hv).2
  have sep : xs.Pairwise (fun p q => p.1+width≤q.1 ∨ q.1+width≤p.1) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have dd : L.Pairwise (fun p q => p.1 ≠ q.1) := List.pairwise_map.mp distinct
    have ne := List.pairwise_iff_getElem.mp dd i j hi hj hij
    have near := lo L[i].1.1 L[i].1.2 L[j].1.1 L[j].1.2
      (bounds _ (List.getElem_mem hi)).1 (bounds _ (List.getElem_mem hj)).1
      (by by_contra! eq; exact ne (Prod.ext eq.1 eq.2))
    exact near
  have packed := wt_packed_unordered width xs wpos small sep
  have ex : (xs.map (fun v => 2^v.1*v.2)).sum = P (2^a) (2^b)^m := by
    rw [expansion]
    unfold xs
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    dsimp [basis]
    rw [pow_add,pow_mul',pow_mul']
    ring
  rw [ex,←evaluation,mul_pow,←pow_mul,wt_shift] at packed
  rw [packed]
  simpa [xs,List.map_map,basis,Function.comp_def] using weight

theorem scaled_linear {a b c l r s u v w : ℕ}
    (h : l*a+r*b+s+c = u*a+v*b+w) :
    2^(l*a+r*b+s)*(1+2^a+2^b+2^c) =
    ((2^a)^l*(2^b)^r*2^s)*(1+2^a+2^b)+(2^a)^u*(2^b)^v*2^w := by
  have top : 2^(l*a+r*b+s)*2^c=(2^a)^u*(2^b)^v*2^w := by
    rw [←pow_add,h];simp only [pow_add,pow_mul']
  have bottom : 2^(l*a+r*b+s)=(2^a)^l*(2^b)^r*2^s := by
    simp only [pow_add,pow_mul']
  rw [mul_add,top,bottom]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_neg4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+4+c=1*a+1*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^8)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),4294967296),((0,1),34359738368),((0,2),120259084288),((0,3),240518168576),((0,4),300647710720),((0,5),240518168576),
    ((0,6),120259084288),((0,7),34359738368),((0,8),4294967296),((1,0),34359738368),((1,1),242665652224),((1,2),736586891264),
    ((1,3),1247687999488),((1,4),1277752770560),((1,5),796716433408),((1,6),285615325184),((1,7),49392123904),((1,8),2147483648),
    ((2,0),120259084288),((2,1),736586891264),((2,2),1894550339584),((2,3),2633486041088),((2,4),2111580405760),((2,5),956435529728),
    ((2,6),217499828224),((2,7),17850957824),((2,8),469762048),((3,0),240518168576),((3,1),1247687999488),((3,2),2633486041088),
    ((3,3),2870304833536),((3,4),1682041733120),((3,5),494776877056),((3,6),59777220608),((3,7),3112173568),((3,8),58720256),
    ((4,0),300647710720),((4,1),1277752770560),((4,2),2111580405760),((4,3),1682041733120),((4,4),644752998400),((4,5),105127608320),
    ((4,6),8248360960),((4,7),311951360),((4,8),4587520),((5,0),240518168576),((5,1),796716433408),((5,2),956435529728),
    ((5,3),494776877056),((5,4),105127608320),((5,5),11212128256),((5,6),642940928),((5,7),19038208),((5,8),229376),
    ((6,0),120259084288),((6,1),285615325184),((6,2),217499828224),((6,3),59777220608),((6,4),8248360960),((6,5),642940928),
    ((6,6),28908544),((6,7),702464),((6,8),7168),((7,0),34359738368),((7,1),49392123904),((7,2),17850957824),
    ((7,3),3112173568),((7,4),311951360),((7,5),19038208),((7,6),702464),((7,7),14464),((7,8),128),
    ((8,0),4294967296),((8,1),2147483648),((8,2),469762048),((8,3),58720256),((8,4),4587520),((8,5),229376),
    ((8,6),7168),((8,7),128),((8,8),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^4)*(1+X+Y)+X^1*Y^1*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_neg2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+2+c=1*a+1*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),4096),((0,1),24576),((0,2),61440),((0,3),81920),((0,4),61440),((0,5),24576),
    ((0,6),4096),((1,0),24576),((1,1),129024),((1,2),276480),((1,3),307200),((1,4),184320),
    ((1,5),55296),((1,6),6144),((2,0),61440),((2,1),276480),((2,2),495360),((2,3),445440),
    ((2,4),207360),((2,5),46080),((2,6),3840),((3,0),81920),((3,1),307200),((3,2),445440),
    ((3,3),313600),((3,4),111360),((3,5),19200),((3,6),1280),((4,0),61440),((4,1),184320),
    ((4,2),207360),((4,3),111360),((4,4),30960),((4,5),4320),((4,6),240),((5,0),24576),
    ((5,1),55296),((5,2),46080),((5,3),19200),((5,4),4320),((5,5),504),((5,6),24),
    ((6,0),4096),((6,1),6144),((6,2),3840),((6,3),1280),((6,4),240),((6,5),24),
    ((6,6),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^2)*(1+X+Y)+X^1*Y^1*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_neg1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+1+c=1*a+1*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^8)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),256),((0,1),2048),((0,2),7168),((0,3),14336),((0,4),17920),((0,5),14336),
    ((0,6),7168),((0,7),2048),((0,8),256),((1,0),2048),((1,1),15360),((1,2),50176),
    ((1,3),93184),((1,4),107520),((1,5),78848),((1,6),35840),((1,7),9216),((1,8),1024),
    ((2,0),7168),((2,1),50176),((2,2),152320),((2,3),261632),((2,4),277760),((2,5),186368),
    ((2,6),77056),((2,7),17920),((2,8),1792),((3,0),14336),((3,1),93184),((3,2),261632),
    ((3,3),413952),((3,4),403200),((3,5),247296),((3,6),93184),((3,7),19712),((3,8),1792),
    ((4,0),17920),((4,1),107520),((4,2),277760),((4,3),403200),((4,4),359520),((4,5),201600),
    ((4,6),69440),((4,7),13440),((4,8),1120),((5,0),14336),((5,1),78848),((5,2),186368),
    ((5,3),247296),((5,4),201600),((5,5),103488),((5,6),32704),((5,7),5824),((5,8),448),
    ((6,0),7168),((6,1),35840),((6,2),77056),((6,3),93184),((6,4),69440),((6,5),32704),
    ((6,6),9520),((6,7),1568),((6,8),112),((7,0),2048),((7,1),9216),((7,2),17920),
    ((7,3),19712),((7,4),13440),((7,5),5824),((7,6),1568),((7,7),240),((7,8),16),
    ((8,0),256),((8,1),1024),((8,2),1792),((8,3),1792),((8,4),1120),((8,5),448),
    ((8,6),112),((8,7),16),((8,8),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^1)*(1+X+Y)+X^1*Y^1*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_pos0 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=1*a+1*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^2)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),2),((0,2),1),((1,0),2),((1,1),4),((1,2),2),
    ((2,0),1),((2,1),2),((2,2),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^1*Y^1*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_pos1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=1*a+1*b+1) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^8)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),8),((0,2),28),((0,3),56),((0,4),70),((0,5),56),
    ((0,6),28),((0,7),8),((0,8),1),((1,0),8),((1,1),72),((1,2),280),
    ((1,3),616),((1,4),840),((1,5),728),((1,6),392),((1,7),120),((1,8),16),
    ((2,0),28),((2,1),280),((2,2),1204),((2,3),2912),((2,4),4340),((2,5),4088),
    ((2,6),2380),((2,7),784),((2,8),112),((3,0),56),((3,1),616),((3,2),2912),
    ((3,3),7728),((3,4),12600),((3,5),12936),((3,6),8176),((3,7),2912),((3,8),448),
    ((4,0),70),((4,1),840),((4,2),4340),((4,3),12600),((4,4),22470),((4,5),25200),
    ((4,6),17360),((4,7),6720),((4,8),1120),((5,0),56),((5,1),728),((5,2),4088),
    ((5,3),12936),((5,4),25200),((5,5),30912),((5,6),23296),((5,7),9856),((5,8),1792),
    ((6,0),28),((6,1),392),((6,2),2380),((6,3),8176),((6,4),17360),((6,5),23296),
    ((6,6),19264),((6,7),8960),((6,8),1792),((7,0),8),((7,1),120),((7,2),784),
    ((7,3),2912),((7,4),6720),((7,5),9856),((7,6),8960),((7,7),4608),((7,8),1024),
    ((8,0),1),((8,1),16),((8,2),112),((8,3),448),((8,4),1120),((8,5),1792),
    ((8,6),1792),((8,7),1024),((8,8),256)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^1*Y^1*2^1) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_pos2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=1*a+1*b+2) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),6),((0,2),15),((0,3),20),((0,4),15),((0,5),6),
    ((0,6),1),((1,0),6),((1,1),54),((1,2),180),((1,3),300),((1,4),270),
    ((1,5),126),((1,6),24),((2,0),15),((2,1),180),((2,2),810),((2,3),1740),
    ((2,4),1935),((2,5),1080),((2,6),240),((3,0),20),((3,1),300),((3,2),1740),
    ((3,3),4900),((3,4),6960),((3,5),4800),((3,6),1280),((4,0),15),((4,1),270),
    ((4,2),1935),((4,3),6960),((4,4),12960),((4,5),11520),((4,6),3840),((5,0),6),
    ((5,1),126),((5,2),1080),((5,3),4800),((5,4),11520),((5,5),13824),((5,6),6144),
    ((6,0),1),((6,1),24),((6,2),240),((6,3),1280),((6,4),3840),((6,5),6144),
    ((6,6),4096)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^1*Y^1*2^2) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem sum_pos4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=1*a+1*b+4) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^8)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),8),((0,2),28),((0,3),56),((0,4),70),((0,5),56),
    ((0,6),28),((0,7),8),((0,8),1),((1,0),8),((1,1),184),((1,2),1064),
    ((1,3),2968),((1,4),4760),((1,5),4648),((1,6),2744),((1,7),904),((1,8),128),
    ((2,0),28),((2,1),1064),((2,2),12964),((2,3),57008),((2,4),125860),((2,5),156968),
    ((2,6),112924),((2,7),43904),((2,8),7168),((3,0),56),((3,1),2968),((3,2),57008),
    ((3,3),471856),((3,4),1604120),((3,5),2737336),((3,6),2511488),((3,7),1189888),((3,8),229376),
    ((4,0),70),((4,1),4760),((4,2),125860),((4,3),1604120),((4,4),9838150),((4,5),25665920),
    ((4,6),32220160),((4,7),19496960),((4,8),4587520),((5,0),56),((5,1),4648),((5,2),156968),
    ((5,3),2737336),((5,4),25665920),((5,5),120795136),((5,6),233504768),((5,7),194510848),((5,8),58720256),
    ((6,0),28),((6,1),2744),((6,2),112924),((6,3),2511488),((6,4),32220160),((6,5),233504768),
    ((6,6),849608704),((6,7),1115684864),((6,8),469762048),((7,0),8),((7,1),904),((7,2),43904),
    ((7,3),1189888),((7,4),19496960),((7,5),194510848),((7,6),1115684864),((7,7),3087007744),((7,8),2147483648),
    ((8,0),1),((8,1),128),((8,2),7168),((8,3),229376),((8,4),4587520),((8,5),58720256),
    ((8,6),469762048),((8,7),2147483648),((8,8),4294967296)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^1*Y^1*2^4) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_neg5 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+5+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),33554432),((0,1),167772160),((0,2),340787200),((0,3),356515840),((0,4),199557120),((0,5),55508992),
    ((0,6),6236160),((0,7),348160),((0,8),10400),((0,9),160),((0,10),1),((1,0),167772160),
    ((1,1),671088640),((1,2),1027604480),((1,3),734003200),((1,4),231669760),((1,5),22937600),((1,6),1003520),
    ((1,7),20480),((1,8),160),((2,0),335544320),((2,1),1006632960),((2,2),1038090240),((2,3),398458880),
    ((2,4),32440320),((2,5),983040),((2,6),10240),((3,0),335544320),((3,1),671088640),((3,2),356515840),
    ((3,3),20971520),((3,4),327680),((4,0),167772160),((4,1),167772160),((4,2),5242880),((5,0),33554432)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^5)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_neg4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+4+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1048576),((0,1),5242880),((0,2),10813440),((0,3),11796480),((0,4),7249920),((0,5),2482176),
    ((0,6),453120),((0,7),46080),((0,8),2640),((0,9),80),((0,10),1),((1,0),5242880),
    ((1,1),20971520),((1,2),32768000),((1,3),24903680),((1,4),9297920),((1,5),1556480),((1,6),128000),
    ((1,7),5120),((1,8),80),((2,0),10485760),((2,1),31457280),((2,2),33423360),((2,3),14417920),
    ((2,4),2088960),((2,5),122880),((2,6),2560),((3,0),10485760),((3,1),20971520),((3,2),11796480),
    ((3,3),1310720),((3,4),40960),((4,0),5242880),((4,1),5242880),((4,2),327680),((5,0),1048576)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^4)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_neg3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+3+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^4)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),4096),((0,1),16384),((0,2),26624),((0,3),22528),((0,4),10624),((0,5),2816),
    ((0,6),416),((0,7),32),((0,8),1),((1,0),16384),((1,1),49152),((1,2),55296),
    ((1,3),28672),((1,4),6912),((1,5),768),((1,6),32),((2,0),24576),((2,1),49152),
    ((2,2),30720),((2,3),6144),((2,4),384),((3,0),16384),((3,1),16384),((3,2),2048),
    ((4,0),4096)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^3)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_neg2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+2+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^3)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),64),((0,1),192),((0,2),240),((0,3),160),((0,4),60),((0,5),12),
    ((0,6),1),((1,0),192),((1,1),384),((1,2),288),((1,3),96),((1,4),12),
    ((2,0),192),((2,1),192),((2,2),48),((3,0),64)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^2)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_neg1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+1+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^2)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),4),((0,1),8),((0,2),8),((0,3),4),((0,4),1),((1,0),8),
    ((1,1),8),((1,2),4),((2,0),4)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^1)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos0 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),6),((0,2),21),((0,3),50),((0,4),90),((0,5),126),
    ((0,6),141),((0,7),126),((0,8),90),((0,9),50),((0,10),21),((0,11),6),
    ((0,12),1),((1,0),6),((1,1),30),((1,2),90),((1,3),180),((1,4),270),
    ((1,5),306),((1,6),270),((1,7),180),((1,8),90),((1,9),30),((1,10),6),
    ((2,0),15),((2,1),60),((2,2),150),((2,3),240),((2,4),285),((2,5),240),
    ((2,6),150),((2,7),60),((2,8),15),((3,0),20),((3,1),60),((3,2),120),
    ((3,3),140),((3,4),120),((3,5),60),((3,6),20),((4,0),15),((4,1),30),
    ((4,2),45),((4,3),30),((4,4),15),((5,0),6),((5,1),6),((5,2),6),
    ((6,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+1) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),5),((0,2),20),((0,3),50),((0,4),105),((0,5),161),
    ((0,6),210),((0,7),200),((0,8),160),((0,9),80),((0,10),32),((1,0),5),
    ((1,1),20),((1,2),70),((1,3),140),((1,4),245),((1,5),280),((1,6),280),
    ((1,7),160),((1,8),80),((2,0),10),((2,1),30),((2,2),90),((2,3),130),
    ((2,4),180),((2,5),120),((2,6),80),((3,0),10),((3,1),20),((3,2),50),
    ((3,3),40),((3,4),40),((4,0),5),((4,1),5),((4,2),10),((5,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^1) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+2) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),5),((0,2),30),((0,3),90),((0,4),285),((0,5),561),
    ((0,6),1140),((0,7),1440),((0,8),1920),((0,9),1280),((0,10),1024),((1,0),5),
    ((1,1),20),((1,2),110),((1,3),260),((1,4),725),((1,5),1040),((1,6),1760),
    ((1,7),1280),((1,8),1280),((2,0),10),((2,1),30),((2,2),150),((2,3),250),
    ((2,4),600),((2,5),480),((2,6),640),((3,0),10),((3,1),20),((3,2),90),
    ((3,3),80),((3,4),160),((4,0),5),((4,1),5),((4,2),20),((5,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^2) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+3) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),6),((0,2),63),((0,3),260),((0,4),1455),((0,5),4326),
    ((0,6),16241),((0,7),34608),((0,8),93120),((0,9),133120),((0,10),258048),((0,11),196608),
    ((0,12),262144),((1,0),6),((1,1),30),((1,2),300),((1,3),1020),((1,4),5310),
    ((1,5),12486),((1,6),42480),((1,7),65280),((1,8),153600),((1,9),122880),((1,10),196608),
    ((2,0),15),((2,1),60),((2,2),570),((2,3),1500),((2,4),7215),((2,5),12000),
    ((2,6),36480),((2,7),30720),((2,8),61440),((3,0),20),((3,1),60),((3,2),540),
    ((3,3),980),((3,4),4320),((3,5),3840),((3,6),10240),((4,0),15),((4,1),30),
    ((4,2),255),((4,3),240),((4,4),960),((5,0),6),((5,1),6),((5,2),48),
    ((6,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^3) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+4) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),6),((0,2),111),((0,3),500),((0,4),4815),((0,5),16326),
    ((0,6),105441),((0,7),261216),((0,8),1232640),((0,9),2048000),((0,10),7274496),((0,11),6291456),
    ((0,12),16777216),((1,0),6),((1,1),30),((1,2),540),((1,3),1980),((1,4),18270),
    ((1,5),48006),((1,6),292320),((1,7),506880),((1,8),2211840),((1,9),1966080),((1,10),6291456),
    ((2,0),15),((2,1),60),((2,2),1050),((2,3),2940),((2,4),25935),((2,5),47040),
    ((2,6),268800),((2,7),245760),((2,8),983040),((3,0),20),((3,1),60),((3,2),1020),
    ((3,3),1940),((3,4),16320),((3,5),15360),((3,6),81920),((4,0),15),((4,1),30),
    ((4,2),495),((4,3),480),((4,4),3840),((5,0),6),((5,1),6),((5,2),96),
    ((6,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^4) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos5 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+5) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^7)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),7),((0,2),245),((0,3),1379),((0,4),24899),((0,5),112021),
    ((0,6),1365287),((0,7),4803905),((0,8),43689184),((0,9),114709504),((0,10),815890432),((0,11),1445986304),
    ((0,12),8220835840),((0,13),7516192768),((0,14),34359738368),((1,0),7),((1,1),42),((1,2),1449),
    ((1,3),6860),((1,4),121065),((1,5),443562),((1,6),5239367),((1,7),14193984),((1,8),123970560),
    ((1,9),224788480),((1,10),1519386624),((1,11),1409286144),((1,12),7516192768),((2,0),21),((2,1),105),
    ((2,2),3570),((2,3),13650),((2,4),235305),((2,5),658581),((2,6),7529760),((2,7),13977600),
    ((2,8),116981760),((2,9),110100480),((2,10),704643072),((3,0),35),((3,1),140),((3,2),4690),
    ((3,3),13580),((3,4),228515),((3,5),434560),((3,6),4802560),((3,7),4587520),((3,8),36700160),
    ((4,0),35),((4,1),105),((4,2),3465),((4,3),6755),((4,4),110880),((4,5),107520),
    ((4,6),1146880),((5,0),21),((5,1),42),((5,2),1365),((5,3),1344),((5,4),21504),
    ((6,0),7),((6,1),7),((6,2),224),((7,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^5) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem twice_pos6 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 0*a+0*b+0+c=0*a+2*b+6) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),6),((0,2),399),((0,3),1940),((0,4),65295),((0,5),249606),
    ((0,6),5613441),((0,7),15974784),((0,8),267448320),((0,9),508559360),((0,10),6694109184),((0,11),6442450944),
    ((0,12),68719476736),((1,0),6),((1,1),30),((1,2),1980),((1,3),7740),((1,4),257310),
    ((1,5),744966),((1,6),16467840),((1,7),31703040),((1,8),519045120),((1,9),503316480),((1,10),6442450944),
    ((2,0),15),((2,1),60),((2,2),3930),((2,3),11580),((2,4),380175),((2,5),741120),
    ((2,6),16097280),((2,7),15728640),((2,8),251658240),((3,0),20),((3,1),60),((3,2),3900),
    ((3,3),7700),((3,4),249600),((3,5),245760),((3,6),5242880),((4,0),15),((4,1),30),
    ((4,2),1935),((4,3),1920),((4,4),61440),((5,0),6),((5,1),6),((5,2),384),
    ((6,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^6) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_neg5 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+5+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,10),1),((1,8),160),((1,9),160),((2,6),10240),((2,7),20480),((2,8),10400),
    ((3,4),327680),((3,5),983040),((3,6),1003520),((3,7),348160),((4,2),5242880),((4,3),20971520),
    ((4,4),32440320),((4,5),22937600),((4,6),6236160),((5,0),33554432),((5,1),167772160),((5,2),356515840),
    ((5,3),398458880),((5,4),231669760),((5,5),55508992),((6,0),167772160),((6,1),671088640),((6,2),1038090240),
    ((6,3),734003200),((6,4),199557120),((7,0),335544320),((7,1),1006632960),((7,2),1027604480),((7,3),356515840),
    ((8,0),335544320),((8,1),671088640),((8,2),340787200),((9,0),167772160),((9,1),167772160),((10,0),33554432)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^5)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_neg4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+4+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,10),1),((1,8),80),((1,9),80),((2,6),2560),((2,7),5120),((2,8),2640),
    ((3,4),40960),((3,5),122880),((3,6),128000),((3,7),46080),((4,2),327680),((4,3),1310720),
    ((4,4),2088960),((4,5),1556480),((4,6),453120),((5,0),1048576),((5,1),5242880),((5,2),11796480),
    ((5,3),14417920),((5,4),9297920),((5,5),2482176),((6,0),5242880),((6,1),20971520),((6,2),33423360),
    ((6,3),24903680),((6,4),7249920),((7,0),10485760),((7,1),31457280),((7,2),32768000),((7,3),11796480),
    ((8,0),10485760),((8,1),20971520),((8,2),10813440),((9,0),5242880),((9,1),5242880),((10,0),1048576)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^4)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_neg3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+3+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^4)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,8),1),((1,6),32),((1,7),32),((2,4),384),((2,5),768),((2,6),416),
    ((3,2),2048),((3,3),6144),((3,4),6912),((3,5),2816),((4,0),4096),((4,1),16384),
    ((4,2),30720),((4,3),28672),((4,4),10624),((5,0),16384),((5,1),49152),((5,2),55296),
    ((5,3),22528),((6,0),24576),((6,1),49152),((6,2),26624),((7,0),16384),((7,1),16384),
    ((8,0),4096)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^3)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_neg2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+2+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^3)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,6),1),((1,4),12),((1,5),12),((2,2),48),((2,3),96),((2,4),60),
    ((3,0),64),((3,1),192),((3,2),288),((3,3),160),((4,0),192),((4,1),384),
    ((4,2),240),((5,0),192),((5,1),192),((6,0),64)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^2)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_neg1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+1+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^2)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,4),1),((1,2),4),((1,3),4),((2,0),4),((2,1),8),((2,2),8),
    ((3,0),8),((3,1),8),((4,0),4)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^1)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos0 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,12),1),((1,10),6),((1,11),6),((2,8),15),((2,9),30),((2,10),21),
    ((3,6),20),((3,7),60),((3,8),90),((3,9),50),((4,4),15),((4,5),60),
    ((4,6),150),((4,7),180),((4,8),90),((5,2),6),((5,3),30),((5,4),120),
    ((5,5),240),((5,6),270),((5,7),126),((6,0),1),((6,1),6),((6,2),45),
    ((6,3),140),((6,4),285),((6,5),306),((6,6),141),((7,0),6),((7,1),30),
    ((7,2),120),((7,3),240),((7,4),270),((7,5),126),((8,0),15),((8,1),60),
    ((8,2),150),((8,3),180),((8,4),90),((9,0),20),((9,1),60),((9,2),90),
    ((9,3),50),((10,0),15),((10,1),30),((10,2),21),((11,0),6),((11,1),6),
    ((12,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos1 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+1) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,10),32),((1,8),80),((1,9),80),((2,6),80),((2,7),160),((2,8),160),
    ((3,4),40),((3,5),120),((3,6),280),((3,7),200),((4,2),10),((4,3),40),
    ((4,4),180),((4,5),280),((4,6),210),((5,0),1),((5,1),5),((5,2),50),
    ((5,3),130),((5,4),245),((5,5),161),((6,0),5),((6,1),20),((6,2),90),
    ((6,3),140),((6,4),105),((7,0),10),((7,1),30),((7,2),70),((7,3),50),
    ((8,0),10),((8,1),20),((8,2),20),((9,0),5),((9,1),5),((10,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^1) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos2 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+2) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^5)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,10),1024),((1,8),1280),((1,9),1280),((2,6),640),((2,7),1280),((2,8),1920),
    ((3,4),160),((3,5),480),((3,6),1760),((3,7),1440),((4,2),20),((4,3),80),
    ((4,4),600),((4,5),1040),((4,6),1140),((5,0),1),((5,1),5),((5,2),90),
    ((5,3),250),((5,4),725),((5,5),561),((6,0),5),((6,1),20),((6,2),150),
    ((6,3),260),((6,4),285),((7,0),10),((7,1),30),((7,2),110),((7,3),90),
    ((8,0),10),((8,1),20),((8,2),30),((9,0),5),((9,1),5),((10,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^2) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+3) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,12),262144),((1,10),196608),((1,11),196608),((2,8),61440),((2,9),122880),((2,10),258048),
    ((3,6),10240),((3,7),30720),((3,8),153600),((3,9),133120),((4,4),960),((4,5),3840),
    ((4,6),36480),((4,7),65280),((4,8),93120),((5,2),48),((5,3),240),((5,4),4320),
    ((5,5),12000),((5,6),42480),((5,7),34608),((6,0),1),((6,1),6),((6,2),255),
    ((6,3),980),((6,4),7215),((6,5),12486),((6,6),16241),((7,0),6),((7,1),30),
    ((7,2),540),((7,3),1500),((7,4),5310),((7,5),4326),((8,0),15),((8,1),60),
    ((8,2),570),((8,3),1020),((8,4),1455),((9,0),20),((9,1),60),((9,2),300),
    ((9,3),260),((10,0),15),((10,1),30),((10,2),63),((11,0),6),((11,1),6),
    ((12,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^3) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos4 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+4) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,12),16777216),((1,10),6291456),((1,11),6291456),((2,8),983040),((2,9),1966080),((2,10),7274496),
    ((3,6),81920),((3,7),245760),((3,8),2211840),((3,9),2048000),((4,4),3840),((4,5),15360),
    ((4,6),268800),((4,7),506880),((4,8),1232640),((5,2),96),((5,3),480),((5,4),16320),
    ((5,5),47040),((5,6),292320),((5,7),261216),((6,0),1),((6,1),6),((6,2),495),
    ((6,3),1940),((6,4),25935),((6,5),48006),((6,6),105441),((7,0),6),((7,1),30),
    ((7,2),1020),((7,3),2940),((7,4),18270),((7,5),16326),((8,0),15),((8,1),60),
    ((8,2),1050),((8,3),1980),((8,4),4815),((9,0),20),((9,1),60),((9,2),540),
    ((9,3),500),((10,0),15),((10,1),30),((10,2),111),((11,0),6),((11,1),6),
    ((12,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^4) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos5 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+5) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^7)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,14),34359738368),((1,12),7516192768),((1,13),7516192768),((2,10),704643072),((2,11),1409286144),((2,12),8220835840),
    ((3,8),36700160),((3,9),110100480),((3,10),1519386624),((3,11),1445986304),((4,6),1146880),((4,7),4587520),
    ((4,8),116981760),((4,9),224788480),((4,10),815890432),((5,4),21504),((5,5),107520),((5,6),4802560),
    ((5,7),13977600),((5,8),123970560),((5,9),114709504),((6,2),224),((6,3),1344),((6,4),110880),
    ((6,5),434560),((6,6),7529760),((6,7),14193984),((6,8),43689184),((7,0),1),((7,1),7),
    ((7,2),1365),((7,3),6755),((7,4),228515),((7,5),658581),((7,6),5239367),((7,7),4803905),
    ((8,0),7),((8,1),42),((8,2),3465),((8,3),13580),((8,4),235305),((8,5),443562),
    ((8,6),1365287),((9,0),21),((9,1),105),((9,2),4690),((9,3),13650),((9,4),121065),
    ((9,5),112021),((10,0),35),((10,1),140),((10,2),3570),((10,3),6860),((10,4),24899),
    ((11,0),35),((11,1),105),((11,2),1449),((11,3),1379),((12,0),21),((12,1),42),
    ((12,2),245),((13,0),7),((13,1),7),((14,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^5) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem progression_pos6 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a) (link : 1*a+0*b+0+c=0*a+2*b+6) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^6)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,12),68719476736),((1,10),6442450944),((1,11),6442450944),((2,8),251658240),((2,9),503316480),((2,10),6694109184),
    ((3,6),5242880),((3,7),15728640),((3,8),519045120),((3,9),508559360),((4,4),61440),((4,5),245760),
    ((4,6),16097280),((4,7),31703040),((4,8),267448320),((5,2),384),((5,3),1920),((5,4),249600),
    ((5,5),741120),((5,6),16467840),((5,7),15974784),((6,0),1),((6,1),6),((6,2),1935),
    ((6,3),7700),((6,4),380175),((6,5),744966),((6,6),5613441),((7,0),6),((7,1),30),
    ((7,2),3900),((7,3),11580),((7,4),257310),((7,5),249606),((8,0),15),((8,1),60),
    ((8,2),3930),((8,3),7740),((8,4),65295),((9,0),20),((9,1),60),((9,2),1980),
    ((9,3),1940),((10,0),15),((10,1),30),((10,2),399),((11,0),6),((11,1),6),
    ((12,0),1)]
  apply accept_grid (width:=42) (limit:=24) (by decide) lo
    (fun X Y => (X^1*Y^0*2^0)*(1+X+Y)+X^0*Y^2*2^6) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


theorem sum_planes {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a)
    (h : c+4=a+b ∨ c+2=a+b ∨ c+1=a+b ∨ c=a+b ∨ c=a+b+1 ∨ c=a+b+2 ∨ c=a+b+4) :
    ∃ m : ℕ, 0<m ∧ m≤8 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  have plane : (c+4=(a+b)+0) ∨ (c+2=(a+b)+0) ∨ (c+1=(a+b)+0) ∨ (c+0=(a+b)+0) ∨ (c+0=(a+b)+1) ∨ (c+0=(a+b)+2) ∨ (c+0=(a+b)+4) := by omega
  rcases plane with link|link|link|link|link|link|link
  · exact ⟨8,by decide,by decide,sum_neg4 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,sum_neg2 lo (by omega)⟩
  · exact ⟨8,by decide,by decide,sum_neg1 lo (by omega)⟩
  · exact ⟨2,by decide,by decide,sum_pos0 lo (by omega)⟩
  · exact ⟨8,by decide,by decide,sum_pos1 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,sum_pos2 lo (by omega)⟩
  · exact ⟨8,by decide,by decide,sum_pos4 lo (by omega)⟩

theorem double_band {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a)
    (h : 2*b≤c+5 ∧ c≤2*b+6) :
    ∃ m : ℕ, 0<m ∧ m≤8 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  have plane : (c+5=(2*b)+0) ∨ (c+4=(2*b)+0) ∨ (c+3=(2*b)+0) ∨ (c+2=(2*b)+0) ∨ (c+1=(2*b)+0) ∨ (c+0=(2*b)+0) ∨ (c+0=(2*b)+1) ∨ (c+0=(2*b)+2) ∨ (c+0=(2*b)+3) ∨ (c+0=(2*b)+4) ∨ (c+0=(2*b)+5) ∨ (c+0=(2*b)+6) := by omega
  rcases plane with link|link|link|link|link|link|link|link|link|link|link|link
  · exact ⟨5,by decide,by decide,twice_neg5 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,twice_neg4 lo (by omega)⟩
  · exact ⟨4,by decide,by decide,twice_neg3 lo (by omega)⟩
  · exact ⟨3,by decide,by decide,twice_neg2 lo (by omega)⟩
  · exact ⟨2,by decide,by decide,twice_neg1 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,twice_pos0 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,twice_pos1 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,twice_pos2 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,twice_pos3 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,twice_pos4 lo (by omega)⟩
  · exact ⟨7,by decide,by decide,twice_pos5 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,twice_pos6 lo (by omega)⟩

theorem third_band {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a)
    (h : 2*b≤a+c+5 ∧ a+c≤2*b+6) :
    ∃ m : ℕ, 0<m ∧ m≤8 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  have plane : ((a+c)+5=(2*b)+0) ∨ ((a+c)+4=(2*b)+0) ∨ ((a+c)+3=(2*b)+0) ∨ ((a+c)+2=(2*b)+0) ∨ ((a+c)+1=(2*b)+0) ∨ ((a+c)+0=(2*b)+0) ∨ ((a+c)+0=(2*b)+1) ∨ ((a+c)+0=(2*b)+2) ∨ ((a+c)+0=(2*b)+3) ∨ ((a+c)+0=(2*b)+4) ∨ ((a+c)+0=(2*b)+5) ∨ ((a+c)+0=(2*b)+6) := by omega
  rcases plane with link|link|link|link|link|link|link|link|link|link|link|link
  · exact ⟨5,by decide,by decide,progression_neg5 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,progression_neg4 lo (by omega)⟩
  · exact ⟨4,by decide,by decide,progression_neg3 lo (by omega)⟩
  · exact ⟨3,by decide,by decide,progression_neg2 lo (by omega)⟩
  · exact ⟨2,by decide,by decide,progression_neg1 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,progression_pos0 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,progression_pos1 lo (by omega)⟩
  · exact ⟨5,by decide,by decide,progression_pos2 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,progression_pos3 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,progression_pos4 lo (by omega)⟩
  · exact ⟨7,by decide,by decide,progression_pos5 lo (by omega)⟩
  · exact ⟨6,by decide,by decide,progression_pos6 lo (by omega)⟩

/-- A bounded exponent for each member of the 43-plane union. -/
theorem on_any_plane {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*b+i*a+42≤j'*b+i'*a ∨ j'*b+i'*a+42≤j*b+i*a)
    (hit : (c+4=a+b ∨ c+2=a+b ∨ c+1=a+b ∨ c=a+b ∨ c=a+b+1 ∨ c=a+b+2 ∨ c=a+b+4) ∨ (2*b≤c+5 ∧ c≤2*b+6) ∨ (2*a≤c+5 ∧ c≤2*a+6) ∨ (2*b≤a+c+5 ∧ a+c≤2*b+6)) :
    ∃ m : ℕ, 0<m ∧ m≤8 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  rcases hit with h|h|h|h
  · exact sum_planes lo h
  · exact double_band lo h
  · have swap : ∀ i j i' j' : ℕ, i+j≤24 → i'+j'≤24 → (i≠i' ∨ j≠j') →
        j*a+i*b+42≤j'*a+i'*b ∨ j'*a+i'*b+42≤j*a+i*b := by
      intro i j u v hij huv ne
      have g := lo j i v u (by omega) (by omega) (by rcases ne with h|h; exact Or.inr h; exact Or.inl h)
      omega
    have e : 1+2^b+2^a+2^c = 1+2^a+2^b+2^c := by omega
    simpa only [e] using double_band swap h
  · exact third_band lo h

/-- A finite coefficient certificate for an arbitrary polynomial in the two separated positions. -/
theorem accept_square {a b z t m width limit : ℕ} (wpos : 0<width)
    (lo : ∀ i j i' j' : ℕ, (i≤limit ∧ j≤limit) → (i'≤limit ∧ j'≤limit) → (i ≠ i' ∨ j ≠ j') →
      j*b+i*a+width ≤ j'*b+i'*a ∨ j'*b+i'*a+width ≤ j*b+i*a)
    (P : ℕ→ℕ→ℕ) (L : List ((ℕ×ℕ)×ℕ))
    (evaluation : 2^t*z = P (2^a) (2^b))
    (expansion : ∀ x y : ℕ, P x y ^ m = (L.map (fun p => p.2*x^p.1.1*y^p.1.2)).sum)
    (box : L.all (fun p => decide ((p.1.1≤limit ∧ p.1.2≤limit) ∧ p.2<2^width)) = true)
    (distinct : (L.map Prod.fst).Nodup)
    (weight : Odd (L.map (fun p => (Nat.digits 2 p.2).sum)).sum) :
    Odd (Nat.digits 2 (z^m)).sum := by
  let basis (p : (ℕ×ℕ)×ℕ) := (p.1.2*b+p.1.1*a,p.2)
  let xs := L.map basis
  have bounds (p) (hp:p∈L) := of_decide_eq_true (List.all_eq_true.mp box p hp)
  have small (p : ℕ×ℕ) (hp:p∈xs) : p.2<2^width := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (bounds v hv).2
  have sep : xs.Pairwise (fun p q => p.1+width≤q.1 ∨ q.1+width≤p.1) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have dd : L.Pairwise (fun p q => p.1 ≠ q.1) := List.pairwise_map.mp distinct
    have ne := List.pairwise_iff_getElem.mp dd i j hi hj hij
    have near := lo L[i].1.1 L[i].1.2 L[j].1.1 L[j].1.2
      (bounds _ (List.getElem_mem hi)).1 (bounds _ (List.getElem_mem hj)).1
      (by by_contra! eq; exact ne (Prod.ext eq.1 eq.2))
    exact near
  have packed := wt_packed_unordered width xs wpos small sep
  have ex : (xs.map (fun v => 2^v.1*v.2)).sum = P (2^a) (2^b)^m := by
    rw [expansion]
    unfold xs
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    dsimp [basis]
    rw [pow_add,pow_mul',pow_mul']
    ring
  rw [ex,←evaluation,mul_pow,←pow_mul,wt_shift] at packed
  rw [packed]
  simpa [xs,List.map_map,basis,Function.comp_def] using weight


theorem axial_to_square {a b w D : ℕ}
    (ax : ∀ i j : ℕ, i≤D → j≤D → (i≠0 ∨ j≠0) → w≤Nat.dist (i*a) (j*b)) :
    ∀ i j u v : ℕ, (i≤D ∧ j≤D) → (u≤D ∧ v≤D) → (i≠u ∨ j≠v) →
      j*b+i*a+w≤v*b+u*a ∨ v*b+u*a+w≤j*b+i*a := by
  have mulgap {i u : ℕ} (h:i≤u) (t : ℕ) : i*t+(u-i)*t=u*t := by
    rw [←Nat.add_mul]; congr 1; omega
  have ordered (i j u v : ℕ) (h:u≤D) (h':j≤D) (h'':v≤D)
      (ne:i≠u ∨ j≠v) (hu:i≤u) :
      j*b+i*a+w≤v*b+u*a ∨ v*b+u*a+w≤j*b+i*a := by
    have ia := mulgap hu a
    by_cases vv : v≤j
    · have jb := mulgap vv b
      have g := ax (u-i) (j-v) (by omega) (by omega) (by omega)
      unfold Nat.dist at g
      omega
    · have vv' : j≤v := by omega
      have jb := mulgap vv' b
      by_cases z:i=u
      · have g := ax 0 (v-j) (by omega) (by omega) (by omega)
        simp only [Nat.zero_mul, Nat.dist_zero_left] at g
        omega
      · have g := ax (u-i) 0 (by omega) (by omega) (by omega)
        simp only [Nat.zero_mul,Nat.dist_zero_right] at g
        omega
  intro i j u v hi hu ne
  by_cases h:i≤u
  · exact ordered _ _ _ _ hu.1 hi.2 hu.2 ne h
  · exact (ordered u v i j hi.1 hu.2 hi.2 (by omega) (by omega)).symm


set_option maxRecDepth 16000 in
set_option maxHeartbeats 64000000 in
theorem wide_neg3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, (i≤22 ∧ j≤22) → (i'≤22 ∧ j'≤22) → (i≠i' ∨ j≠j') →
        j*b+i*a+98≤j'*b+i'*a ∨ j'*b+i'*a+98≤j*b+i*a) (link : 0*a+0*b+3+c=1*a+1*b+0) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^22)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),73786976294838206464),((0,1),1623313478486440542208),((0,2),17044791524107625693184),((0,3),113631943494050837954560),((0,4),539751731596741480284160),((0,5),1943106233748269329022976),
    ((0,6),5505467662286763098898432),((0,7),12583926085226887083196416),((0,8),23594861409800413280993280),((0,9),36703117748578420659322880),((0,10),47714053073151946857119744),((0,11),52051694261620305662312448),
    ((0,12),47714053073151946857119744),((0,13),36703117748578420659322880),((0,14),23594861409800413280993280),((0,15),12583926085226887083196416),((0,16),5505467662286763098898432),((0,17),1943106233748269329022976),
    ((0,18),539751731596741480284160),((0,19),113631943494050837954560),((0,20),17044791524107625693184),((0,21),1623313478486440542208),((0,22),73786976294838206464),((1,0),1623313478486440542208),
    ((1,1),34292497233026056454144),((1,2),345157028363179420286976),((1,3),2201618905197234985369600),((1,4),9985407034539717385256960),((1,5),34247247369813246924029952),((1,6),92216583343303281906548736),
    ((1,7),199769826602976832445743104),((1,8),353922921147006199214899200),((1,9),518431538198670191812935680),((1,10),632211203219263295856836608),((1,11),644139716487551282571116544),((1,12),548711610341247388856877056),
    ((1,13),389970626078645719505305600),((1,14),230049898745554029489684480),((1,15),111682344006388622863368192),((1,16),44043741298294104791187456),((1,17),13844631915456418969288704),((1,18),3373448322479634251776000),
    ((1,19),610771696280523254005760),((1,20),76701561858484315619328),((1,21),5884511359513346965504),((1,22),202914184810805067776),((2,0),17044791524107625693184),((2,1),345157028363179420286976),
    ((2,2),3324000672068551191822336),((2,3),20246016432229089143685120),((2,4),87490382243509314319810560),((2,5),285211561872363157450653696),((2,6),728012075405201189155897344),((2,7),1490605369564141109026750464),
    ((2,8),2487783199895831075314728960),((2,9),3420271785195651575190650880),((2,10),3898387242492367658060611584),((2,11),3694856984852203884748210176),((2,12),2912048301620804756623589376),((2,13),1902827260777862496056770560),
    ((2,14),1024533122778677320435630080),((2,15),450071981391942883334946816),((2,16),158970378748530284480692224),((2,17),44205666817773127235272704),((2,18),9386619957299582305566720),((2,19),1454133776900431816949760),
    ((2,20),152870473981840267935744),((2,21),9587695232310539452416),((2,22),266324867564181651456),((3,0),113631943494050837954560),((3,1),2201618905197234985369600),((3,2),20246016432229089143685120),
    ((3,3),117497427009355297807400960),((3,4),482643468307564371944407040),((3,5),1491675596044447772993126400),((3,6),3599414541550529452588400640),((3,7),6944631318381412265219850240),((3,8),10882761155560912494400634880),
    ((3,9),13992203412323290569632645120),((3,10),14847271358622203463430307840),((3,11),13033764575802795483274936320),((3,12),9458938255712739464839168000),((3,13),5653283734157014472725626880),((3,14),2762626468349053076892549120),
    ((3,15),1091631009912797245703454720),((3,16),343231499570690386946949120),((3,17),83948261504905698355445760),((3,18),15467260558569123044392960),((3,19),2049147918516740989911040),((3,20),181766722112553977118720),
    ((3,21),9543307754383175843840),((3,22),221937389636818042880),((4,0),539751731596741480284160),((4,1),9985407034539717385256960),((4,2),87490382243509314319810560),((4,3),482643468307564371944407040),
    ((4,4),1879677103440171102864670720),((4,5),5492351537078572164694671360),((4,6),12490549920437833600314900480),((4,7),22633601225919501521953751040),((4,8),33182889108283796358923550720),((4,9),39741716536366125640381890560),
    ((4,10),39090693193156294586631454720),((4,11),31635255911088917265336238080),((4,12),21033498520429505010844303360),((4,13),11435843806145752791850680320),((4,14),5043269135667976666569768960),((4,15),1782287627000060514926592000),
    ((4,16),496217908096442187707842560),((4,17),106330036921957296730275840),((4,18),16983730999783796129136640),((4,19),1933407569821140380549120),((4,20),146665936832805973524480),((4,21),6588766254843035648000),
    ((4,22),131775325096860712960),((5,0),1943106233748269329022976),((5,1),34247247369813246924029952),((5,2),285211561872363157450653696),((5,3),1491675596044447772993126400),((5,4),5492351537078572164694671360),
    ((5,5),15125968692952364624495247360),((5,6),32311569212309193810750996480),((5,7),54790142665198036788424212480),((5,8),74853378676287405788579758080),((5,9),83149100953358354878310645760),((5,10),75461166983369062171734441984),
    ((5,11),56016566233471372547460169728),((5,12),33939893600064858260980629504),((5,13),16694218436253129044561756160),((5,14),6607680164917175711422218240),((5,15),2078026403333631642269908992),((5,16),510387497963587465195290624),
    ((5,17),95698693598857787502231552),((5,18),13291254615244662091284480),((5,19),1311691586014151536803840),((5,20),86339193003463139131392),((5,21),3380037088734477287424),((5,22),59298896293587320832),
    ((6,0),5505467662286763098898432),((6,1),92216583343303281906548736),((6,2),728012075405201189155897344),((6,3),3599414541550529452588400640),((6,4),12490549920437833600314900480),((6,5),32311569212309193810750996480),
    ((6,6),64594990801320817790885560320),((6,7),102087427512766459250957352960),((6,8),129401987597305495179252203520),((6,9),132697703385061633192749957120),((6,10),110557576322131793646565982208),((6,11),74881857979313638090393780224),
    ((6,12),41120374428557904759610146816),((6,13),18200290124182264834078801920),((6,14),6434006039256049551566438400),((6,15),1793955495264073165993672704),((6,16),388110100146752525363576832),((6,17),63798437245448433149411328),
    ((6,18),7753404814006909182935040),((6,19),670374022599004662005760),((6,20),38811127624152901484544),((6,21),1344108315987979272192),((6,22),21001692437312176128),((7,0),12583926085226887083196416),
    ((7,1),199769826602976832445743104),((7,2),1490605369564141109026750464),((7,3),6944631318381412265219850240),((7,4),22633601225919501521953751040),((7,5),54790142665198036788424212480),((7,6),102087427512766459250957352960),
    ((7,7),149710975602505681262912471040),((7,8),175232832480697296075651809280),((7,9),165048200284388006987563008000),((7,10),125568460847645130831087796224),((7,11),77177950625680840131688267776),((7,12),38206293205112553058961719296),
    ((7,13),15143048344034882207392727040),((7,14),4763334066888163863067361280),((7,15),1175423076360017531080015872),((7,16),224244436908009145749209088),((7,17),32469162552087994410467328),((7,18),3481030521484493193216000),
    ((7,19),266511477029491515064320),((7,20),13735106854002163187712),((7,21),426034332299761287168),((7,22),6000483553517764608),((8,0),23594861409800413280993280),((8,1),353922921147006199214899200),
    ((8,2),2487783199895831075314728960),((8,3),10882761155560912494400634880),((8,4),33182889108283796358923550720),((8,5),74853378676287405788579758080),((8,6),129401987597305495179252203520),((8,7),175232832480697296075651809280),
    ((8,8),188417238327447403112190443520),((8,9),162118332318443538757221089280),((8,10),112005703712544520688778608640),((8,11),62133061721773882096673095680),((8,12),27592320215706101794744565760),((8,13),9755495399307556967310950400),
    ((8,14),2724907931740925793298022400),((8,15),595416758361020482883420160),((8,16),100531344363375774243225600),((8,17),12905625322103858811371520),((8,18),1231266878825189615861760),((8,19),84308669078035067043840),
    ((8,20),3908283702006062776320),((8,21),109696339962746634240),((8,22),1406363332855726080),((9,0),36703117748578420659322880),((9,1),518431538198670191812935680),((9,2),3420271785195651575190650880),
    ((9,3),13992203412323290569632645120),((9,4),39741716536366125640381890560),((9,5),83149100953358354878310645760),((9,6),132697703385061633192749957120),((9,7),165048200284388006987563008000),((9,8),162118332318443538757221089280),
    ((9,9),126702425407250072136937635840),((9,10),79051678318627648137288744960),((9,11),39378637859348714147020800000),((9,12),15624177810983476830268293120),((9,13),4916210629882242690082406400),((9,14),1219436924913444620913868800),
    ((9,15),236610130375545034490511360),((9,16),35547441648793486004060160),((9,17),4075736922913361583144960),((9,18),348994256779350365962240),((9,19),21565566002491052523520),((9,20),907338743580752609280),
    ((9,21),23244060640254361600),((9,22),273459536944168960),((10,0),47714053073151946857119744),((10,1),632211203219263295856836608),((10,2),3898387242492367658060611584),((10,3),14847271358622203463430307840),
    ((10,4),39090693193156294586631454720),((10,5),75461166983369062171734441984),((10,6),110557576322131793646565982208),((10,7),125568460847645130831087796224),((10,8),112005703712544520688778608640),((10,9),79051678318627648137288744960),
    ((10,10),44304647624266431163438989312),((10,11),19733479319663890049997471744),((10,12),6976980486758795878242189312),((10,13),1953022226372934603783536640),((10,14),431130003370407840542883840),((10,15),74621666416235455193284608),
    ((10,16),10039153913222144716701696),((10,17),1035763354494166817046528),((10,18),80236429292409915965440),((10,19),4510373237472886784000),((10,20),173571604586887643136),((10,21),4088220077315325952),
    ((10,22),44437174753427456),((11,0),52051694261620305662312448),((11,1),644139716487551282571116544),((11,2),3694856984852203884748210176),((11,3),13033764575802795483274936320),((11,4),31635255911088917265336238080),
    ((11,5),56016566233471372547460169728),((11,6),74881857979313638090393780224),((11,7),77177950625680840131688267776),((11,8),62133061721773882096673095680),((11,9),39378637859348714147020800000),((11,10),19733479319663890049997471744),
    ((11,11),7835495523278503345014177792),((11,12),2466684914957986256249683968),((11,13),615291216552323658547200000),((11,14),121353636175339613470064640),((11,15),18842273101972861360275456),((11,16),2285212951028858584301568),
    ((11,17),213686242040524950208512),((11,18),15084865527672251351040),((11,19),776872907626795499520),((11,20),27528829759748308992),((11,21),599901859171270656),((11,22),6059614739103744),
    ((12,0),47714053073151946857119744),((12,1),548711610341247388856877056),((12,2),2912048301620804756623589376),((12,3),9458938255712739464839168000),((12,4),21033498520429505010844303360),((12,5),33939893600064858260980629504),
    ((12,6),41120374428557904759610146816),((12,7),38206293205112553058961719296),((12,8),27592320215706101794744565760),((12,9),15624177810983476830268293120),((12,10),6976980486758795878242189312),((12,11),2466684914957986256249683968),
    ((12,12),692260119129162986928734208),((12,13),154397809216069625268142080),((12,14),27345142507945439621283840),((12,15),3832045313954014002413568),((12,16),421743684090163397394432),((12,17),35982688419041186414592),
    ((12,18),2329986881801861201920),((12,19),110620791901813473280),((12,20),3630656043526127616),((12,21),73599070685364224),((12,22),694330855522304),((13,0),36703117748578420659322880),
    ((13,1),389970626078645719505305600),((13,2),1902827260777862496056770560),((13,3),5653283734157014472725626880),((13,4),11435843806145752791850680320),((13,5),16694218436253129044561756160),((13,6),18200290124182264834078801920),
    ((13,7),15143048344034882207392727040),((13,8),9755495399307556967310950400),((13,9),4916210629882242690082406400),((13,10),1953022226372934603783536640),((13,11),615291216552323658547200000),((13,12),154397809216069625268142080),
    ((13,13),30933209327941912142807040),((13,14),4947458872022813072424960),((13,15),629608918321182277632000),((13,16),63275195782213989826560),((13,17),4956072625718018703360),((13,18),296098862114296299520),
    ((13,19),13031254906508410880),((13,20),398172040609136640),((13,21),7544171795578880),((13,22),66762582261760),((14,0),23594861409800413280993280),((14,1),230049898745554029489684480),
    ((14,2),1024533122778677320435630080),((14,3),2762626468349053076892549120),((14,4),5043269135667976666569768960),((14,5),6607680164917175711422218240),((14,6),6434006039256049551566438400),((14,7),4763334066888163863067361280),
    ((14,8),2724907931740925793298022400),((14,9),1219436924913444620913868800),((14,10),431130003370407840542883840),((14,11),121353636175339613470064640),((14,12),27345142507945439621283840),((14,13),4947458872022813072424960),
    ((14,14),718754723844327557038080),((14,15),83557525863979957616640),((14,16),7712959503966897438720),((14,17),557701130779738767360),((14,18),30903973717506785280),((14,19),1266920142290288640),
    ((14,20),36202010231439360),((14,21),643782043238400),((14,22),5364850360320),((15,0),12583926085226887083196416),((15,1),111682344006388622863368192),((15,2),450071981391942883334946816),
    ((15,3),1091631009912797245703454720),((15,4),1782287627000060514926592000),((15,5),2078026403333631642269908992),((15,6),1793955495264073165993672704),((15,7),1175423076360017531080015872),((15,8),595416758361020482883420160),
    ((15,9),236610130375545034490511360),((15,10),74621666416235455193284608),((15,11),18842273101972861360275456),((15,12),3832045313954014002413568),((15,13),629608918321182277632000),((15,14),83557525863979957616640),
    ((15,15),8923469519764523581440),((15,16),760610606616485560320),((15,17),51027296730501611520),((15,18),2634897970817925120),((15,19),101057686237347840),((15,20),2711395372105728),
    ((15,21),45422399717376),((15,22),357656690688),((16,0),5505467662286763098898432),((16,1),44043741298294104791187456),((16,2),158970378748530284480692224),((16,3),343231499570690386946949120),
    ((16,4),496217908096442187707842560),((16,5),510387497963587465195290624),((16,6),388110100146752525363576832),((16,7),224244436908009145749209088),((16,8),100531344363375774243225600),((16,9),35547441648793486004060160),
    ((16,10),10039153913222144716701696),((16,11),2285212951028858584301568),((16,12),421743684090163397394432),((16,13),63275195782213989826560),((16,14),7712959503966897438720),((16,15),760610606616485560320),
    ((16,16),60158773140349255680),((16,17),3761561728584253440),((16,18),181761423597895680),((16,19),6547296910049280),((16,20),165530781351936),((16,21),2620952936448),
    ((16,22),19559350272),((17,0),1943106233748269329022976),((17,1),13844631915456418969288704),((17,2),44205666817773127235272704),((17,3),83948261504905698355445760),((17,4),106330036921957296730275840),
    ((17,5),95698693598857787502231552),((17,6),63798437245448433149411328),((17,7),32469162552087994410467328),((17,8),12905625322103858811371520),((17,9),4075736922913361583144960),((17,10),1035763354494166817046528),
    ((17,11),213686242040524950208512),((17,12),35982688419041186414592),((17,13),4956072625718018703360),((17,14),557701130779738767360),((17,15),51027296730501611520),((17,16),3761561728584253440),
    ((17,17),220111814166773760),((17,18),9990529246494720),((17,19),339167762841600),((17,20),8106200137728),((17,21),121670664192),((17,22),862912512),
    ((18,0),539751731596741480284160),((18,1),3373448322479634251776000),((18,2),9386619957299582305566720),((18,3),15467260558569123044392960),((18,4),16983730999783796129136640),((18,5),13291254615244662091284480),
    ((18,6),7753404814006909182935040),((18,7),3481030521484493193216000),((18,8),1231266878825189615861760),((18,9),348994256779350365962240),((18,10),80236429292409915965440),((18,11),15084865527672251351040),
    ((18,12),2329986881801861201920),((18,13),296098862114296299520),((18,14),30903973717506785280),((18,15),2634897970817925120),((18,16),181761423597895680),((18,17),9990529246494720),
    ((18,18),427389091655680),((18,19),13717552414720),((18,20),310828277760),((18,21),4434411520),((18,22),29962240),((19,0),113631943494050837954560),
    ((19,1),610771696280523254005760),((19,2),1454133776900431816949760),((19,3),2049147918516740989911040),((19,4),1933407569821140380549120),((19,5),1311691586014151536803840),((19,6),670374022599004662005760),
    ((19,7),266511477029491515064320),((19,8),84308669078035067043840),((19,9),21565566002491052523520),((19,10),4510373237472886784000),((19,11),776872907626795499520),((19,12),110620791901813473280),
    ((19,13),13031254906508410880),((19,14),1266920142290288640),((19,15),101057686237347840),((19,16),6547296910049280),((19,17),339167762841600),((19,18),13717552414720),
    ((19,19),417434716160),((19,20),8991037440),((19,21),122214400),((19,22),788480),((20,0),17044791524107625693184),((20,1),76701561858484315619328),
    ((20,2),152870473981840267935744),((20,3),181766722112553977118720),((20,4),146665936832805973524480),((20,5),86339193003463139131392),((20,6),38811127624152901484544),((20,7),13735106854002163187712),
    ((20,8),3908283702006062776320),((20,9),907338743580752609280),((20,10),173571604586887643136),((20,11),27528829759748308992),((20,12),3630656043526127616),((20,13),398172040609136640),
    ((20,14),36202010231439360),((20,15),2711395372105728),((20,16),165530781351936),((20,17),8106200137728),((20,18),310828277760),((20,19),8991037440),
    ((20,20),184519104),((20,21),2395008),((20,22),14784),((21,0),1623313478486440542208),((21,1),5884511359513346965504),((21,2),9587695232310539452416),
    ((21,3),9543307754383175843840),((21,4),6588766254843035648000),((21,5),3380037088734477287424),((21,6),1344108315987979272192),((21,7),426034332299761287168),((21,8),109696339962746634240),
    ((21,9),23244060640254361600),((21,10),4088220077315325952),((21,11),599901859171270656),((21,12),73599070685364224),((21,13),7544171795578880),((21,14),643782043238400),
    ((21,15),45422399717376),((21,16),2620952936448),((21,17),121670664192),((21,18),4434411520),((21,19),122214400),((21,20),2395008),
    ((21,21),29744),((21,22),176),((22,0),73786976294838206464),((22,1),202914184810805067776),((22,2),266324867564181651456),((22,3),221937389636818042880),
    ((22,4),131775325096860712960),((22,5),59298896293587320832),((22,6),21001692437312176128),((22,7),6000483553517764608),((22,8),1406363332855726080),((22,9),273459536944168960),
    ((22,10),44437174753427456),((22,11),6059614739103744),((22,12),694330855522304),((22,13),66762582261760),((22,14),5364850360320),((22,15),357656690688),
    ((22,16),19559350272),((22,17),862912512),((22,18),29962240),((22,19),788480),((22,20),14784),((22,21),176),
    ((22,22),1)]
  apply accept_square (width:=98) (limit:=22) (by decide) lo
    (fun X Y => (X^0*Y^0*2^3)*(1+X+Y)+X^1*Y^1*2^0) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


set_option maxRecDepth 16000 in
set_option maxHeartbeats 64000000 in
theorem wide_pos3 {a b c : ℕ} (lo : ∀ i j i' j' : ℕ, (i≤22 ∧ j≤22) → (i'≤22 ∧ j'≤22) → (i≠i' ∨ j≠j') →
        j*b+i*a+98≤j'*b+i'*a ∨ j'*b+i'*a+98≤j*b+i*a) (link : 0*a+0*b+0+c=1*a+1*b+3) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^22)).sum := by
  let L : List ((ℕ×ℕ)×ℕ) := [((0,0),1),((0,1),22),((0,2),231),((0,3),1540),((0,4),7315),((0,5),26334),
    ((0,6),74613),((0,7),170544),((0,8),319770),((0,9),497420),((0,10),646646),((0,11),705432),
    ((0,12),646646),((0,13),497420),((0,14),319770),((0,15),170544),((0,16),74613),((0,17),26334),
    ((0,18),7315),((0,19),1540),((0,20),231),((0,21),22),((0,22),1),((1,0),22),
    ((1,1),638),((1,2),8316),((1,3),66220),((1,4),365750),((1,5),1501038),((1,6),4775232),
    ((1,7),12108624),((1,8),24942060),((1,9),42280700),((1,10),59491432),((1,11),69837768),((1,12),68544476),
    ((1,13),56208460),((1,14),38372400),((1,15),21659088),((1,16),9998142),((1,17),3713094),((1,18),1082620),
    ((1,19),238700),((1,20),37422),((1,21),3718),((1,22),176),((2,0),231),((2,1),8316),
    ((2,2),132594),((2,3),1261260),((2,4),8141595),((2,5),38342304),((2,6),137884824),((2,7),390375216),
    ((2,8),888640830),((2,9),1650439560),((2,10),2525799276),((2,11),3204777576),((2,12),3381311934),((2,13),2966612880),
    ((2,14),2157807960),((2,15),1292894064),((2,16),631449819),((2,17),247381596),((2,18),75885810),((2,19),17560620),
    ((2,20),2883111),((2,21),299376),((2,22),14784),((3,0),1540),((3,1),66220),((3,2),1261260),
    ((3,3),14218820),((3,4),107325680),((3,5),582508080),((3,6),2381646960),((3,7),7574711760),((3,8),19169571960),
    ((3,9),39227536040),((3,10),65634569000),((3,11),90439909560),((3,12),103023640720),((3,13),97090414960),((3,14),75514325040),
    ((3,15),48188059920),((3,16),24975955620),((3,17),10350578700),((3,18),3349011820),((3,19),815302180),((3,20),140484960),
    ((3,21),15276800),((3,22),788480),((4,0),7315),((4,1),365750),((4,2),8141595),((4,3),107325680),
    ((4,4),942786460),((4,5),5902502760),((4,6),27545627340),((4,7),98936838000),((4,8),279957675690),((4,9),634816854980),
    ((4,10),1167593717290),((4,11),1756109475120),((4,12),2169969381580),((4,13),2206108436840),((4,14),1842020375580),((4,15),1256417260560),
    ((4,16),693364805595),((4,17),304886756790),((4,18),104343039955),((4,19),26792094560),((4,20),4856691840),((4,21),554301440),
    ((4,22),29962240),((5,0),26334),((5,1),1501038),((5,2),38342304),((5,3),582508080),((5,4),5902502760),
    ((5,5),42498757224),((5,6),226657580688),((5,7),922829103504),((5,8),2934399463380),((5,9),7413722274420),((5,10),15072340531248),
    ((5,11),24876352637136),((5,12),33511490020008),((5,13),36925618542120),((5,14),33241577790960),((5,15),24331711163760),((5,16),14349219240510),
    ((5,17),6717279485070),((5,18),2439094054320),((5,19),662437036800),((5,20),126659377152),((5,21),15208833024),((5,22),862912512),
    ((6,0),74613),((6,1),4775232),((6,2),137884824),((6,3),2381646960),((6,4),27545627340),((6,5),226657580688),
    ((6,6),1378844061672),((6,7),6373410227184),((6,8),22858181265150),((6,9),64660419682320),((6,10),146088916709736),((6,11),266033801137104),
    ((6,12),392779413694668),((6,13),471436945961520),((6,14),459728211400920),((6,15),362687400158160),((6,16),229487507401845),((6,17),114793753924080),
    ((6,18),44375347558080),((6,19),12787689277440),((6,20),2586418458624),((6,21),327619117056),((6,22),19559350272),((7,0),170544),
    ((7,1),12108624),((7,2),390375216),((7,3),7574711760),((7,4),98936838000),((7,5),922829103504),((7,6),6373410227184),
    ((7,7),33407533134096),((7,8),135382096769040),((7,9),430391319924720),((7,10),1085888163888528),((7,11),2193529287117168),((7,12),3568870307834832),
    ((7,13),4690951990494000),((7,14),4980416647433040),((7,15),4255041847116720),((7,16),2901499201265280),((7,17),1557229514480640),((7,18),643285637406720),
    ((7,19),197378293432320),((7,20),42365552689152),((7,21),5677799964672),((7,22),357656690688),((8,0),319770),((8,1),24942060),
    ((8,2),888640830),((8,3),19169571960),((8,4),279957675690),((8,5),2934399463380),((8,6),22858181265150),((8,7),135382096769040),
    ((8,8),619572331684350),((8,9),2218142844710100),((8,10),6273767261451690),((8,11),14127422610220920),((8,12),25467148523726910),((8,13),36861441075971820),
    ((8,14),42841119995375130),((8,15),39843333179464320),((8,16),29422605529658880),((8,17),17019687828971520),((8,18),7544915458375680),((8,19),2474453402910720),
    ((8,20),565656409866240),((8,21),80472755404800),((8,22),5364850360320),((9,0),497420),((9,1),42280700),((9,2),1650439560),
    ((9,3),39227536040),((9,4),634816854980),((9,5),7413722274420),((9,6),64660419682320),((9,7),430391319924720),((9,8),2218142844710100),
    ((9,9),8942535041355300),((9,10),28420213877295240),((9,11),71629324992225000),((9,12),143794165194099420),((9,13),230470369219347180),((9,14),294891528607774560),
    ((9,15),300220927391616000),((9,16),241375716332298240),((9,17),151247333548523520),((9,18),72289761258373120),((9,19),25451669739274240),((9,20),6221438134517760),
    ((9,21),943021474447360),((9,22),66762582261760),((10,0),646646),((10,1),59491432),((10,2),2525799276),((10,3),65634569000),
    ((10,4),1167593717290),((10,5),15072340531248),((10,6),146088916709736),((10,7),1085888163888528),((10,8),6273767261451690),((10,9),28420213877295240),
    ((10,10),101528428593283692),((10,11),287159918220479304),((10,12),644717476450989942),((10,13),1150353321552795360),((10,14),1629897505518522240),((10,15),1827261597611433984),
    ((10,16),1608824478493360128),((10,17),1098104504975622144),((10,18),568844453564907520),((10,19),216056234183229440),((10,20),56729000680095744),((10,21),9199883835670528),
    ((10,22),694330855522304),((11,0),705432),((11,1),69837768),((11,2),3204777576),((11,3),90439909560),((11,4),1756109475120),
    ((11,5),24876352637136),((11,6),266033801137104),((11,7),2193529287117168),((11,8),14127422610220920),((11,9),71629324992225000),((11,10),287159918220479304),
    ((11,11),912171733015973976),((11,12),2297279345763834432),((11,13),4584276799502400000),((11,14),7233240376433111040),((11,15),8984695960031920128),((11,16),8717395595660623872),
    ((11,17),6521186585709379584),((11,18),3682828497966858240),((11,19),1517329897708584960),((11,20),430137964996067328),((11,21),74987732396408832),((11,22),6059614739103744),
    ((12,0),646646),((12,1),68544476),((12,2),3381311934),((12,3),103023640720),((12,4),2169969381580),((12,5),33511490020008),
    ((12,6),392779413694668),((12,7),3568870307834832),((12,8),25467148523726910),((12,9),143794165194099420),((12,10),644717476450989942),((12,11),2297279345763834432),
    ((12,12),6497819429970156288),((12,13),14551149505175162880),((12,14),25697350702906122240),((12,15),35582383354299285504),((12,16),38296332981957033984),((12,17),31608989089787805696),
    ((12,18),19588971995217264640),((12,19),8809322729439232000),((12,20),2712056321670119424),((12,21),511027509664415744),((12,22),44437174753427456),((13,0),497420),
    ((13,1),56208460),((13,2),2966612880),((13,3),97090414960),((13,4),2206108436840),((13,5),36925618542120),((13,6),471436945961520),
    ((13,7),4690951990494000),((13,8),36861441075971820),((13,9),230470369219347180),((13,10),1150353321552795360),((13,11),4584276799502400000),((13,12),14551149505175162880),
    ((13,13),36628623529391308800),((13,14),72684104735460556800),((13,15),112824502170345799680),((13,16),135602728457616752640),((13,17),124381619961955614720),((13,18),85203675971521085440),
    ((13,19),42120246098615336960),((13,20),14177167868449259520),((13,21),2905507580031795200),((13,22),273459536944168960),((14,0),319770),((14,1),38372400),
    ((14,2),2157807960),((14,3),75514325040),((14,4),1842020375580),((14,5),33241577790960),((14,6),459728211400920),((14,7),4980416647433040),
    ((14,8),42841119995375130),((14,9),294891528607774560),((14,10),1629897505518522240),((14,11),7233240376433111040),((14,12),25697350702906122240),((14,13),72684104735460556800),
    ((14,14),162417169317062246400),((14,15),283916835003385774080),((14,16),383496644452574822400),((14,17),393848429019282800640),((14,18),300602265338181058560),((14,19),164665369293037240320),
    ((14,20),61066932843844730880),((14,21),13712042495343329280),((14,22),1406363332855726080),((15,0),170544),((15,1),21659088),((15,2),1292894064),
    ((15,3),48188059920),((15,4),1256417260560),((15,5),24331711163760),((15,6),362687400158160),((15,7),4255041847116720),((15,8),39843333179464320),
    ((15,9),300220927391616000),((15,10),1827261597611433984),((15,11),8984695960031920128),((15,12),35582383354299285504),((15,13),112824502170345799680),((15,14),283916835003385774080),
    ((15,15),560485399417885556736),((15,16),855424640304600317952),((15,17),990880204836669751296),((15,18),849860967159300096000),((15,19),520530228573225615360),((15,20),214611044593783799808),
    ((15,21),53254291537470160896),((15,22),6000483553517764608),((16,0),74613),((16,1),9998142),((16,2),631449819),((16,3),24975955620),
    ((16,4),693364805595),((16,5),14349219240510),((16,6),229487507401845),((16,7),2901499201265280),((16,8),29422605529658880),((16,9),241375716332298240),
    ((16,10),1608824478493360128),((16,11),8717395595660623872),((16,12),38296332981957033984),((16,13),135602728457616752640),((16,14),383496644452574822400),((16,15),855424640304600317952),
    ((16,16),1480522537791261769728),((16,17),1946973792890882359296),((16,18),1892921097169655562240),((16,19),1309324262888680980480),((16,20),606423869127389085696),((16,21),168013539498497409024),
    ((16,22),21001692437312176128),((17,0),26334),((17,1),3713094),((17,2),247381596),((17,3),10350578700),((17,4),304886756790),
    ((17,5),6717279485070),((17,6),114793753924080),((17,7),1557229514480640),((17,8),17019687828971520),((17,9),151247333548523520),((17,10),1098104504975622144),
    ((17,11),6521186585709379584),((17,12),31608989089787805696),((17,13),124381619961955614720),((17,14),393848429019282800640),((17,15),990880204836669751296),((17,16),1946973792890882359296),
    ((17,17),2920492358363579940864),((17,18),3244935208799966330880),((17,19),2561897628933889720320),((17,20),1349049890679111548928),((17,21),422504636091809660928),((17,22),59298896293587320832),
    ((18,0),7315),((18,1),1082620),((18,2),75885810),((18,3),3349011820),((18,4),104343039955),((18,5),2439094054320),
    ((18,6),44375347558080),((18,7),643285637406720),((18,8),7544915458375680),((18,9),72289761258373120),((18,10),568844453564907520),((18,11),3682828497966858240),
    ((18,12),19588971995217264640),((18,13),85203675971521085440),((18,14),300602265338181058560),((18,15),849860967159300096000),((18,16),1892921097169655562240),((18,17),3244935208799966330880),
    ((18,18),4146418701119090851840),((18,19),3776186659806914805760),((18,20),2291655263012593336320),((18,21),823595781855379456000),((18,22),131775325096860712960),((19,0),1540),
    ((19,1),238700),((19,2),17560620),((19,3),815302180),((19,4),26792094560),((19,5),662437036800),((19,6),12787689277440),
    ((19,7),197378293432320),((19,8),2474453402910720),((19,9),25451669739274240),((19,10),216056234183229440),((19,11),1517329897708584960),((19,12),8809322729439232000),
    ((19,13),42120246098615336960),((19,14),164665369293037240320),((19,15),520530228573225615360),((19,16),1309324262888680980480),((19,17),2561897628933889720320),((19,18),3776186659806914805760),
    ((19,19),4002242028353009745920),((19,20),2840105033008655892480),((19,21),1192913469297896980480),((19,22),221937389636818042880),((20,0),231),((20,1),37422),
    ((20,2),2883111),((20,3),140484960),((20,4),4856691840),((20,5),126659377152),((20,6),2586418458624),((20,7),42365552689152),
    ((20,8),565656409866240),((20,9),6221438134517760),((20,10),56729000680095744),((20,11),430137964996067328),((20,12),2712056321670119424),((20,13),14177167868449259520),
    ((20,14),61066932843844730880),((20,15),214611044593783799808),((20,16),606423869127389085696),((20,17),1349049890679111548928),((20,18),2291655263012593336320),((20,19),2840105033008655892480),
    ((20,20),2388601155966254186496),((20,21),1198461904038817431552),((20,22),266324867564181651456),((21,0),22),((21,1),3718),((21,2),299376),
    ((21,3),15276800),((21,4),554301440),((21,5),15208833024),((21,6),327619117056),((21,7),5677799964672),((21,8),80472755404800),
    ((21,9),943021474447360),((21,10),9199883835670528),((21,11),74987732396408832),((21,12),511027509664415744),((21,13),2905507580031795200),((21,14),13712042495343329280),
    ((21,15),53254291537470160896),((21,16),168013539498497409024),((21,17),422504636091809660928),((21,18),823595781855379456000),((21,19),1192913469297896980480),((21,20),1198461904038817431552),
    ((21,21),735563919939168370688),((21,22),202914184810805067776),((22,0),1),((22,1),176),((22,2),14784),((22,3),788480),
    ((22,4),29962240),((22,5),862912512),((22,6),19559350272),((22,7),357656690688),((22,8),5364850360320),((22,9),66762582261760),
    ((22,10),694330855522304),((22,11),6059614739103744),((22,12),44437174753427456),((22,13),273459536944168960),((22,14),1406363332855726080),((22,15),6000483553517764608),
    ((22,16),21001692437312176128),((22,17),59298896293587320832),((22,18),131775325096860712960),((22,19),221937389636818042880),((22,20),266324867564181651456),((22,21),202914184810805067776),
    ((22,22),73786976294838206464)]
  apply accept_square (width:=98) (limit:=22) (by decide) lo
    (fun X Y => (X^0*Y^0*2^0)*(1+X+Y)+X^1*Y^1*2^3) L
    (scaled_linear link)
  · intro X Y
    simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  · decide
  · decide
  · decide


/-- Outside finitely many additional affine lines, exponent 22 works on both remaining central planes. -/
theorem three_outside_lines {a b c : ℕ}
    (lo : ∀ i j u v : ℕ, i+j≤24 → u+v≤24 → (i≠u ∨ j≠v) →
        j*b+i*a+42≤v*b+u*a ∨ v*b+u*a+42≤j*b+i*a)
    (three : c+3=a+b ∨ a+b+3=c)
    (regular : ¬(∃ i j : ℕ, i≤22 ∧ j≤22 ∧ (i≠0 ∨ j≠0) ∧
      42≤Nat.dist (i*a) (j*b) ∧ Nat.dist (i*a) (j*b)<98)) :
    Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^22)).sum := by
  have line (i j : ℕ) (iu : i≤22) (ju : j≤22) (ne : i≠0 ∨ j≠0) :
      98≤Nat.dist (i*a) (j*b) := by
    have low := lo i 0 0 j (by omega) (by omega) (by omega)
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add] at low
    have lb : 42≤Nat.dist (i*a) (j*b) := by unfold Nat.dist;omega
    by_contra! bad
    exact regular ⟨i,j,iu,ju,ne,lb,bad⟩
  have grid := axial_to_square line
  rcases three with h|h
  · exact wide_neg3 grid (by omega)
  · exact wide_pos3 grid (by omega)

open Polynomial

private theorem pack_weight (n : ℕ) (cs : List ℕ) (h : ∀ c ∈ cs, c < 2^n) :
    (Nat.digits 2 (Nat.ofDigits (2^n) cs)).sum =
      (cs.map fun c => (Nat.digits 2 c).sum).sum := by
  induction cs with
  | nil => simp [Nat.ofDigits]
  | cons c cs ih =>
    rw [Nat.ofDigits_cons, wt_pack_pair _ _ _ (h c (by simp)), ih (fun v hv => h v (by simp [hv]))]
    rfl

private theorem pack_range (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    Nat.ofDigits q ((List.range k).map f) = ∑ i ∈ Finset.range k, f i * q^i := by
  induction k generalizing f with
  | zero => simp [Nat.ofDigits]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.ofDigits_cons, ih,
      Finset.sum_range_succ', Finset.mul_sum]
    simp only [Function.comp_apply, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Above the total coefficient mass, changing binary block spacing preserves weight. -/
theorem polynomial_stability (P : Polynomial ℕ) (n t : ℕ)
    (hn : P.eval 1 < 2^n) (ht : P.eval 1 < 2^t) :
    (Nat.digits 2 (P.eval (2^n))).sum = (Nat.digits 2 (P.eval (2^t))).sum := by
  let k := P.natDegree+1
  let cs := (List.range k).map P.coeff
  have he (q : ℕ) : Nat.ofDigits q cs = P.eval q := by
    rw [Polynomial.eval_eq_sum_range, pack_range]
  have bound (c : ℕ) (hc : c ∈ cs) : c ≤ P.eval 1 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum_of_canonicallyOrdered (f:=P.coeff)
      (Finset.mem_range.mpr <| List.mem_range.mp hi)
  rw [← he, ← he, pack_weight _ _ (fun c hc => lt_of_le_of_lt (bound c hc) hn),
    pack_weight _ _ (fun c hc => lt_of_le_of_lt (bound c hc) ht)]

theorem eval_sheet (a b c i j n : ℕ) :
    ((1 + Polynomial.C (2^a)*X^j + Polynomial.C (2^b)*X^i + Polynomial.C (2^c)*X^(i+j) : Polynomial ℕ)).eval (2^n) =
      1+2^(a+j*n)+2^(b+i*n)+2^(c+(i+j)*n) := by
  simp only [ eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_mul']

theorem stable_powers (a b c i j n t L m : ℕ)
    (hs : ((1 + Polynomial.C (2^a)*X^j + Polynomial.C (2^b)*X^i + Polynomial.C (2^c)*X^(i+j) : Polynomial ℕ)).eval 1 < 2^L) (hm : 0<m)
    (hn : m*L ≤ n) (ht : m*L ≤ t) :
    (Nat.digits 2 ((1+2^(a+j*n)+2^(b+i*n)+2^(c+(i+j)*n))^m)).sum =
    (Nat.digits 2 ((1+2^(a+j*t)+2^(b+i*t)+2^(c+(i+j)*t))^m)).sum := by
  let P := (1 + Polynomial.C (2^a)*X^j + Polynomial.C (2^b)*X^i + Polynomial.C (2^c)*X^(i+j) : Polynomial ℕ)
  have hlt : (P^m).eval 1 < 2^(m*L) := by
    rw [eval_pow,Nat.mul_comm m L,pow_mul]
    exact Nat.pow_lt_pow_left hs (by omega)
  have h := polynomial_stability (P^m) n t
    (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hn))
    (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) ht))
  simpa only [P,eval_pow,eval_sheet] using h



theorem ray_origin (a b i j : ℕ) (ha : 4≤a) (hb : 4≤b)
    (hi : 0<i) (hi' : i≤22) (hj : j≤22)
    (hab : i*a≤j*b+97) (hba : j*b≤i*a+97) :
    ∃ A B n : ℕ, 4≤A ∧ A≤700 ∧ 4≤B ∧ B≤700 ∧ a=A+j*n ∧ b=B+i*n := by
  by_cases cut : j+4≤a ∧ i+4≤b
  · have ea : a=a-j+j := by omega
    have eb : b=b-i+i := by omega
    have h₁ : i*(a-j)+i*j=i*a := by rw [←Nat.mul_add,←ea]
    have h₂ : j*(b-i)+i*j=j*b := by rw [Nat.mul_comm i j,←Nat.mul_add,←eb]
    obtain ⟨A,B,n,hA,uA,hB,uB,wa,wb⟩ := ray_origin (a-j) (b-i) i j
      (by omega) (by omega) hi hi' hj (by omega) (by omega)
    refine ⟨A,B,n+1,hA,uA,hB,uB,?_,?_⟩ <;> simp only [Nat.mul_succ] <;> omega
  · refine ⟨a,b,0,ha,?_,hb,?_,by simp,by simp⟩
    · by_cases h : a<j+4
      · omega
      · have h' : b≤25 := by omega
        have m := Nat.mul_le_mul hj h'
        have u := Nat.le_mul_of_pos_left a hi
        omega
    · by_cases h : b<i+4
      · omega
      · have h' : a≤25 := by omega
        have m := Nat.mul_le_mul hi' h'
        have u := Nat.le_mul_of_pos_left b (show 0<j by omega)
        omega
termination_by a+b
decreasing_by omega

def H1 : Prop :=
  ∀ a b c : ℕ, 0<a → a<b → b<c → b≤2200700 → (c+3=a+b ∨ a+b+3=c) →
    ∃ m : ℕ, 0<m ∧ m≤64 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem compress_near (small : H1) (a b c i j : ℕ)
    (ha : 4≤a) (hab : a<b) (hbc : b<c) (off : c+3=a+b ∨ a+b+3=c)
    (hi : i≤22) (hj : j≤22) (nz : i≠0 ∨ j≠0)
    (near₁ : i*a≤j*b+97) (near₂ : j*b≤i*a+97) :
    ∃ m : ℕ, 0<m ∧ m≤64 ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum := by
  by_cases hsmall : b≤2200700
  · exact small a b c (by omega) hab hbc hsmall off
  have ipos : 0<i := by
    by_contra! q
    have e : i=0 := by omega
    have jpos : 0<j := by omega
    have u := Nat.le_mul_of_pos_left b jpos
    simp only [e,Nat.zero_mul,Nat.zero_add] at near₂
    omega
  obtain ⟨A,B,n,hA,uA,hB,uB,wa,wb⟩ := ray_origin a b i j ha (by omega) ipos hi hj near₁ near₂
  have hn : 100000<n := by
    by_contra! hn
    have h := Nat.mul_le_mul hi hn
    omega
  let a' := A+j*100000
  let b' := B+i*100000
  have order : j≤i := by
    by_contra! h
    have h' := Nat.mul_le_mul_right n (show i+1≤j by omega)
    rw [Nat.add_mul, Nat.one_mul] at h'
    omega
  have hab' : a'<b' := by
    dsimp [a',b']
    rcases eq_or_lt_of_le order with h|h
    · subst j; omega
    · omega
  let C := if c+3=a+b then A+B-3 else A+B+3
  have hc₀ : C+3=A+B ∨ A+B+3=C := by unfold C; split <;> omega
  have wC : c=C+(i+j)*n := by
    dsimp [C]; rw [Nat.add_mul]; split <;> omega
  let c' := C+(i+j)*100000
  have off' : c'+3=a'+b' ∨ a'+b'+3=c' := by
    simp only [a',b',c',Nat.add_mul]; omega
  obtain ⟨m,hm,um,hwt⟩ := small a' b' c' (by dsimp [a'];omega) hab'
    (by dsimp [a',b',c'] at *;omega) (by dsimp [b'];omega) off'
  refine ⟨m,hm,um,?_⟩
  have hC : C≤1403 := by omega
  have bound : ((1 + Polynomial.C (2^A)*X^j + Polynomial.C (2^B)*X^i + Polynomial.C (2^C)*X^(i+j) : Polynomial ℕ)).eval 1 < 2^1500 := by
    simp only [eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    have e₁ := Nat.pow_le_pow_right (n:=2) (by decide) uA
    have e₂ := Nat.pow_le_pow_right (n:=2) (by decide) uB
    have e₃ := Nat.pow_le_pow_right (n:=2) (by decide) hC
    omega
  rw [wa,wb,wC,stable_powers A B C i j n 100000 1500 m bound hm (by omega) (by omega)]
  exact hwt


/-- The fourth position is at least five from the sum of the lower two. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a) →
    (∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)) →
    (c+5≤a+b ∨ a+b+5≤c) →
    (c+5<2*a ∨ 2*a+6<c) → (c+5<2*b ∨ 2*b+6<c) →
    (a+c+5<2*b ∨ 2*b+6<a+c) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H1_R2.H2 := by
  intro near far a b c ha hb hc ne lo collision
  by_cases hit : (c+4=a+b ∨ c+2=a+b ∨ c+1=a+b ∨ c=a+b ∨ c=a+b+1 ∨ c=a+b+2 ∨ c=a+b+4) ∨ (2*b≤c+5 ∧ c≤2*b+6) ∨ (2*a≤c+5 ∧ c≤2*a+6) ∨ (2*b≤a+c+5 ∧ a+c≤2*b+6)
  · obtain ⟨m,hm,_,h⟩ := on_any_plane lo hit
    exact ⟨m,hm,h⟩
  have da : c+5<2*a ∨ 2*a+6<c := by omega
  have db : c+5<2*b ∨ 2*b+6<c := by omega
  have dc : a+c+5<2*b ∨ 2*b+6<a+c := by omega
  by_cases three : c+3=a+b ∨ a+b+3=c
  · by_cases bad : ∃ i j : ℕ, i≤22 ∧ j≤22 ∧ (i≠0 ∨ j≠0) ∧
      42≤Nat.dist (i*a) (j*b) ∧ Nat.dist (i*a) (j*b)<98
    · obtain ⟨i,j,hi,hj,nz,_,hd⟩ := bad
      have hA := lo 1 0 0 0 (by decide) (by decide) (by decide)
      simp at hA
      obtain ⟨m,hm,_,hw⟩ := compress_near near a b c i j (by omega) hb hc three hi hj nz
        (by unfold Nat.dist at hd; omega) (by unfold Nat.dist at hd; omega)
      exact ⟨m,hm,hw⟩
    · exact ⟨22,by decide,three_outside_lines lo three bad⟩
  · exact far a b c ha hb hc ne lo collision (by omega) da db dc

end OMA.R_oeis_a178253_R1_H1_R2_H2_R1
