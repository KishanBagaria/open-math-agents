import OMAReductions.R_oeis_a178253_R1_H1_R2
import Mathlib.Tactic.Ring
/-!
# Four-bit odious powers in separated binary coordinates

The parent by @mythintios supplies the 42-bit separation for the lower
exponents. We prove 43 affine planes for the remaining fourth exponent.
Seven have c=a+b+s with s in {-4,-2,-1,0,1,2,4}. Another 36 have one
of c-2a, c-2b and a+c-2b between -5 and 6. In each case an exponent
between two and eight suffices. The expansion in two indeterminates
has coefficients below 2^42 and odd total binary weight.

The two remaining hypotheses separate the distance-three planes from the
outer range of distance at least five. Both exclude the three solved
bands of almost equally spaced binary positions. The disjoint-block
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

/-- The only unresolved central offset has magnitude three. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) →
    (∀ i j i' j' : ℕ, i+j ≤ 24 → i'+j' ≤ 24 →
      (i ≠ i' ∨ j ≠ j') → j*b+i*a+42 ≤ j'*b+i'*a ∨ j'*b+i'*a+42 ≤ j*b+i*a) →
    (∃ i j k i' j' k' : ℕ, i+j+k ≤ 24 ∧ i'+j'+k' ≤ 24 ∧ k ≠ k' ∧
      ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((k*c+j*b+i*a : ℕ) : ℤ) - ((k'*c+j'*b+i'*a : ℕ) : ℤ)) →
    (c+3=a+b ∨ a+b+3=c) →
    (c+5<2*a ∨ 2*a+6<c) → (c+5<2*b ∨ 2*b+6<c) →
    (a+c+5<2*b ∨ 2*b+6<a+c) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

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
  · exact near a b c ha hb hc ne lo collision three da db dc
  · exact far a b c ha hb hc ne lo collision (by omega) da db dc

end OMA.R_oeis_a178253_R1_H1_R2_H2_R1
