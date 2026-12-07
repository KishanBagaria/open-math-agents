import OMAReductions.R_oeis_a232210_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
/-!
# Finite proper-factor coverings for append-three extensions

Crittenden–Vanden Eynden's covering bound and the sharper Mycielski cost
bound of Lettl and Sun, Acta Arith. 131 (2008), 341–350, Theorem 2.1
(doi:10.4064/aa131-4-3), imply a finite sieve for each possible covering size.
The proof below establishes the cost inequality by restriction to successive
prime multiples and applies it to the actual decimal sequence.

A prime prefix other than three has no eventual factor covering by six or
fewer primes. The two proposed exceptional prefixes 26293 and 86287 require
at least 319 and 270 primes, respectively. For the tested prefix 322403 the
minimum is at least 161201. Earlier work on this problem including the need
to cover exponent zero and the 3358-prime finite table is in the parent
reduction by @retiredrats. These bounds concern finite covering systems.
They leave the existence of a positive prime extension open.

For each K the two remaining tests involve only bounded prefixes, sets,
periods and extension lengths. One covers exact partitions of the periodic
exponents, the other covers overlapping irredundant systems. The final
equivalence proves that these tests together are necessary and sufficient.
-/

namespace OMA.R_oeis_a232210_R2_H1_R1

open Finset OMA.S_oeis_a232210

theorem cancel_prime {l d x y : ℕ} (hl : l.Prime) :
    (l*x ≡ l*y [MOD d]) ↔ x ≡ y [MOD if l∣d then d/l else d] := by
  split_ifs with hd
  · obtain ⟨v,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hl.pos]
    exact Nat.ModEq.mul_left_cancel_iff' hl.ne_zero
  · constructor
    · exact Nat.ModEq.cancel_left_of_coprime ((hl.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one)
    · exact Nat.ModEq.mul_left _

/-- A residue class which is the only class containing zero forces the
Mycielski lower bound. This proof successively restricts to prime multiples. -/
theorem essential_bound {ι : Type*} [DecidableEq ι] (a : ι) (factors : List ℕ)
    (F : Finset ι) (d : ι → ℕ) (hit : ι → ℕ → Prop) (ha : a∈F)
    (classes : ∀ i∈F, ∀ x y, hit i x → (hit i y ↔ x ≡ y [MOD d i]))
    (covered : ∀ x, ∃ i∈F, hit i x) (origin : ∀ i∈F, hit i 0 ↔ i=a)
    (prime : ∀ l∈factors, Nat.Prime l) (fac : factors.prod ∣ d a) :
    1 + (factors.map (fun l => l-1)).sum ≤ F.card := by
  classical
  induction factors generalizing F d hit with
  | nil => simpa using (card_pos.mpr ⟨a,ha⟩)
  | cons l ls ih =>
    have hl := prime l (List.mem_cons_self ..)
    have ldiv : l ∣ d a := dvd_trans (Dvd.intro ls.prod rfl) fac
    let G := F.filter (fun i => ∃ k, hit i (l*k))
    have sub : G ⊆ F := filter_subset _ _
    have haG : a∈G := mem_filter.mpr ⟨ha,0,by simpa using (origin a ha).2 rfl⟩
    let e (i : ι) := if l∣d i then d i/l else d i
    have ef : ls.prod ∣ e a := by
      obtain ⟨b,hb⟩ := fac
      simp only [List.prod_cons] at hb
      simp only [e,if_pos ldiv,hb,mul_assoc,Nat.mul_div_cancel_left _ hl.pos]
      exact dvd_mul_right _ _
    have next := ih G e (fun i x => hit i (l*x)) haG
      (fun i hi x y h => (classes i (sub hi) _ _ h).trans (cancel_prime hl))
      (fun x => by obtain ⟨i,hi,h⟩ := covered (l*x); exact ⟨i,mem_filter.mpr ⟨hi,x,h⟩,h⟩)
      (fun i hi => by simpa using origin i (sub hi)) (fun t ht => prime t (List.mem_cons_of_mem _ ht)) ef
    let U := F.filter (fun i => ¬l ∣ d i)
    let T := ∏ i ∈ U, d i
    have cop : l.Coprime T := Nat.Coprime.prod_right fun i hi =>
      hl.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
    choose pick member hits using fun j => covered (T*j)
    have heavy (j : ℕ) : l∣d (pick j) := by
      by_contra h
      have ht : d (pick j) ∣ T := dvd_prod_of_mem _ (mem_filter.mpr ⟨member j,h⟩ : pick j∈U)
      have hz := (classes _ (member j) _ 0 (hits j)).2 (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht j))
      exact h ((origin _ (member j)).1 hz ▸ ldiv)
    have lost : (Ico 1 l).card ≤ (F\G).card := by
      apply card_le_card_of_injOn pick
      · intro j hj
        obtain ⟨lo,up⟩ := mem_Ico.mp hj
        apply mem_sdiff.mpr
        refine ⟨member j,fun hg => ?_⟩
        obtain ⟨k,hk⟩ := (mem_filter.mp hg).2
        have h := ((classes _ (member j) _ _ (hits j)).1 hk).of_dvd (heavy j)
        have hz : T*j ≡ 0 [MOD l] := h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
        have dj := cop.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp hz)
        exact (Nat.not_dvd_of_pos_of_lt lo up) dj
      · intro i hi j hj eq
        have h := ((classes _ (member i) _ _ (hits i)).1 (eq ▸ hits j)).of_dvd (heavy i)
        exact (Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one h).eq_of_lt_of_lt
          (mem_Ico.mp hi).2 (mem_Ico.mp hj).2
    rw [Nat.card_Ico,card_sdiff_of_subset sub] at lost
    have le := card_le_card sub
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cleared (p k : ℕ) : 3 * append3 p k + 1 = (3*p+1)*10^k := by
  have hm : 10^k ≡ 1 [MOD 3] := by simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  have hp : 0<(10:ℕ)^k := by positivity
  unfold append3 threes
  have h : 3*((10^k-1)/3)+1=10^k := by change 10^k%3=1 at hm; omega
  nlinarith

theorem hit_iff (p k q : ℕ) : q ∣ append3 p k ↔
    (3*(p : ZMod (3*q))+1)*10^k=1 := by
  have h : q ∣ append3 p k ↔ (3*p+1)*10^k ≡ 1 [MOD 3*q] := by
    rw [← cleared]
    constructor
    · intro h
      simpa using ((Nat.modEq_zero_iff_dvd.mpr h).mul_left' 3).add_right 1
    · intro h
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.mul_left_cancel' (c:=3) (by decide)
      exact Nat.ModEq.add_right_cancel' 1 (by simpa using h)
  rw [h,← ZMod.natCast_eq_natCast_iff]
  simp

theorem orbit_finite {q : ℕ} (pos : 0<q) (cop : Nat.Coprime 10 q) :
    IsOfFinOrder (10 : ZMod (3*q)) := by
  have : NeZero (3*q) := ⟨Nat.ne_of_gt (by omega)⟩
  let cg := ZMod.unitOfCoprime 10 (Nat.coprime_mul_iff_right.mpr ⟨(by decide : Nat.Coprime 10 3),cop⟩)
  exact (show IsUnit (10 : ZMod (3*q)) from ⟨cg,by simp [cg]⟩).isOfFinOrder

theorem hit_class {p q x : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q)
    (hit : q ∣ append3 p x) (y : ℕ) :
    q ∣ append3 p y ↔ x ≡ y [MOD orderOf (10:ZMod (3*q))] := by
  rw [hit_iff] at hit ⊢
  rw [← (orbit_finite hq cop).pow_eq_pow_iff_modEq]
  constructor
  · intro hy
    calc
      _ = (10 : ZMod (3*q))^x * ((3*p+1)*10^y) := by rw [hy,mul_one]
      _ = (10 : ZMod (3*q))^y * ((3*p+1)*10^x) := by ring
      _ = _ := by rw [hit,mul_one]
  · intro e
    rwa [← e]

/-- Eventual factor covering can be pulled back to every exponent by a
common multiple of the periods. -/
theorem total_cover {p cutoff : ℕ} {D : Finset ℕ}
    (valid : ∀ q∈D, 0<q ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 p k) :
    ∀ k, ∃ q∈D, q∣append3 p k := by
  let L := ∏ q ∈ D, orderOf (10:ZMod (3*q))
  have pos : 0<L := prod_pos fun q h => (orbit_finite (valid q h).1 (valid q h).2).orderOf_pos
  intro k
  obtain ⟨q,hq,h⟩ := cover (k+L*(cutoff+1)) (by nlinarith)
  refine ⟨q,hq,(hit_class (valid q hq).1 (valid q hq).2 h k).2 ?_⟩
  have dvd : orderOf (10:ZMod (3*q)) ∣ L := dvd_prod_of_mem _ hq
  simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd (cutoff+1))).add_left k

/-- The prime factors of the order give independent costs for any finite covering
of the tail of the decimal extensions, including overlapping coverings. -/
theorem append_cover_bound {p cutoff : ℕ} (hp : p.Prime) (D : Finset ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 p k)
    (ls : List ℕ) (pr : ∀ l∈ls, l.Prime)
    (fac : ls.prod ∣ orderOf (10:ZMod (3*p))) :
    1 + (ls.map (fun l => l-1)).sum ≤ D.card := by
  have all := total_cover (fun q h => ⟨(valid q h).1.pos,(valid q h).2⟩) cover
  have zero (q) (hq : q∈D) : q∣append3 p 0 ↔ q=p := by
    simpa [append3,threes] using Nat.prime_dvd_prime_iff_eq (valid q hq).1 hp
  obtain ⟨q,hq,h⟩ := all 0
  exact essential_bound p ls D (fun q => orderOf (10:ZMod (3*q))) (fun q k => q∣append3 p k)
    ((zero q hq).1 h ▸ hq) (fun q hq _ y h => hit_class (valid q hq).1.pos (valid q hq).2 h y)
    all zero pr fac

theorem prod_cost (l : List ℕ) : l.prod ≤ 2 ^ (l.map (fun q => q-1)).sum := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.prod_cons,List.map_cons,List.sum_cons,pow_add]
    apply Nat.mul_le_mul _ ih
    have h := (q-1).lt_two_pow_self
    omega

theorem bounded_subcover (p : ℕ) (D : Finset ℕ)
    (cov : ∀ k, ∃ q∈D, q∣append3 p k) :
    ∃ F ⊆ D, (∀ k, ∃ q∈F, q∣append3 p k) ∧
      ∀ q∈F, ∃ x, ∀ r∈F, r∣append3 p x ↔ r=q := by
  classical
  let S := D.powerset.filter (fun G => ∀ k, ∃ q∈G, q∣append3 p k)
  have DD : D∈S := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),cov⟩
  obtain ⟨F,hF,minimal⟩ := exists_min_image S card ⟨D,DD⟩
  have sub := mem_powerset.mp (mem_filter.mp hF).1
  have all := (mem_filter.mp hF).2
  refine ⟨F,sub,all,?_⟩
  intro q hq
  have bad : ¬(∀ k, ∃ r∈F.erase q, r∣append3 p k) := by
    intro smaller
    have lower := minimal (F.erase q) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset q F).trans sub),smaller⟩)
    have st := card_erase_lt_of_mem hq
    omega
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  obtain ⟨v,hv,hvx⟩ := all x
  have eq {r : ℕ} (hr : r∈F) (hit : r∣append3 p x) : r=q := by
    by_contra ne; exact hx r (mem_erase.mpr ⟨ne,hr⟩) hit
  exact ⟨x,fun r hr => ⟨eq hr,fun h => by rw [h,← eq hv hvx];exact hvx⟩⟩

theorem order_private {p q : ℕ} (F : Finset ℕ)
    (valid : ∀ r∈F, r.Prime ∧ Nat.Coprime 10 r)
    (cov : ∀ k, ∃ r∈F, r∣append3 p k) (hq : q∈F) (x : ℕ)
    (solo : ∀ r∈F, r∣append3 p x ↔ r=q) :
    let m := orderOf (10:ZMod (3*q))
    1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ F.card ∧ m ≤ 2^(F.card-1) := by
  let m := orderOf (10:ZMod (3*q))
  have mf : m.primeFactorsList.prod=m := Nat.prod_primeFactorsList
    (orbit_finite (valid q hq).1.pos (valid q hq).2).orderOf_pos.ne'
  have bound := essential_bound q m.primeFactorsList F (fun r => orderOf (10:ZMod (3*r)))
    (fun r k => r∣append3 p (x+k)) hq
    (fun r hr i j hi => (hit_class (valid r hr).1.pos (valid r hr).2 hi (x+j)).trans
      ⟨Nat.ModEq.add_left_cancel' x,Nat.ModEq.add_left x⟩)
    (fun k => cov (x+k)) (fun r hr => by simpa using solo r hr)
    (fun l hl => Nat.prime_of_mem_primeFactorsList hl) (by rw [mf])
  refine ⟨bound,?_⟩
  calc
    m = m.primeFactorsList.prod := mf.symm
    _ ≤ _ := prod_cost _
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega)

theorem candidate_size {q : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q) :
    q < 10 ^ orderOf (10:ZMod (3*q)) := by
  let m := orderOf (10:ZMod (3*q))
  have P : 0<m := (orbit_finite hq cop).orderOf_pos
  have v : (10:ℕ)^m ≡ 1 [MOD 3*q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp; push_cast
    exact pow_orderOf_eq_one _
  have l : 10 ≤ (10:ℕ)^m := by simpa using Nat.pow_le_pow_right (by decide : 0<10) P
  have dv := (Nat.modEq_iff_dvd' (by omega : 1≤(10:ℕ)^m)).mp (v.symm.of_dvd (dvd_mul_left q 3))
  have le := Nat.le_of_dvd (by omega : 0 < (10:ℕ)^m-1) dv
  change q < 10^m; omega

theorem small_modulus {q : ℕ} (hq : 0<q) (cop : Nat.Coprime 10 q)
    (small : orderOf (10:ZMod (3*q)) ≤ 32)
    (cost : ((orderOf (10:ZMod (3*q))).primeFactorsList.map (fun l => l-1)).sum ≤ 5) :
    q∣101010203020304040304040302030199999997969796959596959596979697989899 := by
  let m := orderOf (10:ZMod (3*q))
  have e : (10:ℕ)^m ≡ 1 [MOD 3*q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp; push_cast;exact pow_orderOf_eq_one _
  have le : 1≤(10:ℕ)^m := Nat.succ_le_of_lt (by positivity)
  have h := (Nat.modEq_iff_dvd' le).mp (e.symm.of_dvd (dvd_mul_left q 3))
  have table : ∀ i : Fin 33, (0 < (i : ℕ)) →
      (i.val.primeFactorsList.map (fun l => l-1)).sum ≤ 5 → ((10 : ℕ)^(i:ℕ)-1) ∣ 101010203020304040304040302030199999997969796959596959596979697989899 := by decide +kernel
  exact h.trans (table ⟨m,by omega⟩ (orbit_finite hq cop).orderOf_pos cost)

theorem six_impossible {p : ℕ} (hp : p.Prime) (h3 : p≠3)
    (D : Finset ℕ) (size : D.card ≤ 6)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cov : ∀ k, ∃ q∈D, q∣append3 p k) : False := by
  classical
  obtain ⟨F,sub,total,solo⟩ := bounded_subcover p D cov
  have fs := (card_le_card sub).trans size
  have divides (q) (hq:q∈F) : q∣101010203020304040304040302030199999997969796959596959596979697989899 := by
    obtain ⟨x,hx⟩ := solo q hq
    obtain ⟨cost,bd⟩ := order_private F (fun q h => valid q (sub h)) total hq x hx
    apply small_modulus (valid q (sub hq)).1.pos (valid q (sub hq)).2
    · exact bd.trans (Nat.pow_le_pow_right (by decide : 0<2) (j:=5) (by omega))
    · omega
  obtain ⟨r,hr,hit⟩ := total 0
  have rd : r∣p := by simpa [append3,threes] using hit
  have eq := (Nat.prime_dvd_prime_iff_eq (valid r (sub hr)).1 hp).mp rd
  have dp := divides p (eq ▸ hr)
  let factors : List ℕ := [3, 3, 3, 3, 7, 11, 13, 17, 19, 37, 41, 73, 101, 137, 271, 353, 449, 641, 1409, 9091, 9901, 52579, 69857, 333667, 5882353, 99990001]
  have prodval : factors.prod=101010203020304040304040302030199999997969796959596959596979697989899 := by decide +kernel
  rw [← prodval] at dp
  have primes : ∀ v∈factors, Nat.Prime v := by
    simp only [factors,List.mem_cons,List.not_mem_nil,or_false]
    intro v h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
  have idx (l : List ℕ) (h : p ∣ l.prod) : ∃ g∈l, p∣g := by
    induction l with
    | nil => simp at h; exact (hp.ne_one h).elim
    | cons a l ih =>
      rcases hp.dvd_mul.mp h with ha|ht
      · exact ⟨a,List.mem_cons_self ..,ha⟩
      · obtain ⟨g,hg,dg⟩ := ih ht;exact ⟨g,List.mem_cons_of_mem _ hg,dg⟩
  have member : p∈factors := by
    obtain ⟨g,hg,dg⟩ := idx factors dp
    exact ((Nat.prime_dvd_prime_iff_eq hp (primes g hg)).mp dg).symm ▸ hg
  have tab : ∀ v∈factors, v≠3 → ∃ k : Fin 4, (append3 v k).Coprime 101010203020304040304040302030199999997969796959596959596979697989899 := by decide +kernel
  obtain ⟨k,ck⟩ := tab p member h3
  obtain ⟨q,hq,hx⟩ := total k
  have u := Nat.dvd_gcd hx (divides q hq)
  rw [ck.gcd_eq_one] at u
  exact (valid q (sub hq)).1.ne_one (Nat.dvd_one.mp u)

private theorem residue {m e r : ℕ} (ev : (10:ℕ)^e % m = r % m) :
    (10:ZMod m)^e = (r:ℕ) := by
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ev
theorem order_26293 : orderOf (10:ZMod (3*26293))=2191 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*26293) (e:=2191) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ (7*313) := hd
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 7)).mp h
    subst r; change (10:ZMod (3*26293))^313≠1; rw [(residue (m:=3*26293) (e:=313) (r:=32281) (by decide +kernel))]; decide +kernel
  have eq : r=313 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 313)).mp h
  subst r; change (10:ZMod (3*26293))^7≠1; rw [(residue (m:=3*26293) (e:=7) (r:=61246) (by decide +kernel))]; decide +kernel
theorem cover_26293 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 26293 k) :
    319 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 26293) D valid cover [7, 313] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl|rfl <;> norm_num1) (by rw [order_26293]; decide)
theorem order_86287 : orderOf (10:ZMod (3*86287))=28762 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*86287) (e:=28762) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ (2*(73*197)) := hd
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 2)).mp h
    subst r; change (10:ZMod (3*86287))^14381≠1; rw [(residue (m:=3*86287) (e:=14381) (r:=172573) (by decide +kernel))]; decide +kernel
  rcases hr.dvd_mul.mp h with h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 73)).mp h
    subst r; change (10:ZMod (3*86287))^394≠1; rw [(residue (m:=3*86287) (e:=394) (r:=8593) (by decide +kernel))]; decide +kernel
  have eq : r=197 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 197)).mp h
  subst r; change (10:ZMod (3*86287))^146≠1; rw [(residue (m:=3*86287) (e:=146) (r:=100858) (by decide +kernel))]; decide +kernel
theorem cover_86287 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 86287 k) :
    270 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 86287) D valid cover [2, 73, 197] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl|rfl|rfl <;> norm_num1) (by rw [order_86287]; decide)
theorem order_322403 : orderOf (10:ZMod (3*322403))=161201 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (residue (m:=3*322403) (e:=161201) (r:=1) (by decide +kernel))
  intro r hr hd
  have h : r ∣ 161201 := hd
  have eq : r=161201 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num1 : Nat.Prime 161201)).mp h
  subst r; change (10:ZMod (3*322403))^1≠1; rw [(residue (m:=3*322403) (e:=1) (r:=10) (by decide +kernel))]; decide +kernel
theorem cover_322403 (D : Finset ℕ) (cutoff : ℕ)
    (valid : ∀ q∈D, q.Prime ∧ Nat.Coprime 10 q)
    (cover : ∀ k, cutoff<k → ∃ q∈D, q∣append3 322403 k) :
    161201 ≤ D.card := by
  exact append_cover_bound (by norm_num1 : Nat.Prime 322403) D valid cover [161201] (by simp only [List.mem_cons,List.mem_nil_iff,or_false]; intro r h; rcases h with rfl; norm_num1) (by rw [order_322403]; decide)

/-- A disjoint covering of one full period. All searches are finite for each K. -/
def H1 : Prop := ∀ K : ℕ, 7≤K →
    let B := 2^(K-1)
    ∀ F : Finset ℕ, F ⊆ range (10^B) → F.card=K → ∀ p∈F, 5≤p →
    (∀ q∈F, q.Prime ∧ Nat.Coprime 10 q) →
    (∀ q∈F, ∃ m, 0<m ∧ m≤B ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K) →
    (∀ t<B.factorial, ∃ q∈F, q∣append3 p t) →
    (∀ q∈F, ∃ t<B.factorial, ∀ r∈F, r∣append3 p t ↔ r=q) →
    (∀ t<B.factorial, ∀ q∈F, ∀ r∈F, q∣append3 p t → r∣append3 p t → q=r) → ∃ k<B, 0<k ∧ (append3 p k).Prime

/-- An irredundant covering with an overlap in its period. -/
def H2 : Prop := ∀ K : ℕ, 7≤K →
    let B := 2^(K-1)
    ∀ F : Finset ℕ, F ⊆ range (10^B) → F.card=K → ∀ p∈F, 5≤p →
    (∀ q∈F, q.Prime ∧ Nat.Coprime 10 q) →
    (∀ q∈F, ∃ m, 0<m ∧ m≤B ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K) →
    (∀ t<B.factorial, ∃ q∈F, q∣append3 p t) →
    (∀ q∈F, ∃ t<B.factorial, ∀ r∈F, r∣append3 p t ↔ r=q) →
    (∃ t<B.factorial, ∃ q∈F, ∃ r∈F, q≠r ∧ q∣append3 p t ∧ r∣append3 p t) → ∃ k<B, 0<k ∧ (append3 p k).Prime
theorem main : H1 → H2 → OMA.R_oeis_a232210_R2.H1 := by
  intro disjoint overlapCase n hn D _mem _extra valid
  let p := Nat.nth Nat.Prime (n-1)
  have pp : p.Prime := Nat.prime_nth_prime _
  have p5 : 5≤p := Nat.nth_prime_two_eq_five ▸
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 2≤n-1)
  by_contra! bad
  have full : ∀ k, ∃ q∈D, q∣append3 p k := total_cover
    (fun q h => ⟨(valid q h).1.pos,(valid q h).2⟩) (cutoff:=0) (fun k hk => by
      obtain ⟨q,hq,hdiv,lt⟩ := bad k hk;exact ⟨q,hq,hdiv⟩)
  obtain ⟨F,sub,cov,solo⟩ := bounded_subcover p D full
  have vf (q) (h : q∈F) := valid q (sub h)
  have Kbig : 7≤F.card := by
    by_contra! lo
    exact six_impossible pp (by omega) F (by omega) vf cov
  obtain ⟨r,hr,hit⟩ := cov 0
  have rd : r∣p := by simpa [append3,threes] using hit
  have pm : p∈F := (Nat.prime_dvd_prime_iff_eq (vf r hr).1 pp).mp rd ▸ hr
  let B := 2^(F.card-1)
  let m (q : ℕ) := orderOf (10:ZMod (3*q))
  have mpos (q) (h:q∈F) : 0<m q := (orbit_finite (vf q h).1.pos (vf q h).2).orderOf_pos
  have restrict (q) (h:q∈F) : 1+((m q).primeFactorsList.map (fun l => l-1)).sum ≤ F.card ∧ m q≤B := by
    obtain ⟨x,hx⟩ := solo q h;exact order_private F vf cov h x hx
  have domain : F⊆range (10^B) := by
    intro q h;exact mem_range.mpr ((candidate_size (vf q h).1.pos (vf q h).2).trans_le
      (Nat.pow_le_pow_right (by decide) (restrict q h).2))
  have cert (q) (h:q∈F) : ∃ v, 0<v ∧ v≤B ∧ (3*q)∣10^v-1 ∧
      1+(v.primeFactorsList.map (fun l => l-1)).sum ≤ F.card := by
    have e : (10:ℕ)^(m q) ≡ 1 [MOD 3*q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp;push_cast;exact pow_orderOf_eq_one _
    exact ⟨m q,mpos q h,(restrict q h).2,(Nat.modEq_iff_dvd' (Nat.succ_le_of_lt
      (by positivity : 0<(10:ℕ)^(m q)))).mp e.symm,(restrict q h).1⟩
  have one (q) (hq:q∈F) : ∃ y<B.factorial, ∀ r∈F, r∣append3 p y ↔ r=q := by
    obtain ⟨x,hx⟩ := solo q hq
    refine ⟨x%B.factorial,Nat.mod_lt _ (Nat.factorial_pos _),fun r rh => ?_⟩
    have mo := (Nat.mod_modEq x B.factorial).of_dvd (Nat.dvd_factorial (mpos r rh) (restrict r rh).2)
    have eq := (orbit_finite (vf r rh).1.pos (vf r rh).2).pow_eq_pow_iff_modEq.mpr mo
    rw [← hx r rh,hit_iff,hit_iff,eq]
  have assigned : ∃ k<B, 0<k ∧ (append3 p k).Prime := by
    by_cases h : ∀ t<B.factorial, ∀ q∈F, ∀ r∈F, q∣append3 p t → r∣append3 p t → q=r
    · exact disjoint _ Kbig F domain rfl p pm p5 vf cert (fun t _ => cov t) one h
    · push Not at h
      obtain ⟨t,ht,q,hq,r,hr,dq,dr,ne⟩ := h
      exact overlapCase _ Kbig F domain rfl p pm p5 vf cert (fun t _ => cov t) one
        ⟨t,ht,q,hq,r,hr,ne,dq,dr⟩
  obtain ⟨k,_,hk,pn⟩ := assigned
  obtain ⟨q,hq,di,small⟩ := bad k hk
  have hitEq := (Nat.prime_dvd_prime_iff_eq (valid q hq).1 pn).mp di
  change q<append3 p k at small
  omega

theorem finite_converse (solved : OMA.R_oeis_a232210_R2.H1) (K : ℕ)
    (F : Finset ℕ) (dom : F⊆range (10^(2^(K-1)))) (p : ℕ) (pm : p∈F) (p5 : 5≤p)
    (valid : ∀ q∈F, q.Prime ∧ Nat.Coprime 10 q)
    (cert : ∀ q∈F, ∃ m, 0<m ∧ m≤2^(K-1) ∧ (3*q)∣10^m-1 ∧
      1+(m.primeFactorsList.map (fun l => l-1)).sum ≤ K)
    (period : ∀ t<(2^(K-1)).factorial, ∃ q∈F, q∣append3 p t) :
    ∃ k<2^(K-1), 0<k ∧ (append3 p k).Prime := by
  let B := 2^(K-1)
  let n := Nat.count Nat.Prime p+1
  have pp := (valid p pm).1
  have idx : Nat.nth Nat.Prime (n-1)=p := by simp [n,Nat.nth_count pp]
  have n3 : 3≤n := by
    by_contra! h
    have h' := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : n-1≤1)
    rw [idx,Nat.nth_prime_one_eq_three] at h';omega
  have covered (k) : ∃ q∈F, q∣append3 p k := by
    obtain ⟨q,hq,h⟩ := period (k%B.factorial) (Nat.mod_lt _ (Nat.factorial_pos _))
    obtain ⟨m,hm,mb,dv,_⟩ := cert q hq
    have e : (10:ZMod (3*q))^m=1 := by
      have a : 1≤(10:ℕ)^m := Nat.succ_le_of_lt (by positivity)
      simpa using (ZMod.natCast_eq_natCast_iff (10^m) 1 (3*q)).mpr ((Nat.modEq_iff_dvd' a).mpr dv).symm
    have ord := (orderOf_dvd_of_pow_eq_one e).trans (Nat.dvd_factorial hm mb)
    exact ⟨q,hq,(hit_class (valid q hq).1.pos (valid q hq).2 h k).2 ((Nat.mod_modEq _ _).of_dvd ord)⟩
  have glue {C : List ℕ}
      (outside : (∃ q∈F, q∉C) → ∃ k, 0<k ∧ ∀ q∈F, q∣append3 p k → append3 p k≤q)
      (inside : (∀ q∈F, q∈C) → ∃ k, 0<k ∧ ∀ q∈F, ¬q∣append3 p k) :
      ∃ k, 0<k ∧ ∀ q∈F, q∣append3 p k → append3 p k≤q := by
    by_cases h : ∃ q∈F, q∉C
    · exact outside h
    · push Not at h
      obtain ⟨k,hk,no⟩ := inside h
      exact ⟨k,hk,fun q hq h => (no q hq h).elim⟩
  have s := solved n n3 F (idx ▸ pm)
  rw [idx] at s
  obtain ⟨k,hk,small⟩ := glue (fun h => s h valid)
    (OMA.R_oeis_a232210_R2.catalogue_does_not_cover p pp F valid)
  obtain ⟨q,hq,hdiv⟩ := covered k
  have eq : q=append3 p k := le_antisymm (Nat.le_of_dvd (by unfold append3; positivity) hdiv) (small q hq hdiv)
  have low : 10^k ≤ append3 p k := by unfold append3; nlinarith [Nat.mul_le_mul_right (10^k) (by omega : 1≤p)]
  have bound := mem_range.mp (dom hq)
  exact ⟨k,(Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (low.trans_lt (eq ▸ bound)),hk,eq ▸ (valid q hq).1⟩

theorem exact_finite_reduction : OMA.R_oeis_a232210_R2.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro s
    constructor <;> intro K _ _B F dom _ p pm p5 valid cert period _ _ <;>
      exact finite_converse s K F dom p pm p5 valid cert period
  · rintro ⟨a,b⟩;exact main a b

end OMA.R_oeis_a232210_R2_H1_R1
