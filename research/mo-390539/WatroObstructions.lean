import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring

/-! Integer range bounds and one-exception additive obstructions for Ronald Watro’s modular coloring question. -/

namespace ModularRange

open Finset

def modulus (k N : ℕ) : ℕ := k * N.choose k / N

def Coloring (k N : ℕ) (f : (Fin k → ℕ) → ℤ) : Prop :=
  ∀ a b : Fin k → ℕ, StrictMono a → StrictMono b → (∀ i, a i < N) → (∀ i, b i < N) →
    f a % (modulus k N : ℤ) = f b % (modulus k N : ℤ) →
      a = b ∨ Disjoint (Set.range a) (Set.range b)

def edges (k N : ℕ) := (range N).powersetCard k

noncomputable def label {k : ℕ} (f : (Fin k → ℕ) → ℤ) (s : Finset ℕ) : ℤ :=
  if h : s.card = k then f (s.orderEmbOfFin h) else 0

theorem modulus_eq {k N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    modulus k N = (N-1).choose (k-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [modulus,Nat.succ_sub_one]
  rw [Nat.mul_comm, ←Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (by omega)]

private theorem modulus_pos {k N : ℕ} (hk : 0 < k) (hle : k ≤ N) :
    0 < modulus k N := by
  rw [modulus_eq hk (by omega)]
  exact Nat.choose_pos (by omega)

private def residue (m : ℕ) (hm : 0<m) (z : ℤ) : Fin m :=
  ⟨(z % (m:ℤ)).toNat, by
    have h := Int.emod_lt_of_pos z (show (0:ℤ)<m by omega)
    omega⟩

private theorem same_edge {k N : ℕ} {f : (Fin k → ℕ) → ℤ}
    (hm : 0 < modulus k N) (hf : Coloring k N f) {s t : Finset ℕ}
    (hs : s ∈ edges k N) (ht : t ∈ edges k N) {x : ℕ} (xs : x∈s) (xt : x∈t)
    (he : residue _ hm (label f s) = residue _ hm (label f t)) : s=t := by
  obtain ⟨ss,sc⟩ := mem_powersetCard.mp hs
  obtain ⟨ts,tc⟩ := mem_powersetCard.mp ht
  have eqv := congrArg Fin.val he
  simp only [residue, label, dif_pos sc, dif_pos tc] at eqv
  have hn := Int.emod_nonneg (f (s.orderEmbOfFin sc)) (show (modulus k N:ℤ)≠0 by omega)
  have hn' := Int.emod_nonneg (f (t.orderEmbOfFin tc)) (show (modulus k N:ℤ)≠0 by omega)
  have h := hf _ _ (s.orderEmbOfFin sc).strictMono (t.orderEmbOfFin tc).strictMono
    (fun i => mem_range.mp (ss (s.orderEmbOfFin_mem sc i)))
    (fun i => mem_range.mp (ts (t.orderEmbOfFin_mem tc i))) (by omega)
  rcases h with e | hd
  · apply Finset.coe_injective
    simpa only [range_orderEmbOfFin] using congrArg Set.range e
  · rw [range_orderEmbOfFin,range_orderEmbOfFin,Set.disjoint_left] at hd
    exact (hd xs xt).elim

private theorem every_star {k N : ℕ} {f : (Fin k → ℕ) → ℤ}
    (hk : 0<k) (hle : k≤N) (hf : Coloring k N f) (x : ℕ) (hx : x<N)
    (c : Fin (modulus k N)) :
    ∃ s∈edges k N, x∈s ∧ residue _ (modulus_pos hk hle) (label f s) = c := by
  classical
  let star := (edges k N).filter (fun s => x ∈ s)
  let color := fun s => residue _ (modulus_pos hk hle) (label f s)
  have sz : star.card = modulus k N := by
    have h := card_filter_powersetCard_subset {x} (range N) k (by simpa using hx) (by simpa)
    simpa [star,edges,modulus_eq hk (by omega : 0<N)] using h
  have inj : Set.InjOn color (↑star) := by
    intro s hs t ht h
    obtain ⟨hs,xs⟩ := mem_filter.mp hs
    obtain ⟨ht,xt⟩ := mem_filter.mp ht
    exact same_edge _ hf hs ht xs xt h
  have cover : star.image color = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [card_image_of_injOn inj,sz]
  have cm : c∈star.image color := cover ▸ mem_univ c
  obtain ⟨s,hs,he⟩ := mem_image.mp cm
  exact ⟨s,(mem_filter.mp hs).1,(mem_filter.mp hs).2,he⟩

private theorem enlarge {k N : ℕ} {s : Finset ℕ} (h : s∈edges k N) :
    s∈edges k (N+k) := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
  exact mem_powersetCard.mpr ⟨hs.trans (range_mono (by omega)),hc⟩

/-- If an old residue class has one integer label, that label has the new residue
of the unique edge made entirely of the k newly adjoined vertices. -/
private theorem one_label_forces {k N : ℕ} {f : (Fin k → ℕ) → ℤ}
    (hk : 0<k) (hle : k≤N) (ho : Coloring k N f) (hn : Coloring k (N+k) f)
    (c : Fin (modulus k N)) (z : ℤ)
    (single : ∀ s∈edges k N, residue _ (modulus_pos hk hle) (label f s)=c → label f s=z) :
    residue _ (modulus_pos hk (by omega : k≤N+k)) (label f (Ico N (N+k))) =
      residue _ (modulus_pos hk (by omega : k≤N+k)) z := by
  let rn := residue _ (modulus_pos hk (by omega : k≤N+k))
  obtain ⟨s,hs,hNs,he⟩ := every_star hk (by omega) hn N (by omega) (rn z)
  have avoid : s ⊆ Ico N (N+k) := by
    intro x xs
    have xmax := mem_range.mp ((mem_powersetCard.mp hs).1 xs)
    refine mem_Ico.mpr ⟨?_,xmax⟩
    by_contra! hx
    obtain ⟨t,ht,xt,te⟩ := every_star hk hle ho x hx c
    have tz := single t ht te
    have eqst : s=t := same_edge _ hn hs (enlarge ht) xs xt (by simpa [tz] using he)
    have := mem_range.mp ((mem_powersetCard.mp ht).1 (eqst ▸ hNs))
    omega
  have seq : s=Ico N (N+k) := eq_of_subset_of_card_le avoid (by
    rw [(mem_powersetCard.mp hs).2,Nat.card_Ico]; omega)
  simpa only [seq] using he

/-- Necessary two-level bound on the number of distinct *integers* on old edges. -/
theorem integer_image_lower {k N : ℕ} {f : (Fin k → ℕ) → ℤ}
    (hk : 0<k) (hle : k≤N) (ho : Coloring k N f) (hn : Coloring k (N+k) f) :
    2 * modulus k N ≤ ((edges k N).image (label f)).card + 1 := by
  classical
  let R := residue _ (modulus_pos hk hle)
  let vals := (edges k N).image (label f)
  let fib := fun c : Fin (modulus k N) => vals.filter (fun z => R z = c)
  have positive (c) : 0 < (fib c).card := by
    obtain ⟨s,hs,_,hc⟩ := every_star hk hle ho 0 (by omega) c
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hs,hc⟩⟩
  have single (c) (hc : (fib c).card ≤ 1) :
      ∃ s∈edges k N, 0∈s ∧ R (label f s)=c ∧
        (∀ t∈edges k N, R (label f t)=c → label f t=label f s) := by
    obtain ⟨s,hs,h0,he⟩ := every_star hk hle ho 0 (by omega) c
    refine ⟨s,hs,h0,he,fun t ht et => card_le_one.mp hc _ ?_ _ ?_⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ ht,et⟩
    · exact mem_filter.mpr ⟨mem_image_of_mem _ hs,he⟩
  let all : Finset (Fin (modulus k N)) := univ
  let small := all.filter (fun c => (fib c).card ≤ 1)
  have few : small.card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨s,hs,xs,cs,sc⟩ := single c (mem_filter.mp hc).2
    obtain ⟨t,ht,xt,ct,tc⟩ := single d (mem_filter.mp hd).2
    have se := one_label_forces hk hle ho hn c _ sc
    have te := one_label_forces hk hle ho hn d _ tc
    have st := same_edge _ hn (enlarge hs) (enlarge ht) xs xt (se.symm.trans te)
    simp [←cs,←ct,st]
  have sumfib : vals.card = ∑ c ∈ all, (fib c).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have bound : ∑ c∈all, 2 ≤ (∑ c∈all, (fib c).card) + small.card := by
    calc
      _ ≤ ∑ c∈all, ((fib c).card + if (fib c).card ≤ 1 then 1 else 0) := by
        apply sum_le_sum
        intro c _
        have := positive c
        split <;> omega
      _ = _ := by simp [sum_add_distrib,small,Finset.sum_boole]
  have hh : all.card = modulus k N := by simp [all]
  simp only [sum_const,Nat.nsmul_eq_mul,hh,←sumfib] at bound
  change 2 * modulus k N ≤ vals.card + 1
  omega

/-- The circle construction with the distinguished vertex zero. -/
def circle (e : Fin 2 → ℕ) : ℤ :=
  if e 0 = 0 then 2 * (e 1 : ℤ) else (e 0 : ℤ) + (e 1 : ℤ)

private theorem circle_at {q a b c d : ℕ}
    (hab : a<b) (hbn : b < 2*q) (hcd : c<d) (hdn : d<2*q)
    (share : a=c ∨ a=d ∨ b=c ∨ b=d)
    (same : (if a=0 then 2*(b:ℤ) else (a:ℤ)+b) % (2*(q:ℤ)-1) =
      (if c=0 then 2*(d:ℤ) else (c:ℤ)+d) % (2*(q:ℤ)-1)) : a=c ∧ b=d := by
  have h := Int.modEq_iff_dvd.mp same
  obtain ⟨t,ht⟩ := h
  have pos : (0:ℤ) ≤ 2*(q:ℤ)-1 := by omega
  split_ifs at ht
  all_goals
    have lo : -2<t := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h pos
      omega
    have hi : t<2 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h pos
      omega
    interval_cases t <;> omega

theorem circle_coloring {N : ℕ} (hN : 0<N) (even : 2 ∣ N) : Coloring 2 N circle := by
  obtain ⟨q,rfl⟩ := even
  intro a b ha hb hNa hNb he
  have hm : (modulus 2 (2*q) : ℤ) = 2*(q:ℤ)-1 := by
    rw [modulus_eq (by decide) hN]
    simp only [Nat.reduceSub,Nat.choose_one_right]
    omega
  rw [hm] at he
  have hab := ha (show (0:Fin 2)<1 by decide)
  have hcd := hb (show (0:Fin 2)<1 by decide)
  by_cases sh : a 0=b 0 ∨ a 0=b 1 ∨ a 1=b 0 ∨ a 1=b 1
  · obtain ⟨h0,h1⟩ := circle_at hab (hNa 1) hcd (hNb 1) sh he
    exact Or.inl (funext fun i => by fin_cases i <;> assumption)
  · right
    rw [Set.disjoint_left]
    rintro x ⟨i,rfl⟩ ⟨j,hj⟩
    fin_cases i <;> fin_cases j <;> aesop

/-- The universal lower bound is attained at every positive even order for pairs. -/
theorem circle_exact {N : ℕ} (hN : 0<N) (even : 2 ∣ N) :
    ((edges 2 N).image (label circle)).card + 1 = 2 * (N-1) := by
  have hn : 2≤N := Nat.le_of_dvd hN even
  have lower := integer_image_lower (by decide : 0<2) hn
    (circle_coloring hN even) (circle_coloring (by omega) (dvd_add even (dvd_refl 2)))
  rw [modulus_eq (by decide) hN] at lower
  simp only [Nat.reduceSub,Nat.choose_one_right] at lower
  have sub : (edges 2 N).image (label circle) ⊆ Icc (2:ℤ) (2*(N:ℤ)-2) := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hsub,hsz⟩ := mem_powersetCard.mp hs
    have h01 := (s.orderEmbOfFin hsz).strictMono (show (0:Fin 2)<1 by decide)
    have h1 := mem_range.mp (hsub (s.orderEmbOfFin_mem hsz 1))
    simp only [label,dif_pos hsz,circle,mem_Icc]
    split <;> omega
  have upper := card_le_card sub
  rw [Int.card_Icc] at upper
  omega

end ModularRange

namespace ModularRange
open Finset

/-- All degree-d moments vanish if every incidence multiplicity of degree at most d
vanishes in the coefficient field. -/
theorem subset_moment {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (r d : ℕ) (w : α → ZMod p) (hdr : d≤r)
    (incl : ∀ j≤d, p ∣ (Fintype.card α-j).choose (r-j)) :
    (∑ s∈(univ : Finset α).powersetCard r, (∑ x∈s,w x)^d)=0 := by
  classical
  let E := (univ : Finset α).powersetCard r
  have entry (s : Finset α) :
      (∑ x∈s,w x)^d = ∑ a : Fin d → α,
        if univ.image a ⊆ s then ∏ i, w (a i) else 0 := by
    rw [←sum_filter, show (∑ x∈s, w x) = ∑ x : α, if x∈s then w x else 0 by simp]
    rw [Fintype.sum_pow]
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : univ.image a ⊆ s
    · rw [if_pos h]
      apply prod_congr rfl
      intro i hi
      exact if_pos (h (mem_image_of_mem a hi))
    · rw [if_neg h]
      have hn : ∃ i, a i ∉ s := by
        by_contra! hn
        apply h
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact hn i
      obtain ⟨i,hi⟩ := hn
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [entry]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [←sum_filter,sum_const, nsmul_eq_mul]
  let U := univ.image a
  have hd : U.card ≤ d := (card_image_le.trans_eq (by simp))
  have hc := card_filter_powersetCard_subset U (univ : Finset α) r (subset_univ _) (hd.trans hdr)
  simp only [card_univ] at hc
  have hz : (((Fintype.card α - U.card).choose (r-U.card) : ℕ) : ZMod p)=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (incl U.card hd)
  rw [hc,hz,zero_mul]

/-- In this regime the number of zero-sum r-element subsets is a multiple of p. -/
theorem zero_sum_subset_count {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (r : ℕ) (w : α → ZMod p) (hdr : p-1≤r)
    (incl : ∀ j≤p-1, p ∣ (Fintype.card α-j).choose (r-j)) :
    p ∣ (((univ : Finset α).powersetCard r).filter fun s => ∑ x∈s,w x=0).card := by
  classical
  let E := (univ : Finset α).powersetCard r
  have hm : (∑ s∈E, (∑ x∈s,w x)^(p-1))=0 :=
    subset_moment r (p-1) w hdr incl
  have hc : (E.card : ZMod p)=0 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    simpa [E,card_powersetCard] using incl 0 (Nat.zero_le _)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  change (((E.filter fun s => ∑ x∈s,w x=0).card : ℕ) : ZMod p) = 0
  calc
    _ = ∑ s∈E, (if (∑ x∈s,w x)=0 then 1 else 0 : ZMod p) := by simp
    _ = ∑ s∈E, (1 - (∑ x∈s,w x)^(p-1)) := by
      apply sum_congr rfl
      intro s _
      rw [ZMod.pow_card_sub_one]
      split <;> simp_all
    _ = 0 := by simp [sum_sub_distrib,hm,hc]

/-- A sufficient finite certificate against assigning all residues exactly once as
restricted r-term sums in a cyclic group. -/
theorem no_perfect_sums {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} [Fact p.Prime] (r : ℕ) (w : α → ℤ) (hdr : p-1≤r)
    (incl : ∀ j≤p-1, p ∣ (Fintype.card α-j).choose (r-j))
    (exactly_one : ¬ p ∣ (Fintype.card α).choose r / p) :
    ¬ Set.InjOn (fun s : Finset α => (∑ x∈s,w x) % ((Fintype.card α).choose r : ℤ))
      ((univ : Finset α).powersetCard r : Set (Finset α)) := by
  classical
  intro hi
  let E := (univ : Finset α).powersetCard r
  let M := (Fintype.card α).choose r
  have m0 : M ≠ 0 := by
    intro hz
    change ¬ p ∣ M / p at exactly_one
    simp [hz] at exactly_one
  have pm : p ∣ M := by simpa [M] using incl 0 (Nat.zero_le _)
  let v := fun s : Finset α => ∑ x∈s,w x
  let idx := fun s => ((v s - 1) % (M:ℤ)).toNat
  have rng (s) : idx s < M := by
    have := Int.emod_lt_of_pos (v s-1) (show (0:ℤ)<M by omega)
    dsimp [idx]; omega
  have shift (s) : (idx s : ℤ)+1 ≡ v s [ZMOD (M:ℤ)] := by
    have h := Int.emod_nonneg (v s-1) (show (M:ℤ)≠0 by omega)
    have hmod : (v s-1) % (M:ℤ) ≡ v s-1 [ZMOD (M:ℤ)] :=
      Int.mod_modEq _ _
    have he := hmod.add_right 1
    simpa [idx,Int.toNat_of_nonneg h] using he
  have inj : Set.InjOn idx (↑E) := by
    intro s hs t ht he
    apply hi hs ht
    exact (shift s).symm.trans (he ▸ shift t)
  have cover : E.image idx = range M := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (rng s)
    · simp [card_image_of_injOn inj,E,M,card_powersetCard]
  have test (s) : (∑ x∈s, (w x : ZMod p)) = 0 ↔ p ∣ idx s + 1 := by
    rw [← Int.cast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := (shift s).of_dvd (show (p:ℤ) ∣ (M:ℤ) by exact_mod_cast pm)
    change (p:ℤ) ∣ v s ↔ _
    have hb : v s ≡ 0 [ZMOD (p:ℤ)] ↔ (idx s : ℤ)+1 ≡ 0 [ZMOD (p:ℤ)] :=
      ⟨fun e => h.trans e, fun e => h.symm.trans e⟩
    rw [← Int.modEq_zero_iff_dvd, hb,Int.modEq_zero_iff_dvd]
    exact_mod_cast Iff.rfl
  have counts : (E.filter fun s => (∑ x∈s, (w x : ZMod p))=0).card = M / p := by
    rw [←Nat.card_multiples M p,←cover,Finset.filter_image, card_image_of_injOn (inj.mono (by
      intro s hs; exact (mem_filter.mp hs).1))]
    congr 1
    ext s
    simp [test]
  have hd := zero_sum_subset_count r (fun x => (w x : ZMod p)) hdr incl
  change p ∣ (E.filter fun s => (∑ x∈s, (w x : ZMod p))=0).card at hd
  rw [counts] at hd
  exact exactly_one hd

end ModularRange

namespace ModularRange
open Finset

/-- The numerical certificate applies to every choice of one exceptional vertex.
The injection g enumerates the ordinary vertices; off the exceptional star even a
level-dependent affine vertex sum modulo the modulus is impossible. -/
theorem punctured_obstruction {r m p : ℕ} [Fact p.Prime]
    (large : 2*r<m) (deg : p-1≤r)
    (inclusions : ∀ j≤p-1, p∣(m-j).choose (r-j)) (exactly_one : ¬p∣m.choose r / p)
    (g : Fin m ↪ ℕ) (hg : ∀ i, g i < m+1)
    (f : (Fin (r+1) → ℕ) → ℤ) (hf : Coloring (r+1) (m+1) f)
    (w : Fin m → ℤ) (offset : ℤ) :
    ¬ ∀ s∈(univ : Finset (Fin m)).powersetCard (r+1),
        label f (s.map g) ≡ offset + ∑ x∈s,w x [ZMOD (m.choose r:ℤ)] := by
  classical
  intro linear
  apply no_perfect_sums r w deg (by simpa using inclusions) (by simpa using exactly_one)
  intro s hs t ht he
  have sc := (mem_powersetCard.mp hs).2
  have tc := (mem_powersetCard.mp ht).2
  have small : (s∪t).card < m := by
    have h := card_union_le s t
    omega
  obtain ⟨x,hx⟩ : ∃ x : Fin m, x∉s∪t := by
    by_contra! h
    have eq : s∪t=univ := eq_univ_of_forall h
    simp [eq] at small
  have xs : x ∉ s := fun h => hx (mem_union_left _ h)
  have xt : x ∉ t := fun h => hx (mem_union_right _ h)
  have sm : insert x s ∈ (univ : Finset (Fin m)).powersetCard (r+1) :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [xs,sc]⟩
  have tm : insert x t ∈ (univ : Finset (Fin m)).powersetCard (r+1) :=
    mem_powersetCard.mpr ⟨subset_univ _, by simp [xt,tc]⟩
  have inE (a) (ha : a∈(univ : Finset (Fin m)).powersetCard (r+1)) :
      a.map g ∈ edges (r+1) (m+1) := by
    refine mem_powersetCard.mpr ⟨?_,by simpa using (mem_powersetCard.mp ha).2⟩
    intro v hv
    obtain ⟨y,_,rfl⟩ := mem_map.mp hv
    exact mem_range.mpr (hg y)
  have modM : modulus (r+1) (m+1)=m.choose r := by
    simp [modulus_eq (Nat.succ_pos _) (Nat.succ_pos _)]
  have eqc : label f ((insert x s).map g) ≡ label f ((insert x t).map g)
      [ZMOD (m.choose r:ℤ)] := by
    apply (linear _ sm).trans
    apply (Int.ModEq.trans · (linear _ tm).symm)
    simp only [sum_insert xs,sum_insert xt,←add_assoc,Fintype.card_fin] at he ⊢
    exact Int.ModEq.add_left _ he
  obtain ⟨ss,ssz⟩ := mem_powersetCard.mp (inE _ sm)
  obtain ⟨ts,tsz⟩ := mem_powersetCard.mp (inE _ tm)
  have hh := hf _ _ (((insert x s).map g).orderEmbOfFin ssz).strictMono
    (((insert x t).map g).orderEmbOfFin tsz).strictMono
    (fun i => mem_range.mp (ss (orderEmbOfFin_mem _ ssz i)))
    (fun i => mem_range.mp (ts (orderEmbOfFin_mem _ tsz i)))
    (by simpa only [label,dif_pos ssz,dif_pos tsz,modM,Int.ModEq] using eqc)
  rcases hh with h | hd
  · have eq : (insert x s).map g = (insert x t).map g := Finset.coe_injective
      (by simpa only [range_orderEmbOfFin] using congrArg Set.range h)
    have same := (map_injective g) eq
    simpa [xs,xt] using congrArg (fun a => a.erase x) same
  · rw [range_orderEmbOfFin,range_orderEmbOfFin,Set.disjoint_left] at hd
    exact (hd (mem_map_of_mem _ (mem_insert_self _ _)) (mem_map_of_mem _ (mem_insert_self _ _))).elim

end ModularRange

namespace ModularRange
open Finset

private theorem carry_iff {r m d : ℕ} (hr : r≤m) (hd : 0<d) :
    d ≤ r%d + (m-r)%d ↔ m%d < r%d := by
  have eq : r+(m-r)=m := by omega
  have hl := Nat.mod_lt (m-r) hd
  constructor
  · intro h
    have q := Nat.add_mod_add_of_le_add_mod h
    rw [eq] at q
    omega
  · intro h
    by_contra! ht
    have q := Nat.add_mod_of_add_mod_lt ht
    rw [eq] at q
    omega

private theorem minus_mod {n d j : ℕ} (hd : 0<d) (hj : j≤n%d) :
    (n-j)%d = n%d-j := by
  have h := Nat.div_add_mod n d
  have e : n-j=d*(n/d)+(n%d-j) := by omega
  rw [e,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by have := Nat.mod_lt n hd; omega)]

private theorem factor_one {r m p a : ℕ} (hp : p.Prime) (hr : r≤m)
    (base : m % p^(a+2) = p^(a+1) + (p^a-1))
    (low : p^a≤r) (high : r<p^(a+1)) :
    (m.choose r).factorization p = 1 := by
  classical
  have ppos := hp.pos
  have pos : 0<p^a := pow_pos ppos _
  have nextpos : 0<p^(a+1) := pow_pos ppos _
  have big : p^a < p^(a+1) := pow_lt_pow_right₀ hp.one_lt (by omega)
  have mid : m % p^(a+1) = p^a-1 := by
    rw [←Nat.mod_mod_of_dvd m (pow_dvd_pow p (show a+1≤a+2 by omega)),base,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  let b := Nat.log p m+a+3
  rw [Nat.factorization_choose hp hr (show Nat.log p m<b by dsimp [b]; omega)]
  suffices eq : (Ico 1 b).filter (fun i => p^i ≤ r%p^i + (m-r)%p^i) = {a+1} by simp [eq]
  ext i
  simp only [mem_filter,mem_Ico,mem_singleton]
  rw [carry_iff hr (pow_pos ppos _)]
  constructor
  · rintro ⟨_,h⟩
    rcases lt_trichotomy i (a+1) with hi | he | hi
    · have dvd := pow_dvd_pow p (show i≤a by omega)
      have red : m%p^i=(p^a-1)%p^i := by
        rw [←Nat.mod_mod_of_dvd m (pow_dvd_pow p (show i≤a+1 by omega)),mid]
      have eq : (p^a-1)%p^i+1=p^i := by
        have z := Nat.mod_eq_zero_of_dvd dvd
        have hh : ((p^a-1)%p^i+1)%p^i=0 := by
          rw [Nat.mod_add_mod,Nat.sub_add_cancel (by omega),z]
        have hz : 0 < p^i := pow_pos ppos _
        have hrange := Nat.mod_lt (p^a-1) hz
        by_contra! hne
        rw [Nat.mod_eq_of_lt (show (p^a-1)%p^i+1 < p^i by omega)] at hh
        exact Nat.succ_ne_zero _ hh
      have := Nat.mod_lt r (pow_pos ppos i)
      omega
    · exact he
    · have le : p^(a+1)+(p^a-1)≤m%p^i := by
        rw [←base,←Nat.mod_mod_of_dvd m (pow_dvd_pow p (show a+2 ≤ i by omega))]
        exact Nat.mod_le _ _
      have := Nat.mod_le r (p^i)
      omega
  · rintro rfl
    refine ⟨⟨by omega,by dsimp [b]; omega⟩,?_⟩
    rw [mid,Nat.mod_eq_of_lt high]
    omega

private theorem inclusion_dvd {r m p a : ℕ} (hp : p.Prime) (hr : r≤m)
    (small : p≤p^a) (mid : m % p^(a+1) = p^a-1)
    (low : p^a≤r) (high : r<p^(a+1)) {j : ℕ} (hj : j<p) :
    p ∣ (m-j).choose (r-j) := by
  classical
  have ord : r-j≤m-j := Nat.sub_le_sub_right hr j
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_pos ord).ne').mpr
  let b := Nat.log p (m-j)+a+3
  rw [Nat.factorization_choose hp ord (show Nat.log p (m-j)<b by dsimp [b]; omega)]
  apply card_pos.mpr
  refine ⟨a+1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by dsimp [b]; omega⟩,?_⟩⟩
  rw [carry_iff ord (pow_pos hp.pos _),minus_mod (pow_pos hp.pos _) (by omega),mid,
    Nat.mod_eq_of_lt (show r-j<p^(a+1) by omega)]
  omega

/-- For each k≥3 there are arbitrarily large admissible orders at which even a
level-dependent affine sum of vertex weights, with one arbitrary exceptional
vertex and arbitrary values on its star, cannot implement a coloring. -/
theorem arbitrarily_large_nonadditive_orders (k T : ℕ) (hk : 3≤k) :
    ∃ N, T<N ∧ k ∣ N ∧ ∀ (g : Fin (N-1) ↪ ℕ), (∀ i, g i<N) →
      ∀ (f : (Fin k → ℕ) → ℤ), Coloring k N f →
      ∀ (w : Fin (N-1) → ℤ) (offset : ℤ),
      ¬ ∀ s∈(univ : Finset (Fin (N-1))).powersetCard k,
        label f (s.map g) ≡ offset + ∑ x∈s,w x [ZMOD (modulus k N : ℤ)] := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨p,hp,pr⟩ := Nat.exists_prime_and_dvd (by omega : r≠1)
  have pp := hp.pos
  have ple := Nat.le_of_dvd (by omega) pr
  have : Fact p.Prime := ⟨hp⟩
  let a := Nat.log p r
  have low : p^a≤r := Nat.pow_log_le_self p (by omega)
  have high : r<p^(a+1) := Nat.lt_pow_succ_log_self hp.one_lt r
  have a0 : 1≤a := by
    by_contra! h
    have eq : a=0 := by omega
    simp [eq] at high
    omega
  have small : p≤p^a := by
    simpa using (pow_le_pow_right' pp a0 : p^1≤p^a)
  have pa : 0<p^a := pow_pos pp _
  have big : p^a < p^(a+1) := pow_lt_pow_right₀ hp.one_lt (by omega)
  let D := p^(a+2)
  let u := p^(a+1)+(p^a-1)
  have uD : u<D := by
    change p^(a+1)+(p^a-1) < p^(a+1+1)
    rw [pow_succ p (a+1)]
    have h := Nat.mul_le_mul_left (p^(a+1)) hp.two_le
    omega
  have co : (r+1).Coprime D := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro bad
    have := (Nat.dvd_add_iff_right pr).mpr bad
    exact hp.not_dvd_one this
  let crt := Nat.chineseRemainder co r u
  let t := T + 2*r+1
  let m := crt.val + t*((r+1)*D)
  have b0 : 0 < (r+1)*D := Nat.mul_pos (by omega) (pow_pos pp _)
  have large : t≤m := by
    have h := Nat.mul_le_mul_left t b0
    dsimp [m]; omega
  have m1 : m ≡ r [MOD (r+1)] := by
    apply Nat.ModEq.trans _ crt.prop.1
    change (crt.val + t*((r+1)*D)) % (r+1) = crt.val%(r+1)
    rw [show t*((r+1)*D) = (t*D)*(r+1) by ring, Nat.add_mul_mod_self_right]
  have base : m % D = u := by
    have hc : crt.val%D=u := Nat.mod_eq_of_modEq crt.prop.2 uD
    change (crt.val+t*((r+1)*D))%D=u
    rw [←Nat.mul_assoc,Nat.add_mul_mod_self_right,hc]
  have mid : m % p^(a+1) = p^a-1 := by
    rw [←Nat.mod_mod_of_dvd m (pow_dvd_pow p (show a+1≤a+2 by omega))]
    change m % D % p^(a+1) = p^a-1
    rw [base]
    dsimp [u]
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have hm : 2*r<m := by dsimp [t] at large; omega
  have hrm : r≤m := by omega
  have fact1 := factor_one hp hrm base low high
  have exact1 : ¬ p∣m.choose r / p := by
    intro h
    have pM : p∣m.choose r :=
      (hp.dvd_iff_one_le_factorization (Nat.choose_pos hrm).ne').mpr (by omega)
    have prod := Nat.mul_dvd_mul_left p h
    rw [Nat.mul_div_cancel' pM,←pow_two] at prod
    have := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hrm).ne').mp prod
    omega
  have kn : (r+1) ∣ m+1 := by
    have x := m1.add_right 1
    apply Nat.modEq_zero_iff_dvd.mp
    exact x.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  refine ⟨m+1,by dsimp [t] at large; omega,kn,?_⟩
  simp only [Nat.add_one_sub_one]
  intro g hg f hf w offset
  rw [modulus_eq (Nat.succ_pos _) (Nat.succ_pos _)]
  simp only [Nat.add_one_sub_one]
  exact punctured_obstruction hm (by omega) (fun j hj => inclusion_dvd hp hrm small mid low high (by omega))
    exact1 g hg f hf w offset

end ModularRange
