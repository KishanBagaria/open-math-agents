import OMAReductions.R_mo_330734_R2
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Sum

/-!
# A small-independence case of Pálvölgyi's induced edge-colouring question

The parent dense-graph reduction is due to @Ha-Yo-Han. Write n=2m−1 and
r=ceil(n/10). If every r-set has at least m edges, it suffices to colour the
constraints on at most r vertices. The binomial theorem bounds their number
by less than 2^(m−1) for n≥128. The Property B first-moment argument gives a
colouring. Turán's theorem shows that the density requirement holds whenever
128 times the independence number is at most n.
-/

namespace OMA.R_mo_330734_R2_H2_R1
open Finset OMA.S_mo_330734 SimpleGraph

/-- The first-moment criterion for Property B, by counting all subsets of the ground set. -/
theorem color_family {α : Type*} [DecidableEq α] (E : Finset α) (F : Finset (Finset α))
    {m : ℕ} (hm : 1 ≤ m) (hF : ∀ T ∈ F, T ⊆ E ∧ m ≤ T.card)
    (few : F.card < 2^(m-1)) : ∃ c : α → Bool, ∀ T ∈ F,
      ∃ a ∈ T, ∃ b ∈ T, c a ≠ c b := by
  classical
  by_cases empty : F = ∅
  · subst F
    exact ⟨fun _ => false, by simp⟩
  obtain ⟨T₀,h₀⟩ := nonempty_iff_ne_empty.mpr empty
  have mE : m ≤ E.card := (hF _ h₀).2.trans (card_le_card (hF _ h₀).1)
  let bad (T : Finset α) := (E \ T).powerset ∪ (E \ T).powerset.image (fun R => R ∪ T)
  have bound (T) (hT : T ∈ F) : (bad T).card ≤ 2*2^(E.card-m) := by
    apply (card_union_le _ _).trans
    have h₁ : ((E \ T).powerset.image (fun R => R ∪ T)).card ≤ (E \ T).powerset.card := card_image_le
    have h₂ : (E \ T).powerset.card ≤ 2^(E.card-m) := by
      rw [card_powerset, card_sdiff_of_subset (hF _ hT).1]
      exact Nat.pow_le_pow_right (by decide) (by have := (hF _ hT).2; omega)
    omega
  have gap : (F.biUnion bad).card < E.powerset.card := by
    apply (card_biUnion_le_card_mul F bad _ bound).trans_lt
    rw [card_powerset]
    calc
      _ < 2^(m-1) * (2*2^(E.card-m)) := Nat.mul_lt_mul_of_pos_right few (by positivity)
      _ = 2^E.card := by
        rw [← mul_assoc, ← pow_succ, ← pow_add]
        congr 1
        omega
  obtain ⟨R,hR,good⟩ := exists_mem_notMem_of_card_lt_card gap
  have sub := mem_powerset.mp hR
  refine ⟨fun a => decide (a ∈ R), fun T hT => ?_⟩
  have hbad : R ∉ bad T := fun h => good (mem_biUnion.mpr ⟨T,hT,h⟩)
  have yes : ∃ a ∈ T, a ∈ R := by
    by_contra! no
    apply hbad
    apply mem_union_left
    apply mem_powerset.mpr
    intro x hx
    exact mem_sdiff.mpr ⟨sub hx, fun xt => no x xt hx⟩
  have nah : ∃ b ∈ T, b ∉ R := by
    by_contra! all
    apply hbad
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨R \ T, mem_powerset.mpr ?_, sdiff_union_of_subset (by exact all)⟩
    intro x hx
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  obtain ⟨a,at',ar⟩ := yes
  obtain ⟨b,bt,br⟩ := nah
  exact ⟨a,at',b,bt,by simp [ar,br]⟩

/-- Count the vertices of the Boolean lattice up to rank ceil(n/10). -/
theorem small_subsets {α : Type*} [DecidableEq α] (V : Finset α) {n m : ℕ}
    (hn : V.card = n) (hm : n+1=2*m) (large : 128 ≤ n) :
    (V.powerset.filter (fun T => T.card ≤ (n+9)/10)).card < 2^(m-1) := by
  let r := (n+9)/10
  let F := V.powerset.filter (fun T => T.card ≤ r)
  have weighted : F.card * 8^(n-r) ≤ 9^n := by
    calc
      _ = ∑ _T ∈ F, 8^(n-r) := by simp
      _ ≤ ∑ T ∈ F, 8^(n-T.card) := by
        refine sum_le_sum fun T hT => Nat.pow_le_pow_right (by decide) ?_
        have := (mem_filter.mp hT).2
        omega
      _ ≤ ∑ T ∈ V.powerset, 8^(n-T.card) := sum_le_sum_of_subset (filter_subset _ _)
      _ = 9^n := by
        rw [sum_powerset_apply_card (fun i => 8^(n-i)),hn]
        simpa [Nat.mul_comm] using (add_pow (1:ℕ) 8 n).symm
  change F.card < _
  by_contra! big
  have e : 127*n ≤ (m-1)*40+3*(n-r)*40 := by dsimp [r]; omega
  have upper : (9^n)^40 < 2^(127*n) := by
    rw [← pow_mul, Nat.mul_comm n 40, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 9^40 < 2^127) (by omega)
  have contradiction := (Nat.pow_le_pow_left weighted 40).trans_lt upper
  have lower : 2^((m-1)*40+3*(n-r)*40) ≤ (F.card*8^(n-r))^40 := by
    rw [pow_add, pow_mul, pow_mul, mul_pow, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big 40)
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) e)) (lower.trans_lt contradiction)

/-- A local density assumption turns each long constraint into a short one. -/
theorem color_local {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n m : ℕ} (hn : Fintype.card V = n) (hm : n+1=2*m)
    (large : 128 ≤ n) (dense : ∀ T : Finset V, T.card = (n+9)/10 →
      m ≤ (inducedEdges G T).card) :
    ∃ c : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f := by
  classical
  let r := (n+9)/10
  let small := (univ : Finset V).powerset.filter (fun T => T.card ≤ r)
  let witnesses := small.filter (fun T => m ≤ (inducedEdges G T).card)
  let F := witnesses.image (inducedEdges G)
  have few : F.card < 2^(m-1) := by
    exact card_image_le.trans_lt ((card_filter_le _ _).trans_lt
      (small_subsets univ (by simpa using hn) hm large))
  have size (T : Finset (Sym2 V)) (hT : T ∈ F) : T ⊆ G.edgeFinset ∧ m ≤ T.card := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hT
    exact ⟨filter_subset _ _,(mem_filter.mp hu).2⟩
  obtain ⟨c,hc⟩ := color_family G.edgeFinset F (by omega) size few
  refine ⟨c,fun S hS => ?_⟩
  obtain ⟨T,sub,smallT,edgesT⟩ : ∃ T ⊆ S, T.card ≤ r ∧ m ≤ (inducedEdges G T).card := by
    by_cases h : S.card ≤ r
    · exact ⟨S,Subset.rfl,h,hS⟩
    obtain ⟨T,sub,hT⟩ := exists_subset_card_eq (le_of_not_ge h)
    exact ⟨T,sub,hT.le,dense T hT⟩
  have mem : inducedEdges G T ∈ F := mem_image_of_mem _ (mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),smallT⟩,edgesT⟩)
  have monotone : inducedEdges G T ⊆ inducedEdges G S := by
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h₁,fun v hv => sub (h₂ v hv)⟩
  obtain ⟨a,ha,b,hb,hab⟩ := hc _ mem
  exact ⟨a,monotone ha,b,monotone hb,hab⟩

/-- The ordinary Turán bound applied to a complement. -/
theorem independent_edge_bound {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {a : ℕ} (ha : 0 < a)
    (free : Kᶜ.CliqueFree (a+1)) :
    (Fintype.card V)^2 ≤ a*(Fintype.card V + 2*K.edgeFinset.card) := by
  classical
  let s := Fintype.card V
  have extremal : Kᶜ.edgeFinset.card ≤ (turanGraph s a).edgeFinset.card := by
    rw [card_edgeFinset_turanGraph]
    exact free.card_edgeFinset_le
  have turan := (Nat.mul_le_mul_left (2*a) extremal).trans mul_card_edgeFinset_turanGraph_le
  have edges : K.edgeFinset.card + Kᶜ.edgeFinset.card = s.choose 2 := by
    rw [← card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
      ← edgeFinset_sup, edgeFinset_inj.mpr (sup_compl_eq_top : K ⊔ Kᶜ = ⊤),
      card_edgeFinset_top_eq_card_choose_two]
  have all : s.choose 2 * 2 = s*(s-1) := by
    rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self s)]
  change s^2 ≤ a*(s+2*K.edgeFinset.card)
  have ha' : a-1+1=a := by omega
  by_cases ns : s=0
  · simp [ns]
  have sn : s-1+1=s := by omega
  nlinarith [congrArg (fun t : ℕ => a * (t*2)) edges,
    congrArg (fun t : ℕ => a*t) all, congrArg (fun t : ℕ => a*s*t) sn,
    congrArg (fun t : ℕ => t*s^2) ha']

/-- Every short set in a graph of small independence number already carries many edges. -/
theorem local_of_independence {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n m : ℕ} (hm : n+1=2*m) (small : 128*G.indepNum ≤ n)
    (large : 128 ≤ n) (T : Finset V) (hT : T.card = (n+9)/10) :
    m ≤ (inducedEdges G T).card := by
  classical
  let K := G.induce (T : Set V)
  let a := G.indepNum
  let r := T.card
  have rel : Kᶜ = Gᶜ.induce (T : Set V) := by
    ext x y
    change (x ≠ y ∧ ¬ G.Adj x.val y.val) ↔ (x.val ≠ y.val ∧ ¬ G.Adj x.val y.val)
    exact and_congr_left (fun _ => not_congr Subtype.ext_iff)
  have free : Kᶜ.CliqueFree (a+1) := by
    rw [rel,cliqueFree_induce_iff]
    apply CliqueFree.cliqueFreeOn
    intro U hU
    have ub := ((isClique_compl G).mp hU.isClique).card_le_indepNum
    have eq := hU.card_eq
    change U.card ≤ a at ub
    omega
  have aPos : 0 < a := by
    have tp : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := tp
    have single : G.IsIndepSet (↑({v}:Finset V)) := by
      rw [←isClique_compl]
      simp
    have lim := single.card_le_indepNum
    simp only [card_singleton] at lim
    exact lim
  have lc := independent_edge_bound K aPos free
  have ct : Fintype.card (T : Set V) = r := Fintype.card_coe _
  have eq : (inducedEdges G T).card = K.edgeFinset.card := by
    convert G.card_filter_edgeFinset_toFinset_subset T using 2
    ext e
    simp [inducedEdges,Finset.subset_iff,Sym2.mem_toFinset]
  rw [ct,←eq] at lc
  by_contra! scarce
  have nr : n ≤ 10*r := by dsimp [r]; omega
  have pos : 0 < r := by dsimp [r]; omega
  have val : r+2*(inducedEdges G T).card ≤ 11*r := by omega
  have sub : 128*r^2 ≤ (10*r)*(11*r) := calc
    _ ≤ 128*(a*(r+2*(inducedEdges G T).card)) := Nat.mul_le_mul_left _ lc
    _ = (128*a)*(r+2*(inducedEdges G T).card) := (Nat.mul_assoc ..).symm
    _ ≤ (10*r)*(11*r) := Nat.mul_le_mul (small.trans nr) val
  nlinarith [Nat.mul_pos pos pos]

/-- The finite initial range has at most 127 vertices. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → 2*m-1 < 128 →
    ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    4*(m-1) < G.edgeFinset.card →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
      m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

/-- The remaining large graphs must have both a large independent set and a sparse short witness. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → 128 ≤ 2*m-1 →
    ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
    4*(m-1) < G.edgeFinset.card → 2*m-1 < 128*G.indepNum →
    (∃ T : Finset (Fin (2*m-1)), T.card = (2*m-1+9)/10 ∧ (inducedEdges G T).card < m) →
    ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
      m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

theorem main : H1 → H2 → OMA.R_mo_330734_R2.H2 := by
  intro initial remainder m hm G _ budget
  by_cases large : 128 ≤ 2*m-1
  · by_cases localDense : ∀ T : Finset (Fin (2*m-1)), T.card = (2*m-1+9)/10 →
        m ≤ (inducedEdges G T).card
    · exact color_local G (Fintype.card_fin _) (by omega) large localDense
    · push Not at localDense
      obtain ⟨T,sz,poor⟩ := localDense
      apply remainder m hm large G budget _ ⟨T,sz,poor⟩
      by_contra! small
      exact (not_le_of_gt poor) (local_of_independence G (by omega) small large T sz)
  · exact initial m hm (by omega) G budget

end OMA.R_mo_330734_R2_H2_R1
