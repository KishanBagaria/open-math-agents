import Projection
namespace OMA.PrimePatternProjection
open OMA.S_oeis_a023189

abbrev Projects (n : ℕ) (p q : Finset ℕ) : Prop :=
  ∃ d : Fin 13, d.val+(2*n-1) ≤ 13 ∧
  ∀ i : Fin 13, i.val < 2*n-1 → (d.val+i.val ∈ q ↔ i.val ∈ p)

abbrev CoversEarlier (S : Finset (Finset ℕ)) : Prop :=
  ∀ n : Fin 7, 1 ≤ n.val → ∀ p ∈ table n.val, ∃ q ∈ S, Projects n.val p q

def optimalFamilies : Finset (Finset (Finset ℕ)) :=
  {{{0,2,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,2,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,2,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,2,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,10,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,10,12},{0,4,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}},
   {{0,10,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,2,6,8,12}},
   {{0,10,12},{0,8,12},{0,2,8,12},{0,4,10,12},{0,4,6,10,12}}}

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4000000 in
theorem five_necessary_and_sufficient (S : Finset (Finset ℕ)) (sub : S ⊆ table 7)
    (small : S.card ≤ 5) : CoversEarlier S ↔ S ∈ optimalFamilies := by
  constructor
  · intro cover
    let G0 : Finset (Finset ℕ) := {{0,2,12},{0,10,12}}
    have take0 : ∀ q ∈ table 7, Projects 6 {0,10} q → q ∈ G0 := by decide
    obtain ⟨q0,hs0,hp0⟩ := cover (⟨6,by decide⟩ : Fin 7) (by decide) {0,10} (by decide)
    have hg0 := take0 q0 (sub hs0) hp0
    let G1 : Finset (Finset ℕ) := {{0,4,12},{0,8,12}}
    have take1 : ∀ q ∈ table 7, Projects 5 {0,8} q → q ∈ G1 := by decide
    obtain ⟨q1,hs1,hp1⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,8} (by decide)
    have hg1 := take1 q1 (sub hs1) hp1
    let G2 : Finset (Finset ℕ) := {{0,2,8,12},{0,4,6,12}}
    have take2 : ∀ q ∈ table 7, Projects 5 {0,2,8} q → q ∈ G2 := by decide
    obtain ⟨q2,hs2,hp2⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,2,8} (by decide)
    have hg2 := take2 q2 (sub hs2) hp2
    let G3 : Finset (Finset ℕ) := {{0,4,10,12},{0,6,8,12}}
    have take3 : ∀ q ∈ table 7, Projects 5 {0,6,8} q → q ∈ G3 := by decide
    obtain ⟨q3,hs3,hp3⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,6,8} (by decide)
    have hg3 := take3 q3 (sub hs3) hp3
    let G4 : Finset (Finset ℕ) := {{0,2,6,8,12},{0,4,6,10,12}}
    have take4 : ∀ q ∈ table 7, Projects 5 {0,2,6,8} q → q ∈ G4 := by decide
    obtain ⟨q4,hs4,hp4⟩ := cover (⟨5,by decide⟩ : Fin 7) (by decide) {0,2,6,8} (by decide)
    have hg4 := take4 q4 (sub hs4) hp4
    have cert : ∀ x0 ∈ G0, ∀ x1 ∈ G1, ∀ x2 ∈ G2, ∀ x3 ∈ G3, ∀ x4 ∈ G4, 
      ({x0,x1,x2,x3,x4} : Finset (Finset ℕ)).card = 5 ∧
      (CoversEarlier {x0,x1,x2,x3,x4} ↔ {x0,x1,x2,x3,x4} ∈ optimalFamilies) := by
      simp only [G0,G1,G2,G3,G4, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
      repeat' apply And.intro
      all_goals decide
    have hc := cert q0 hg0 q1 hg1 q2 hg2 q3 hg3 q4 hg4
    have incl : ({q0,q1,q2,q3,q4} : Finset (Finset ℕ)) ⊆ S := by
      simp [Finset.insert_subset_iff, hs0, hs1, hs2, hs3, hs4]
    have he := Finset.eq_of_subset_of_card_le incl (by omega : S.card ≤ ({q0,q1,q2,q3,q4} : Finset (Finset ℕ)).card)
    rw [← he] at cover ⊢
    exact hc.2.mp cover
  · intro h
    have checked : ∀ T ∈ optimalFamilies, CoversEarlier T := by decide
    exact checked S h

set_option maxRecDepth 4096 in
theorem eight_optimal_families : optimalFamilies.card = 8 ∧ ∀ T ∈ optimalFamilies, T.card = 5 := by
  decide

theorem minimum_cover_size (S : Finset (Finset ℕ)) (sub : S ⊆ table 7) (cover : CoversEarlier S) :
    5 ≤ S.card := by
  by_contra! tooFew
  have hit := (five_necessary_and_sufficient S sub (by omega)).mp cover
  have he := eight_optimal_families.2 S hit
  omega

end OMA.PrimePatternProjection
