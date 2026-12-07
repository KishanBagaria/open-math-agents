import OMAStatements.S_mo_301381

open OMA.S_mo_301381

namespace OMA.P_mo_301381

theorem codes_complete : ∀ (n : ℕ) (β : Type) (g : Fin n → β),
    ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ g i = g j := by
  intro n
  induction n with
  | zero =>
    intro β g
    exact ⟨Fin.elim0, by simp [partitionCodes], fun i => i.elim0⟩
  | succ n ih =>
    intro β g
    obtain ⟨c, hc, hcg⟩ := ih β (fun i => g i.castSucc)
    have key : ∀ t : Fin (n+1),
        t ∈ insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc) →
        (∀ j : Fin n, t = (c j).castSucc ↔ g (Fin.last n) = g j.castSucc) →
        ∃ c' ∈ partitionCodes (n+1), ∀ i j, c' i = c' j ↔ g i = g j := by
      intro t ht hk
      refine ⟨Fin.lastCases (motive := fun _ => Fin (n+1)) t (fun i => (c i).castSucc), ?_, ?_⟩
      · simp only [partitionCodes, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨c, hc, t, ht, rfl⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hk j'
        · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          exact ⟨fun e => ((hk i').1 e.symm).symm, fun e => ((hk i').2 e.symm).symm⟩
        · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
          exact hcg i' j'
    by_cases h : ∃ i : Fin n, g (Fin.last n) = g i.castSucc
    · obtain ⟨i0, hi0⟩ := h
      refine key (c i0).castSucc
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))) ?_
      intro j
      rw [Fin.castSucc_inj]
      exact (hcg i0 j).trans ⟨fun e => hi0.trans e, fun e => hi0.symm.trans e⟩
    · refine key (Fin.last n) (Finset.mem_insert_self _ _) ?_
      intro j
      constructor
      · intro e
        exact absurd e.symm (Fin.castSucc_lt_last _).ne
      · intro e
        exact absurd ⟨j, e⟩ h

theorem cover_sound {E : Type*} [LinearOrder E] (rows : Finset (Finset E)) :
    ∀ (t : ℕ) (U : Finset E) (K : Finset (Finset E)), K ∈ coverSearch rows t U →
      (∀ r ∈ K, r ∈ rows ∧ r.Nonempty ∧ r ⊆ U) ∧ ∀ u ∈ U, ∃! r, r ∈ K ∧ u ∈ r := by
  intro t
  induction t with
  | zero =>
    intro U K hK
    simp only [coverSearch] at hK
    split_ifs at hK with h
    · rw [Finset.mem_singleton] at hK
      subst hK
      subst h
      exact ⟨fun r hr => absurd hr (Finset.notMem_empty r),
        fun u hu => absurd hu (Finset.notMem_empty u)⟩
    · exact absurd hK (Finset.notMem_empty K)
  | succ t ih =>
    intro U K hK
    simp only [coverSearch] at hK
    split_ifs at hK with hu
    · obtain ⟨r, hrf, hKi⟩ := Finset.mem_biUnion.1 hK
      obtain ⟨hr, hmin, hrU⟩ := Finset.mem_filter.1 hrf
      obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hKi
      obtain ⟨h1, h2⟩ := ih _ _ hK'
      constructor
      · intro s hs
        rcases Finset.mem_insert.1 hs with hs | hs
        · rw [hs]
          exact ⟨hr, ⟨_, hmin⟩, hrU⟩
        · obtain ⟨a, b, c⟩ := h1 s hs
          exact ⟨a, b, c.trans Finset.sdiff_subset⟩
      · intro u hu'
        by_cases hur : u ∈ r
        · refine ⟨r, ⟨Finset.mem_insert_self _ _, hur⟩, ?_⟩
          rintro s ⟨hs, hus⟩
          rcases Finset.mem_insert.1 hs with hs | hs
          · exact hs
          · exact absurd hur (Finset.mem_sdiff.1 ((h1 s hs).2.2 hus)).2
        · obtain ⟨s, ⟨hs, hus⟩, huniq⟩ := h2 u (Finset.mem_sdiff.2 ⟨hu', hur⟩)
          refine ⟨s, ⟨Finset.mem_insert_of_mem hs, hus⟩, ?_⟩
          rintro s' ⟨hs', hus'⟩
          rcases Finset.mem_insert.1 hs' with hs' | hs'
          · rw [hs'] at hus'
            exact absurd hus' hur
          · exact huniq s' ⟨hs', hus'⟩
    · rw [Finset.mem_singleton] at hK
      subst hK
      exact ⟨fun r hr => absurd hr (Finset.notMem_empty r),
        fun u hu' => absurd ⟨u, hu'⟩ hu⟩

theorem cover_complete {E : Type*} [LinearOrder E] (rows : Finset (Finset E)) :
    ∀ (t : ℕ) (U : Finset E) (K : Finset (Finset E)), U.card ≤ t →
      (∀ r ∈ K, r ∈ rows ∧ r.Nonempty ∧ r ⊆ U) → (∀ u ∈ U, ∃! r, r ∈ K ∧ u ∈ r) →
      K ∈ coverSearch rows t U := by
  intro t
  induction t with
  | zero =>
    intro U K hc h1 h2
    have hU : U = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hc)
    subst hU
    have hK : K = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨_, ⟨x, hx⟩, hsub⟩ := h1 r hr
      exact Finset.notMem_empty x (hsub hx)
    subst hK
    simp [coverSearch]
  | succ t ih =>
    intro U K hc h1 h2
    simp only [coverSearch]
    split_ifs with hu
    · obtain ⟨r, ⟨hrK, hmr⟩, hruniq⟩ := h2 _ (U.min'_mem hu)
      obtain ⟨hrows, hrne, hrU⟩ := h1 r hrK
      refine Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2 ⟨hrows, hmr, hrU⟩,
        Finset.mem_image.2 ⟨K.erase r, ?_, Finset.insert_erase hrK⟩⟩
      apply ih
      · have hlt : (U \ r).card < U.card := Finset.card_lt_card (Finset.sdiff_ssubset hrU hrne)
        omega
      · intro s hs
        obtain ⟨hsne, hsK⟩ := Finset.mem_erase.1 hs
        obtain ⟨a, b, c⟩ := h1 s hsK
        refine ⟨a, b, fun x hx => Finset.mem_sdiff.2 ⟨c hx, fun hxr => ?_⟩⟩
        obtain ⟨r', _, huq⟩ := h2 x (c hx)
        exact hsne ((huq s ⟨hsK, hx⟩).trans (huq r ⟨hrK, hxr⟩).symm)
      · intro u hu'
        obtain ⟨huU, hur⟩ := Finset.mem_sdiff.1 hu'
        obtain ⟨s, ⟨hsK, hus⟩, huq⟩ := h2 u huU
        refine ⟨s, ⟨Finset.mem_erase.2 ⟨?_, hsK⟩, hus⟩, ?_⟩
        · intro e
          rw [e] at hus
          exact hur hus
        · rintro s' ⟨hs', hus'⟩
          exact huq s' ⟨(Finset.mem_erase.1 hs').2, hus'⟩
    · rw [Finset.mem_singleton]
      apply Finset.eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨_, ⟨x, hx⟩, hsub⟩ := h1 r hr
      exact hu ⟨x, hsub hx⟩

section
variable {A G : Type*} [LinearOrder A] [Fintype G]

theorem mem_orbitOf (act : G → A → A) (x a : A) :
    x ∈ orbitOf act a ↔ ∃ g, act g a = x := by
  unfold orbitOf
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem aux_pos (act : G → A → A) (k : ℕ) (X : Finset A) (h : X.Nonempty) :
    fastOrbitAux act (k+1) X
      = insert (X.min' h) (fastOrbitAux act k (X \ orbitOf act (X.min' h))) := by
  simp [fastOrbitAux, h]

theorem aux_neg (act : G → A → A) (k : ℕ) (X : Finset A) (h : ¬ X.Nonempty) :
    fastOrbitAux act (k+1) X = ∅ := by
  simp [fastOrbitAux, h]

theorem aux_sub (act : G → A → A) :
    ∀ (k : ℕ) (X : Finset A), fastOrbitAux act k X ⊆ X := by
  intro k
  induction k with
  | zero =>
    intro X
    simp [fastOrbitAux]
  | succ k ih =>
    intro X
    by_cases h : X.Nonempty
    · rw [aux_pos act k X h]
      intro a ha
      rcases Finset.mem_insert.1 ha with ha | ha
      · rw [ha]
        exact X.min'_mem h
      · exact (Finset.mem_sdiff.1 (ih _ ha)).1
    · rw [aux_neg act k X h]
      exact Finset.empty_subset _

theorem aux_cover (act : G → A → A) (hact : ∀ a : A, ∃ g, act g a = a) :
    ∀ (k : ℕ) (X : Finset A), X.card ≤ k →
      ∀ x ∈ X, ∃ a ∈ fastOrbitAux act k X, ∃ g, act g a = x := by
  intro k
  induction k with
  | zero =>
    intro X hc x hx
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    intro X hc x hx
    have h : X.Nonempty := ⟨x, hx⟩
    rw [aux_pos act k X h]
    by_cases hxo : x ∈ orbitOf act (X.min' h)
    · exact ⟨_, Finset.mem_insert_self _ _, (mem_orbitOf act x _).1 hxo⟩
    · have hlt : (X \ orbitOf act (X.min' h)).card < X.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_def]
        refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
        exact (Finset.mem_sdiff.1 (hsub (X.min'_mem h))).2 ((mem_orbitOf act _ _).2 (hact _))
      obtain ⟨a, ha, hxa⟩ := ih (X \ orbitOf act (X.min' h)) (by omega) x
        (Finset.mem_sdiff.2 ⟨hx, hxo⟩)
      exact ⟨a, Finset.mem_insert_of_mem ha, hxa⟩

theorem aux_sep (act : G → A → A) : ∀ (k : ℕ) (X : Finset A) (a b : A),
    a ∈ fastOrbitAux act k X → b ∈ fastOrbitAux act k X → a ≠ b →
    (¬ ∃ g, act g a = b) ∨ (¬ ∃ g, act g b = a) := by
  intro k
  induction k with
  | zero =>
    intro X a b ha
    simp [fastOrbitAux] at ha
  | succ k ih =>
    intro X a b ha hb hab
    by_cases h : X.Nonempty
    · rw [aux_pos act k X h] at ha hb
      rcases Finset.mem_insert.1 ha with ha' | ha' <;>
        rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · left
        rw [ha']
        exact fun hg => (Finset.mem_sdiff.1 (aux_sub act k _ hb')).2 ((mem_orbitOf act _ _).2 hg)
      · right
        rw [hb']
        exact fun hg => (Finset.mem_sdiff.1 (aux_sub act k _ ha')).2 ((mem_orbitOf act _ _).2 hg)
      · exact ih _ a b ha' hb' hab
    · rw [aux_neg act k X h] at ha
      exact absurd ha (Finset.notMem_empty a)

theorem reps_sub (act : G → A → A) (X : Finset A) (x : A) (hx : x ∈ fastOrbitReps act X) :
    x ∈ X := aux_sub act _ X hx

theorem reps_cover (act : G → A → A) (hact : ∀ a : A, ∃ g, act g a = a) (X : Finset A)
    (x : A) (hx : x ∈ X) : ∃ a ∈ fastOrbitReps act X, ∃ g, act g a = x :=
  aux_cover act hact _ X le_rfl x hx

theorem reps_sep (act : G → A → A) (X : Finset A) (a b : A)
    (ha : a ∈ fastOrbitReps act X) (hb : b ∈ fastOrbitReps act X) (hab : a ≠ b) :
    (¬ ∃ g, act g a = b) ∨ (¬ ∃ g, act g b = a) :=
  aux_sep act _ X a b ha hb hab

end

theorem edge_lt {n : ℕ} {e : Edge n} (he : e ∈ edges n) : e.1 < e.2 :=
  (Finset.mem_filter.1 he).2

theorem moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  unfold moveEdge
  split_ifs with h
  · apply Prod.ext <;> simp [h.le]
  · rfl

theorem moveEdge_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (he : e.1 < e.2) :
    moveEdge σ e = (min (σ e.1) (σ e.2), max (σ e.1) (σ e.2)) := if_pos he

theorem moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) (he : e.1 < e.2) :
    moveEdge σ (moveEdge τ e) = moveEdge (σ * τ) e := by
  have hne : τ e.1 ≠ τ e.2 := fun h => he.ne (τ.injective h)
  rw [moveEdge_eq τ e he, moveEdge_eq (σ * τ) e he,
    moveEdge_eq σ (min (τ e.1) (τ e.2), max (τ e.1) (τ e.2)) (min_lt_max.2 hne)]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [min_eq_left h.le, max_eq_right h.le, Equiv.Perm.mul_apply]
  · simp only [min_eq_right h.le, max_eq_left h.le, Equiv.Perm.mul_apply]
    exact Prod.ext (min_comm _ _) (max_comm _ _)

theorem moveRound_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Round n) (hr : r ⊆ edges n) :
    moveRound σ (moveRound τ r) = moveRound (σ * τ) r := by
  unfold moveRound
  rw [Finset.image_image]
  apply Finset.image_congr
  intro e he
  exact moveEdge_mul σ τ e (edge_lt (hr (Finset.mem_coe.1 he)))

theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n)
    (hK : ∀ r ∈ K, r ⊆ edges n) : relabel σ (relabel τ K) = relabel (σ * τ) K := by
  unfold relabel
  rw [Finset.image_image]
  apply Finset.image_congr
  intro r hr
  exact moveRound_mul σ τ r (hK r (Finset.mem_coe.1 hr))

theorem relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  have h1 : moveEdge (1 : Equiv.Perm (Fin n)) = id := funext moveEdge_one
  have h2 : moveRound (1 : Equiv.Perm (Fin n)) = id := by
    funext r
    show Finset.image (moveEdge 1) r = r
    rw [h1, Finset.image_id]
  show Finset.image (moveRound 1) K = K
  rw [h2, Finset.image_id]

theorem meets_pairMask {n : ℕ} (c : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask c) i j ↔ c i = c j := by
  unfold Meets pairMask edges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy i j with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨fun hh => hh.elim (fun e => by rw [e]) (fun p => p.2), fun e => Or.inr ⟨h, e⟩⟩
  · rw [h]
    exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨fun hh => hh.elim (fun e => by rw [e]) (fun p => p.2.symm),
      fun e => Or.inr ⟨h, e.symm⟩⟩

theorem pairMask_id (n : ℕ) : pairMask (id : Fin n → Fin n) = ∅ := by
  unfold pairMask edges
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact he.1.ne he.2

theorem pairMask_mem_rounds {n : ℕ} (f : Fin n → Fin n) : pairMask f ∈ rounds n := by
  obtain ⟨c, hc, hcg⟩ := codes_complete n (Fin n) f
  have h : pairMask c = pairMask f := Finset.filter_congr (fun e _ => hcg e.1 e.2)
  rw [← h]
  exact Finset.mem_image_of_mem _ hc

theorem labeled_klatsch {n : ℕ} (K : Schedule n) (hK : K ∈ labeled n) : IsKlatsch K := by
  have base : ∀ K0 : Schedule n,
      K0 ∈ @coverSearch _ (edgeOrder n) (rounds n) (edges n).card (edges n) →
      IsKlatsch K0 := by
    intro K0 h0
    obtain ⟨h1, h2⟩ := @cover_sound _ (edgeOrder n) _ _ _ K0 h0
    refine ⟨fun r hr => ?_, h2⟩
    obtain ⟨f, _, hf⟩ := Finset.mem_image.1 (h1 r hr).1
    exact ⟨f, hf⟩
  unfold labeled exactCovers at hK
  simp only [Finset.mem_union, Finset.mem_image] at hK
  rcases hK with hK | ⟨K0, h0, rfl⟩
  · exact base K hK
  · obtain ⟨h1, h2⟩ := base K0 h0
    refine ⟨fun r hr => ?_, fun e he => ?_⟩
    · rcases Finset.mem_insert.1 hr with hr | hr
      · rw [hr]
        exact ⟨id, pairMask_id n⟩
      · exact h1 r hr
    · obtain ⟨s, ⟨hs, hes⟩, uq⟩ := h2 e he
      refine ⟨s, ⟨Finset.mem_insert_of_mem hs, hes⟩, ?_⟩
      rintro s' ⟨hs', hes'⟩
      rcases Finset.mem_insert.1 hs' with hs' | hs'
      · rw [hs'] at hes'
        exact absurd hes' (Finset.notMem_empty e)
      · exact uq s' ⟨hs', hes'⟩

theorem klatsch_labeled {n : ℕ} (K : Schedule n) (hK : IsKlatsch K) : K ∈ labeled n := by
  obtain ⟨hf, hu⟩ := hK
  have hK0 : K.filter (fun r => r.Nonempty)
      ∈ @coverSearch _ (edgeOrder n) (rounds n) (edges n).card (edges n) := by
    refine @cover_complete _ (edgeOrder n) _ _ _ _ ?_ ?_ ?_
    · exact le_rfl
    · intro r hr
      obtain ⟨hrK, hne⟩ := Finset.mem_filter.1 hr
      obtain ⟨f, hfr⟩ := hf r hrK
      rw [← hfr]
      rw [← hfr] at hne
      exact ⟨pairMask_mem_rounds f, hne, Finset.filter_subset _ _⟩
    · intro u hu'
      obtain ⟨s, ⟨hs, hus⟩, uq⟩ := hu u hu'
      refine ⟨s, ⟨Finset.mem_filter.2 ⟨hs, ⟨u, hus⟩⟩, hus⟩, ?_⟩
      rintro s' ⟨hs', hus'⟩
      exact uq s' ⟨(Finset.mem_filter.1 hs').1, hus'⟩
  unfold labeled exactCovers
  simp only [Finset.mem_union, Finset.mem_image]
  by_cases h0 : (∅ : Round n) ∈ K
  · right
    refine ⟨_, hK0, ?_⟩
    ext r
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (hr | ⟨h, _⟩)
      · rw [hr]
        exact h0
      · exact h
    · intro hr
      rcases r.eq_empty_or_nonempty with hr0 | hne
      · exact Or.inl hr0
      · exact Or.inr ⟨hr, hne⟩
  · left
    have h : K.filter (fun r => r.Nonempty) = K := by
      apply Finset.filter_true_of_mem
      intro r hr
      exact Finset.nonempty_iff_ne_empty.2 (fun e => h0 (e ▸ hr))
    rw [h] at hK0
    exact hK0

theorem card_bound {n : ℕ} (K : Schedule n) (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  classical
  obtain ⟨hf, hu⟩ := hK
  have h1 : (K.filter (fun r => r.Nonempty)).card ≤ (edges n).card := by
    apply Finset.card_le_card_of_surjOn
      (fun e => if h : ∃ r, r ∈ K ∧ e ∈ r then h.choose else ∅)
    intro r hr
    obtain ⟨hrK, x, hx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
    obtain ⟨f, hfr⟩ := hf r hrK
    have hxe : x ∈ edges n := by
      rw [← hfr] at hx
      exact Finset.filter_subset _ _ hx
    have hex : ∃ r, r ∈ K ∧ x ∈ r := ⟨r, hrK, hx⟩
    refine ⟨x, Finset.mem_coe.2 hxe, ?_⟩
    show (if h : ∃ r, r ∈ K ∧ x ∈ r then h.choose else ∅) = r
    rw [dif_pos hex]
    obtain ⟨s, _, uq⟩ := hu x hxe
    exact (uq _ hex.choose_spec).trans (uq _ ⟨hrK, hx⟩).symm
  have h2 : K ⊆ insert ∅ (K.filter (fun r => r.Nonempty)) := by
    intro r hr
    rcases r.eq_empty_or_nonempty with hr0 | hne
    · rw [hr0]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hr, hne⟩)
  calc K.card ≤ (insert ∅ (K.filter (fun r => r.Nonempty))).card := Finset.card_le_card h2
    _ ≤ (K.filter (fun r => r.Nonempty)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (edges n).card + 1 := Nat.add_le_add_right h1 1

theorem good_of_klatsch {n : ℕ} (K : Schedule n) (hK : IsKlatsch K) :
    ∀ r ∈ K, r ⊆ edges n := by
  intro r hr
  obtain ⟨f, hfr⟩ := hK.1 r hr
  rw [← hfr]
  exact Finset.filter_subset _ _

abbrev schedOrder (n : ℕ) : LinearOrder (Schedule n) :=
  LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective

theorem gen_sub {n : ℕ} (R : Schedule n) (hR : R ∈ generate n) : R ∈ labeled n := by
  unfold generate at hR
  exact @reps_sub _ _ (schedOrder n) _ relabel _ R hR

theorem gen_cover {n : ℕ} (K : Schedule n) (hK : K ∈ labeled n) :
    ∃ a ∈ generate n, ∃ g, relabel g a = K := by
  unfold generate
  exact @reps_cover _ _ (schedOrder n) _ relabel (fun a => ⟨1, relabel_one a⟩) _ K hK

theorem gen_sep {n : ℕ} (a b : Schedule n) (ha : a ∈ generate n) (hb : b ∈ generate n)
    (hab : a ≠ b) : (¬ ∃ g, relabel g a = b) ∨ (¬ ∃ g, relabel g b = a) := by
  unfold generate at ha hb
  exact @reps_sep _ _ (schedOrder n) _ relabel _ a b ha hb hab

end OMA.P_mo_301381

theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro S
    obtain ⟨c, hc, hcg⟩ :=
      OMA.P_mo_301381.codes_complete n (Quotient S) (fun i => Quotient.mk S i)
    have hS : ∀ i j, c i = c j ↔ S.r i j := fun i j =>
      (hcg i j).trans ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    refine ⟨pairMask c, ⟨Finset.mem_image_of_mem _ hc,
      fun i j => (OMA.P_mo_301381.meets_pairMask c i j).trans (hS i j)⟩, ?_⟩
    rintro r ⟨hr, hrS⟩
    obtain ⟨c', hc', hcr⟩ := Finset.mem_image.1 hr
    rw [← hcr]
    rw [← hcr] at hrS
    exact Finset.filter_congr (fun e _ =>
      ((OMA.P_mo_301381.meets_pairMask c' e.1 e.2).symm.trans (hrS e.1 e.2)).trans
        (hS e.1 e.2).symm)
  · intro K hK
    exact OMA.P_mo_301381.labeled_klatsch K (OMA.P_mo_301381.gen_sub K hK)
  · intro K hK
    have hgK := OMA.P_mo_301381.good_of_klatsch K hK
    refine ⟨?_, OMA.P_mo_301381.card_bound K hK⟩
    obtain ⟨a, ha, g, hg⟩ :=
      OMA.P_mo_301381.gen_cover K (OMA.P_mo_301381.klatsch_labeled K hK)
    have hga := OMA.P_mo_301381.good_of_klatsch a
      (OMA.P_mo_301381.labeled_klatsch a (OMA.P_mo_301381.gen_sub a ha))
    have haK : relabel g⁻¹ K = a := by
      rw [← hg, OMA.P_mo_301381.relabel_mul _ _ _ hga, inv_mul_cancel,
        OMA.P_mo_301381.relabel_one]
    refine ⟨a, ⟨ha, g⁻¹, haK⟩, ?_⟩
    rintro R ⟨hR, σ, hσ⟩
    by_contra hne
    have hgR := OMA.P_mo_301381.good_of_klatsch R
      (OMA.P_mo_301381.labeled_klatsch R (OMA.P_mo_301381.gen_sub R hR))
    have h1 : relabel (σ * g) a = R := by
      rw [← OMA.P_mo_301381.relabel_mul _ _ _ hga, hg, hσ]
    have hKR : relabel σ⁻¹ R = K := by
      rw [← hσ, OMA.P_mo_301381.relabel_mul _ _ _ hgK, inv_mul_cancel,
        OMA.P_mo_301381.relabel_one]
    have h2 : relabel (g⁻¹ * σ⁻¹) R = a := by
      rw [← OMA.P_mo_301381.relabel_mul _ _ _ hgR, hKR, haK]
    rcases OMA.P_mo_301381.gen_sep a R ha hR (fun e => hne e.symm) with h | h
    · exact h ⟨_, h1⟩
    · exact h ⟨_, h2⟩
