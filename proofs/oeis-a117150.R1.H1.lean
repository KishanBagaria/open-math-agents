import OMAReductions.R_oeis_a117150_R1

/-!
# Proof of reduction step `oeis-a117150.R1.H1`

We prove `OMA.R_oeis_a117150_R1.H1`: `A094077` is a bijection on `{n : ℕ | 0 < n}`.

- Odd indices (`2k + 1`, `k ≥ 1`) append `mex` of the current prefix, which is strictly
  increasing in `k` (`m_k < m_{k+1}`), positive, and fresh.
- By induction on `k`, every entry in `build (2k)` is at most `m_k + 2k`, whereas the
  next even term is `m_k + (2k + 2)`, so every even term is strictly larger than all
  earlier terms and hence fresh as well.
- Freshness of every new term yields injectivity (`InjOn`), and `k + 1 ≤ m_k` yields
  surjectivity (`SurjOn`) since `m` must belong to `build (2m - 1)` when `m ≥ 1`.
-/

namespace OMA.P_oeis_a117150_R1_H1

open OMA.S_oeis_a117150

private noncomputable def mex (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L}

private lemma mex_nonempty (L : List ℕ) : {m : ℕ | 0 < m ∧ m ∉ L}.Nonempty := by
  refine ⟨L.sum + 1, by omega, ?_⟩
  intro hmem
  have hle := List.le_sum_of_mem hmem
  omega

private lemma mex_pos (L : List ℕ) : 0 < mex L :=
  (Nat.sInf_mem (mex_nonempty L)).1

private lemma mex_not_mem (L : List ℕ) : mex L ∉ L :=
  (Nat.sInf_mem (mex_nonempty L)).2

private lemma mex_mono {L₁ L₂ : List ℕ} (hsub : ∀ x ∈ L₁, x ∈ L₂) : mex L₁ ≤ mex L₂ := by
  apply Nat.sInf_le
  exact ⟨mex_pos L₂, fun h => mex_not_mem L₂ (hsub _ h)⟩

private lemma mex_lt_of_mem {L₁ L₂ : List ℕ} (hsub : ∀ x ∈ L₁, x ∈ L₂) (hmem : mex L₁ ∈ L₂) :
    mex L₁ < mex L₂ := by
  have hle := mex_mono hsub
  have hne : mex L₁ ≠ mex L₂ := fun h => mex_not_mem L₂ (h ▸ hmem)
  omega

private lemma step_length (L : List ℕ) : (step L).length = L.length + 1 := by
  unfold step
  split_ifs <;> simp

private lemma build_length (n : ℕ) : (build n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step (build n)).length = n + 2
    rw [step_length, ih]

private lemma step_eq_append (L : List ℕ) :
    ∃ x : ℕ, step L = L ++ [x] ∧ x = (step L).getLastD 0 := by
  unfold step
  split_ifs with h
  · refine ⟨L.getLastD 0 + (L.length + 1), rfl, by simp⟩
  · refine ⟨sInf {m : ℕ | 0 < m ∧ m ∉ L}, rfl, by simp⟩

private lemma build_succ_eq_append (n : ℕ) :
    build (n + 1) = build n ++ [A094077 (n + 2)] := by
  obtain ⟨x, hx1, hx2⟩ := step_eq_append (build n)
  have hbuild : build (n + 1) = step (build n) := rfl
  have hA : A094077 (n + 2) = (build (n + 1)).getLastD 0 := rfl
  rw [hA, hbuild, ← hx2, hx1]

private lemma mem_build_of_le {m n : ℕ} (hmn : m ≤ n) :
    ∀ x ∈ build m, x ∈ build n := by
  induction hmn with
  | refl => intro x hx; exact hx
  | step h ih =>
    intro x hx
    rw [build_succ_eq_append]
    exact List.mem_append.mpr (Or.inl (ih x hx))

private lemma A094077_mem_build {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) :
    A094077 i ∈ build n := by
  have hself : A094077 i ∈ build (i - 1) := by
    cases i with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [A094077, build]
      | succ j =>
        change A094077 (j + 2) ∈ build (j + 1)
        rw [build_succ_eq_append]
        simp
  exact mem_build_of_le (by omega) _ hself

private lemma mem_build_iff_exists {n x : ℕ} (hx : x ∈ build n) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ A094077 i = x := by
  induction n with
  | zero =>
    change x ∈ [1] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨1, le_rfl, le_rfl, by simp [A094077, build]⟩
  | succ n ih =>
    rw [build_succ_eq_append, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨i, hi1, hin, hix⟩ := ih hx
      exact ⟨i, hi1, by omega, hix⟩
    · exact ⟨n + 2, by omega, le_rfl, rfl⟩

private lemma A094077_even (k : ℕ) :
    A094077 (2 * k + 2) = A094077 (2 * k + 1) + (2 * k + 2) := by
  have h1 : A094077 (2 * k + 2) = (step (build (2 * k))).getLastD 0 := rfl
  have hlen : (build (2 * k)).length = 2 * k + 1 := build_length (2 * k)
  have heven : ((build (2 * k)).length + 1) % 2 = 0 := by rw [hlen]; omega
  rw [h1]
  unfold step
  rw [if_pos heven, List.getLastD_concat, hlen]
  rfl

private lemma A094077_odd_succ (k : ℕ) :
    A094077 (2 * k + 3) = mex (build (2 * k + 1)) := by
  have h1 : A094077 (2 * k + 3) = (step (build (2 * k + 1))).getLastD 0 := rfl
  have hlen : (build (2 * k + 1)).length = 2 * k + 2 := build_length (2 * k + 1)
  have hodd : ¬ ((build (2 * k + 1)).length + 1) % 2 = 0 := by rw [hlen]; omega
  rw [h1]
  unfold step
  rw [if_neg hodd, List.getLastD_concat]
  rfl

private lemma A094077_one : A094077 1 = 1 := by simp [A094077, build]

private lemma A094077_odd_pos (k : ℕ) : 0 < A094077 (2 * k + 1) := by
  cases k with
  | zero => simp [A094077_one]
  | succ k =>
    have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [heq, A094077_odd_succ]; exact mex_pos _

private lemma A094077_odd_strictMono (k : ℕ) :
    A094077 (2 * k + 1) < A094077 (2 * (k + 1) + 1) := by
  cases k with
  | zero =>
    change A094077 1 < A094077 (2 * 0 + 3)
    have h2 : A094077 (2 * 0 + 3) = mex (build 1) := by simpa using A094077_odd_succ 0
    rw [A094077_one, h2]
    have h1 : 1 ∈ build 1 := A094077_mem_build (i := 1) (n := 1) (by omega) (by omega)
    have hpos : 0 < mex (build 1) := mex_pos _
    have hne : mex (build 1) ≠ 1 := by
      intro h
      have hnot := mex_not_mem (build 1)
      rw [h] at hnot
      exact hnot h1
    omega
  | succ k =>
    have h1 : A094077 (2 * k + 3) = mex (build (2 * k + 1)) := A094077_odd_succ k
    have h2 : A094077 (2 * (k + 1) + 3) = mex (build (2 * (k + 1) + 1)) := A094077_odd_succ (k + 1)
    change A094077 (2 * k + 3) < A094077 (2 * (k + 1) + 3)
    rw [h1, h2]
    refine mex_lt_of_mem (mem_build_of_le (by omega)) ?_
    rw [← h1]
    exact A094077_mem_build (by omega) (by omega)

private lemma A094077_odd_ge (k : ℕ) : k + 1 ≤ A094077 (2 * k + 1) := by
  induction k with
  | zero => simp [A094077_one]
  | succ k ih =>
    have hlt := A094077_odd_strictMono k
    omega

private lemma build_even_bound (k : ℕ) :
    ∀ x ∈ build (2 * k), x ≤ A094077 (2 * k + 1) + 2 * k := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ [1] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp [A094077_one]
  | succ k ih =>
    intro x hx
    have hsplit : build (2 * (k + 1)) =
        build (2 * k) ++ [A094077 (2 * k + 2)] ++ [A094077 (2 * k + 3)] := by
      change build (2 * k + 2) = _
      rw [build_succ_eq_append (2 * k + 1), build_succ_eq_append (2 * k)]
    rw [hsplit, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hx
    have hlt := A094077_odd_strictMono k
    have heq : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    rw [heq] at hlt ⊢
    rcases hx with (hx | rfl) | rfl
    · have hle := ih x hx
      omega
    · rw [A094077_even k]
      omega
    · omega

private lemma A094077_fresh (n : ℕ) : A094077 (n + 2) ∉ build n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have heq : k + k = 2 * k := by omega
    rw [heq]
    intro hmem
    have hle := build_even_bound k (A094077 (2 * k + 2)) hmem
    rw [A094077_even k] at hle
    omega
  · have heq : 2 * k + 1 + 2 = 2 * k + 3 := by omega
    rw [heq, A094077_odd_succ k]
    exact mex_not_mem _

private lemma A094077_pos {n : ℕ} (hn : 0 < n) : 0 < A094077 n := by
  have hmem : A094077 n ∈ build (n - 1) := A094077_mem_build hn (by omega)
  obtain ⟨i, hi1, _, hix⟩ := mem_build_iff_exists hmem
  clear hix
  have hpos_build : ∀ m, ∀ x ∈ build m, 0 < x := by
    intro m
    induction m with
    | zero => intro x hx; change x ∈ [1] at hx; simp at hx; omega
    | succ m ih =>
      intro x hx
      rw [build_succ_eq_append, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih x hx
      · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have heq : k + k = 2 * k := by omega
          rw [heq, A094077_even k]
          omega
        · have heq : 2 * k + 1 + 2 = 2 * k + 3 := by omega
          rw [heq, A094077_odd_succ k]
          exact mex_pos _
  exact hpos_build (n - 1) (A094077 n) hmem

end OMA.P_oeis_a117150_R1_H1

theorem OMA.solution : OMA.R_oeis_a117150_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact OMA.P_oeis_a117150_R1_H1.A094077_pos hn
  · intro i hi j hj hij
    change 0 < i at hi
    change 0 < j at hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : OMA.S_oeis_a117150.A094077 i ∈ OMA.S_oeis_a117150.build (j - 2) :=
        OMA.P_oeis_a117150_R1_H1.A094077_mem_build hi (by omega)
      have hfresh := OMA.P_oeis_a117150_R1_H1.A094077_fresh (j - 2)
      have hj_eq : j - 2 + 2 = j := by omega
      rw [hj_eq, ← hij] at hfresh
      exact hfresh hmem
    · have hmem : OMA.S_oeis_a117150.A094077 j ∈ OMA.S_oeis_a117150.build (i - 2) :=
        OMA.P_oeis_a117150_R1_H1.A094077_mem_build hj (by omega)
      have hfresh := OMA.P_oeis_a117150_R1_H1.A094077_fresh (i - 2)
      have hi_eq : i - 2 + 2 = i := by omega
      rw [hi_eq, hij] at hfresh
      exact hfresh hmem
  · intro m hm
    change 0 < m at hm
    have hmem : m ∈ OMA.S_oeis_a117150.build (2 * m - 1) := by
      by_contra hnot
      have hm_ge : m + 1 ≤ OMA.S_oeis_a117150.A094077 (2 * m + 1) :=
        OMA.P_oeis_a117150_R1_H1.A094077_odd_ge m
      have hsucc : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨k, rfl⟩ := hsucc
      have heq1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have heq2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [heq1] at hnot
      rw [heq2, OMA.P_oeis_a117150_R1_H1.A094077_odd_succ k] at hm_ge
      have hle : OMA.P_oeis_a117150_R1_H1.mex (OMA.S_oeis_a117150.build (2 * k + 1)) ≤ k + 1 :=
        Nat.sInf_le ⟨hm, hnot⟩
      omega
    obtain ⟨i, hi1, _, hix⟩ := OMA.P_oeis_a117150_R1_H1.mem_build_iff_exists hmem
    exact ⟨i, hi1, hix⟩
