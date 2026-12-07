import OMAReductions.R_oeis_a023189_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
The small-window portion of Schoenfield's table in OEIS A023189 is equivalent to
both orientations of prime triplets (A022004 and A022005) and the case 6 of
Polignac's conjecture. A single fixed six-offset constellation drawn from the
prime septuplet A022009 suffices for all three residual hypotheses. The two
optimal witnesses are the previously tabulated gap strings A078952 and A078961;
their congruences are recorded there by Amiram Eldar (February 2025).
-/

namespace OMA.R_oeis_a023189_R1_H2_R1

open OMA.S_oeis_a023189

def H1 : Prop := ∀ B : ℕ, ∃ a, B < a ∧ a.Prime ∧ (a+2).Prime ∧ (a+6).Prime

def H2 : Prop := ∀ B : ℕ, ∃ a, B < a ∧ a.Prime ∧ (a+4).Prime ∧ (a+6).Prime

def H3 : Prop := ∀ B : ℕ, ∃ a, B < a ∧ a.Prime ∧ (a+6).Prime ∧
  ∀ b, a < b → b < a+6 → ¬ b.Prime

theorem not_zero_mod {a d : ℕ} (ha : a.Prime) (hd : 1 < d) (hda : d < a) :
    a % d ≠ 0 := by
  intro h
  have hc := ha.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem left_flags (a : ℕ) (ha : 5 < a) (p0 : a.Prime) (p2 : (a+2).Prime) (p6 : (a+6).Prime) :
    ∀ i < 7, (a+i).Prime ↔ i ∈ ({0,2,6} : Finset ℕ) := by
  have odd := not_zero_mod p0 (by decide : 1 < 2) (by omega)
  have r0 := not_zero_mod p0 (by decide : 1 < 3) (by omega)
  have r2 := not_zero_mod p2 (by decide : 1 < 3) (by omega)
  have n1 : ¬(a+1).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  have n3 : ¬(a+3).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  have n4 : ¬(a+4).Prime := fun h => (not_zero_mod h (by decide : 1 < 3) (by omega)) (by omega)
  have n5 : ¬(a+5).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  intro i hi
  interval_cases i <;> simp [p0, n1, p2, n3, n4, n5, p6]

private theorem right_flags (a : ℕ) (ha : 5 < a) (p0 : a.Prime) (p4 : (a+4).Prime) (p6 : (a+6).Prime) :
    ∀ i < 7, (a+i).Prime ↔ i ∈ ({0,4,6} : Finset ℕ) := by
  have odd := not_zero_mod p0 (by decide : 1 < 2) (by omega)
  have r0 := not_zero_mod p0 (by decide : 1 < 3) (by omega)
  have r4 := not_zero_mod p4 (by decide : 1 < 3) (by omega)
  have n1 : ¬(a+1).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  have n2 : ¬(a+2).Prime := fun h => (not_zero_mod h (by decide : 1 < 3) (by omega)) (by omega)
  have n3 : ¬(a+3).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  have n5 : ¬(a+5).Prime := fun h => (not_zero_mod h (by decide : 1 < 2) (by omega)) (by omega)
  intro i hi
  interval_cases i <;> simp [p0, n1, n2, n3, p4, n5, p6]

private theorem gap_flags (a : ℕ) (p0 : a.Prime) (p6 : (a+6).Prime)
    (none : ∀ b, a < b → b < a+6 → ¬ b.Prime) :
    ∀ i < 7, (a+i).Prime ↔ i ∈ ({0,6} : Finset ℕ) := by
  intro i hi
  by_cases h : i = 0 ∨ i = 6
  · rcases h with rfl | rfl <;> simp [p0, p6]
  · have hm := none (a+i) (by omega) (by omega)
    simp_all

private theorem from_translates (w : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range w) (h0 : 0 ∈ s) (he : w-1 ∈ s)
    (hw : ∀ B : ℕ, ∃ a, B < a ∧ 2 ≤ a ∧ ∀ i < w, (a+i).Prime ↔ i ∈ s) :
    recurring w s := by
  refine ⟨hs, h0, he, Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨a,hB,ha,hi⟩ := hw B
  exact ⟨a, ⟨ha,hi⟩, hB⟩

/-- The finite wheel test of the parent desk's note 1009608, specialized to
the three widths here. -/
private theorem only_table (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 4) (s : Finset ℕ)
    (h : recurring (2*n-1) s) : s ∈ table n := by
  obtain ⟨hs,hzero,hend,hinf⟩ := h
  obtain ⟨a,ha,ha'⟩ := Set.infinite_iff_exists_gt.mp hinf 30
  let wheel := fun (w : ℕ) => (Finset.range 30).biUnion fun r =>
    (((Finset.range w).filter fun i => (r+i).Coprime 30).powerset).filter
      fun t => 0 ∈ t ∧ w-1 ∈ t
  have ht : wheel (2*n-1) = table n := by interval_cases n <;> decide
  rw [← ht]
  apply Finset.mem_biUnion.mpr
  refine ⟨a%30, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hzero,hend⟩⟩
  intro i hi
  have hr := hs hi
  have hp := (ha.2 i (Finset.mem_range.mp hr)).mpr hi
  apply Finset.mem_filter.mpr ⟨hr,?_⟩
  have hcop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 30) (by omega : 30 < a+i))
  have he : a%30+i ≡ a+i [MOD 30] := (Nat.mod_modEq _ _).add_right _
  exact he.gcd_eq.trans hcop

private theorem twins (h1 : H1) : recurring 3 {0,2} := by
  apply from_translates _ _ (by decide) (by decide) (by decide)
  intro B
  obtain ⟨a,hB,p0,pm,p6⟩ := h1 (B+6)
  have hf := left_flags a (by omega) p0 pm p6
  refine ⟨a, by omega, by omega, ?_⟩
  intro i hi
  rw [hf i (by omega)]
  interval_cases i <;> decide

private theorem cousins (h2 : H2) : recurring 5 {0,4} := by
  apply from_translates _ _ (by decide) (by decide) (by decide)
  intro B
  obtain ⟨a,hB,p0,pm,p6⟩ := h2 (B+6)
  have hf := right_flags a (by omega) p0 pm p6
  refine ⟨a, by omega, by omega, ?_⟩
  intro i hi
  rw [hf i (by omega)]
  interval_cases i <;> decide

private theorem triplet_left (h1 : H1) : recurring 7 {0,2,6} := by
  apply from_translates _ _ (by decide) (by decide) (by decide)
  intro B
  obtain ⟨a,hB,p0,pm,p6⟩ := h1 (B+6)
  have hf := left_flags a (by omega) p0 pm p6
  exact ⟨a, by omega, by omega, hf⟩

private theorem triplet_right (h2 : H2) : recurring 7 {0,4,6} := by
  apply from_translates _ _ (by decide) (by decide) (by decide)
  intro B
  obtain ⟨a,hB,p0,pm,p6⟩ := h2 (B+6)
  have hf := right_flags a (by omega) p0 pm p6
  exact ⟨a, by omega, by omega, hf⟩

private theorem gap (h3 : H3) : recurring 7 {0,6} := by
  apply from_translates _ _ (by decide) (by decide) (by decide)
  intro B
  obtain ⟨a,hB,p0,p6,hn⟩ := h3 (B+6)
  exact ⟨a, by omega, by omega, gap_flags a p0 p6 hn⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a023189_R1.H2 := by
  intro h1 h2 h3 n hl hu s
  refine ⟨only_table n hl hu s, ?_⟩
  interval_cases n
  · simp only [table, Finset.mem_singleton]
    rintro rfl
    exact twins h1
  · simp only [table, Finset.mem_singleton]
    rintro rfl
    exact cousins h2
  · simp only [table, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact gap h3
    · exact triplet_left h1
    · exact triplet_right h2

theorem exact_characterization : OMA.R_oeis_a023189_R1.H2 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨?_, fun ⟨h1,h2,h3⟩ => main h1 h2 h3⟩
  intro h
  have e0 : recurring 7 {0,2,6} := (h 4 (by decide) (by decide) _).mpr (by decide)
  have e1 : recurring 7 {0,4,6} := (h 4 (by decide) (by decide) _).mpr (by decide)
  have e2 : recurring 7 {0,6} := (h 4 (by decide) (by decide) _).mpr (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro B
    obtain ⟨a,⟨_,ha⟩,hB⟩ := Set.infinite_iff_exists_gt.mp e0.2.2.2 B
    refine ⟨a,hB,by simpa using (ha 0 (by decide)).mpr (by decide),(ha 2 (by decide)).mpr (by decide),(ha 6 (by decide)).mpr (by decide)⟩
  · intro B
    obtain ⟨a,⟨_,ha⟩,hB⟩ := Set.infinite_iff_exists_gt.mp e1.2.2.2 B
    refine ⟨a,hB,by simpa using (ha 0 (by decide)).mpr (by decide),(ha 4 (by decide)).mpr (by decide),(ha 6 (by decide)).mpr (by decide)⟩
  · intro B
    obtain ⟨a,⟨_,ha⟩,hB⟩ := Set.infinite_iff_exists_gt.mp e2.2.2.2 B
    refine ⟨a,hB,by simpa using (ha 0 (by decide)).mpr (by decide),(ha 6 (by decide)).mpr (by decide),?_⟩
    intro b hl hu hp
    have hi : b-a < 7 := by omega
    have he : a+(b-a)=b := by omega
    have hm := (ha (b-a) hi).mp (he.symm ▸ hp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega


/-- The first six offsets of OEIS A022009 force every entry of the small-window
table. The last two interior candidates of the six-gap are killed by 5 and 3. -/
theorem of_six_offsets
    (h : ∀ B : ℕ, ∃ a, B < a ∧ a.Prime ∧ (a+2).Prime ∧ (a+6).Prime ∧
      (a+8).Prime ∧ (a+12).Prime ∧ (a+18).Prime) : OMA.R_oeis_a023189_R1.H2 := by
  apply main
  · intro B
    obtain ⟨a,ha,p0,p2,p6,_⟩ := h B
    exact ⟨a,ha,p0,p2,p6⟩
  · intro B
    obtain ⟨a,ha,_,p2,p6,p8,_⟩ := h B
    exact ⟨a+2,by omega,p2,by simpa [Nat.add_assoc] using p6,
      by simpa [Nat.add_assoc] using p8⟩
  · intro B
    obtain ⟨a,ha,p0,p2,p6,p8,p12,p18⟩ := h (B+5)
    have odd := not_zero_mod p0 (by decide : 1 < 2) (by omega)
    have r3_0 := not_zero_mod p0 (by decide : 1 < 3) (by omega)
    have r3_2 := not_zero_mod p2 (by decide : 1 < 3) (by omega)
    have r5_0 := not_zero_mod p0 (by decide : 1 < 5) (by omega)
    have r5_2 := not_zero_mod p2 (by decide : 1 < 5) (by omega)
    have r5_6 := not_zero_mod p6 (by decide : 1 < 5) (by omega)
    have r5_8 := not_zero_mod p8 (by decide : 1 < 5) (by omega)
    refine ⟨a+12,by omega,p12,by simpa [Nat.add_assoc] using p18,?_⟩
    intro b bl bu pb
    have h2 := not_zero_mod pb (by decide : 1 < 2) (by omega)
    have h3 := not_zero_mod pb (by decide : 1 < 3) (by omega)
    have h5 := not_zero_mod pb (by decide : 1 < 5) (by omega)
    have ea : a % 3 = 2 := by omega
    have eb : a % 5 = 1 := by
      have bound := Nat.mod_lt a (by decide : 0 < 5)
      interval_cases hr : a%5 <;> simp_all [Nat.add_mod]
    have ec : b = a+14 ∨ b = a+16 := by omega
    rcases ec with rfl | rfl <;> omega

/-- A simultaneous five-prime test on one residue block of length 16 suffices. -/
theorem of_five_forms
    (h : ∀ B : ℕ, ∃ t, B < t ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧
      (30*t+19).Prime ∧ (30*t+23).Prime ∧ (30*t+29).Prime) :
    OMA.R_oeis_a023189_R1.H2 := by
  apply main
  · intro B
    obtain ⟨t,ht,_,p17,p19,p23,_⟩ := h B
    exact ⟨30*t+17,by omega,p17,by simpa [Nat.add_assoc] using p19,
      by simpa [Nat.add_assoc] using p23⟩
  · intro B
    obtain ⟨t,ht,p13,p17,p19,_⟩ := h B
    exact ⟨30*t+13,by omega,p13,by simpa [Nat.add_assoc] using p17,
      by simpa [Nat.add_assoc] using p19⟩
  · intro B
    obtain ⟨t,ht,_,_,_,p23,p29⟩ := h B
    refine ⟨30*t+23,by omega,p23,by simpa [Nat.add_assoc] using p29,?_⟩
    intro b hl hu pb
    have h2 := not_zero_mod pb (by decide : 1 < 2) (by omega)
    have h3 := not_zero_mod pb (by decide : 1 < 3) (by omega)
    have h5 := not_zero_mod pb (by decide : 1 < 5) (by omega)
    have he : b = 30*t+25 ∨ b = 30*t+27 := by omega
    rcases he with rfl | rfl
    · simp [Nat.add_mod, Nat.mul_mod] at h5
    · simp [Nat.add_mod, Nat.mul_mod] at h3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every optimal interval has one of two reflected five-prime shapes. -/
theorem equality_cases (n l r g : ℕ)
    (hl : l+6 ≤ 16) (hr : r+6 ≤ 16) (hg : g+6 ≤ 16)
    (hp : ∀ i ∈ [l,l+2,l+6,r,r+4,r+6,g,g+6], (n+i).Prime)
    (hgap : ∀ i, g < i → i < g+6 → ¬(n+i).Prime) :
    (l = 4 ∧ r = 0 ∧ g = 10 ∧ (n%30 = 7 ∨ n%30 = 13)) ∨
    (l = 10 ∧ r = 6 ∧ g = 0 ∧ (n%30 = 1 ∨ n%30 = 7)) := by
  let L : Fin 11 := ⟨l, by omega⟩
  let R : Fin 11 := ⟨r, by omega⟩
  let G : Fin 11 := ⟨g, by omega⟩
  by_cases hn : 5 < n
  swap
  · let N : Fin 6 := ⟨n, by omega⟩
    have low : ∀ z : Fin 6, ∀ a : Fin 11, ¬((z.val+a.val).Prime ∧
        (z.val+(a.val+6)).Prime ∧ ∀ k : Fin 5, ¬(z.val+(a.val+k.val+1)).Prime) := by decide
    exfalso
    apply low N G
    refine ⟨hp g (by simp),hp (g+6) (by simp),?_⟩
    intro k
    exact hgap (g+k.val+1) (by omega) (by omega)
  let Z : Fin 30 := ⟨n%30, Nat.mod_lt _ (by decide)⟩
  have cert : ∀ z : Fin 30, ∀ x y a : Fin 11,
      ([x.val,x.val+2,x.val+6,y.val,y.val+4,y.val+6,a.val,a.val+6].all
        (fun i => decide ((z.val+i).Coprime 30 ∧ ¬(a.val < i ∧ i < a.val+6)))) = true →
      (x.val = 4 ∧ y.val = 0 ∧ a.val = 10 ∧ (z.val = 7 ∨ z.val = 13)) ∨
      (x.val = 10 ∧ y.val = 6 ∧ a.val = 0 ∧ (z.val = 1 ∨ z.val = 7)) := by
    decide
  have hall : ([l,l+2,l+6,r,r+4,r+6,g,g+6].all
    fun i => decide ((n%30+i).Coprime 30 ∧ ¬(g < i ∧ i < g+6))) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    simp only [decide_eq_true_eq]
    have p := hp i hi
    have cop : (n+i).Coprime 30 := by
      apply p.coprime_iff_not_dvd.mpr
      intro hd
      change n+i ∣ 2*(3*5) at hd
      rcases p.dvd_mul.mp hd with h2 | h15
      · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < n+i)) h2
      · rcases p.dvd_mul.mp h15 with h3 | h5
        · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < n+i)) h3
        · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < n+i)) h5
    have he : n%30+i ≡ n+i [MOD 30] := (Nat.mod_modEq _ _).add_right _
    exact ⟨he.gcd_eq.trans cop, fun ⟨h1,h2⟩ => hgap i h1 h2 p⟩
  exact cert Z L R G hall

/-- Minimal diameter of a single interval witnessing the three prime-pattern
conditions. The variables l, r, g are the
three starting offsets. The gap condition is required only on its interior. -/
theorem minimum_diameter (n l r g width : ℕ)
    (hl : l+6 ≤ width) (hr : r+6 ≤ width) (hg : g+6 ≤ width)
    (hp : ∀ i ∈ [l,l+2,l+6,r,r+4,r+6,g,g+6], (n+i).Prime)
    (hgap : ∀ i, g < i → i < g+6 → ¬(n+i).Prime) : 16 ≤ width := by
  by_contra! ht
  rcases equality_cases n l r g (by omega) (by omega) (by omega) hp hgap with h | h <;> omega

set_option maxHeartbeats 400000 in
/-- Five distinct positive positions are needed, even before congruence
restrictions, because the interval between the endpoints of the six-gap is empty. -/
theorem minimum_positive_positions (l r g : ℕ)
    (h : ∀ i ∈ [l,l+2,l+6,r,r+4,r+6], ¬(g < i ∧ i < g+6)) :
    5 ≤ ({l,l+2,l+6,r,r+4,r+6,g,g+6} : Finset ℕ).card := by
  have h0 := h l (by simp)
  have h1 := h (l+2) (by simp)
  have h2 := h (l+6) (by simp)
  have h3 := h r (by simp)
  have h4 := h (r+4) (by simp)
  have h5 := h (r+6) (by simp)
  simp only [Finset.card_insert_eq_ite, Finset.card_singleton,
    Finset.mem_insert, Finset.mem_singleton]
  repeat' first | omega | split

set_option maxRecDepth 4096 in
theorem diameter_sixteen_attained :
    (∀ i ∈ [4,6,10,0,4,6,10,16], (223+i).Prime) ∧
    (∀ i : Fin 17, 10 < i.val → i.val < 16 → ¬(223+i.val).Prime) ∧
    ({4,6,10,0,4,6,10,16} : Finset ℕ).card = 5 := by
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide

end OMA.R_oeis_a023189_R1_H2_R1
