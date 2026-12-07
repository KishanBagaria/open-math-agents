import Exponential

namespace OMA.WordOverlap.GrowingExamples
open OMA.S_mo_250290 OMA.WordOverlap.Examples

def grow (d i : ℕ) := if i = 4 then [4,4] else rule d true i
def system (d : ℕ) := List.ofFn (fun i : Fin (7+2*d) => grow d i.val)
def guards (n : ℕ) := List.replicate (2^n) 4

theorem entry {d i : ℕ} (hi : i<7+2*d) : (system d)[i]?.getD [] = grow d i := by
  simp [system,hi]

theorem same {d : ℕ} (w : List ℕ) (h : 4 ∉ w) :
    substitute (system d) w = substitute (rules d true) w := by
  apply List.flatMap_congr
  intro a ha
  have ne : a ≠ 4 := fun e => h (e ▸ ha)
  by_cases small : a < 7+2*d
  · rw [entry small,rule_entry true small]
    simp [grow,ne]
  · simp [system,rules,small]

theorem frame_guard_free (d s j : ℕ) (hs : s≤1) : 4 ∉ framed d s j := by
  have h := (stage_range d s j hs).1
  simp [framed,block,List.mem_replicate,show 4 ≠ stage d s j by omega]

theorem guards_step (d j : ℕ) : substitute (system d) (guards j) = guards (j+1) := by
  unfold substitute guards
  rw [pow_succ]
  apply double_copies
  rw [entry (d:=d) (i:=4) (by omega)]
  simp [grow]

theorem orbit (d n : ℕ) :
    (substitute (system d))^[n+1] [0] = framed d 0 n ++ guards n ∧
    (substitute (system d))^[n+1] [1] = guards n ++ framed d 1 n := by
  induction n with
  | zero =>
    simp [substitute,framed,block,guards,entry (d:=d) (i:=0) (by omega),
      entry (d:=d) (i:=1) (by omega),grow,rule,pad]
  | succ n ih =>
    simp only [Function.iterate_succ_apply' (n:=n+1),ih.1,ih.2]
    have dist (a b : List ℕ) : substitute (system d) (a++b) =
        substitute (system d) a ++ substitute (system d) b := List.flatMap_append
    simp only [dist,guards_step,same _ (frame_guard_free d 0 n (by decide)),
      same _ (frame_guard_free d 1 n (by decide)),frame_step _ _ _ _ (by decide : 0≤1),
      frame_step _ _ _ _ (by decide : 1≤1),and_self]

private theorem trim_left {u v : List ℕ} (n : ℕ) (h : (2::u).IsSuffix (List.replicate n 4 ++ v)) :
    (2::u).IsSuffix v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    obtain ⟨p,e⟩ := h
    cases p with
    | nil => simp [List.replicate_succ] at e
    | cons x p => exact ⟨p,(List.cons.inj e).2⟩

private theorem trim_right (u v : List ℕ) (n : ℕ) (hu : 4 ∉ u)
    (h : u.IsPrefix (v++List.replicate n 4)) : u.IsPrefix v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => simp
    | cons x u =>
      have hx := h.subset (by simp : x∈x::u)
      simp only [List.nil_append,List.mem_replicate] at hx
      exact False.elim (hu (by simp [hx.2]))
  | cons a v ih =>
    cases u with
    | nil => simp
    | cons x u =>
      have h' := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨h'.1,ih u (fun e => hu (by simp [e])) h'.2⟩

private theorem omit_seeds (d n : ℕ) :
    1 ∉ (substitute (system d))^[n] [0] ∧ 0 ∉ (substitute (system d))^[n] [1] := by
  cases n with
  | zero => simp
  | succ n =>
    rw [(orbit d n).1,(orbit d n).2]
    have h0 := (stage_range d 0 n (by decide)).1
    have h1 := (stage_range d 1 n (by decide)).1
    simp [guards,framed,block,List.mem_replicate,show 1 ≠ stage d 0 n by omega,
      show 0 ≠ stage d 1 n by omega]

theorem overlap (d m k : ℕ) (w : List ℕ) (ne : w ≠ [])
    (p : w.IsPrefix ((substitute (system d))^[m] [0]))
    (s : w.IsSuffix ((substitute (system d))^[k] [1])) :
    d<m ∧ d<k ∧ w = framed d 0 d := by
  have lw := List.length_pos_iff.mpr ne
  cases m with
  | zero =>
    change w.IsPrefix [0] at p
    have e := p.eq_of_length (by have := p.length_le; simp_all; omega)
    exact False.elim ((omit_seeds d k).2 (s.subset (e ▸ (by simp : 0 ∈ [0]))))
  | succ m =>
    cases k with
    | zero =>
      change w.IsSuffix [1] at s
      have e := s.eq_of_length (by have := s.length_le; simp_all; omega)
      exact False.elim ((omit_seeds d (m+1)).1 (p.subset (e ▸ (by simp : 1 ∈ [1]))))
    | succ k =>
      rw [(orbit d m).1] at p
      rw [(orbit d k).2] at s
      change w.IsPrefix (2::((block d 0 m++[3])++guards m)) at p
      obtain ⟨u,rfl,_⟩ := (List.prefix_cons_iff.mp p).resolve_left ne
      have ss := trim_left (2^k) s
      have free : 4 ∉ 2::u := fun h => frame_guard_free d 1 k (by decide) (ss.subset h)
      have pp := trim_right (2::u) (framed d 0 m) (2^m) free p
      apply overlap_unique d (m+1) (k+1) false (2::u) ne
      · simpa [(iterates d m false).1,pad] using pp
      · simpa [(iterates d k false).2,pad] using ss

theorem unbounded (d B : ℕ) : ∃ n : ℕ, B < ((substitute (system d))^[n] [0]).length ∧
    B < ((substitute (system d))^[n] [1]).length := by
  refine ⟨B+1,?_⟩
  rw [(orbit d B).1,(orbit d B).2]
  have h : B < 2^B := Nat.lt_two_pow_self
  simp only [List.length_append,guards,List.length_replicate]
  omega

theorem exponential_unbounded (d : ℕ) : HasOverlap (system d) ∧
    (∀ B : ℕ, ∃ n, B < ((substitute (system d))^[n] [0]).length ∧
      B < ((substitute (system d))^[n] [1]).length) ∧
    ∀ (m k : ℕ) (w : List ℕ), w ≠ [] →
      w.IsPrefix ((substitute (system d))^[m] [0]) →
      w.IsSuffix ((substitute (system d))^[k] [1]) →
      w.length = 2^d+2 ∧ d<m ∧ d<k := by
  obtain ⟨rl,valid⟩ := rules_valid d true
  obtain ⟨len,_,_⟩ := terminal_witness d true
  have bounds : ∀ v ∈ system d, ∀ x ∈ v, x < (system d).length := by
    simp only [system,List.mem_ofFn,List.length_ofFn]
    intro v ⟨i,e⟩
    subst v
    unfold grow
    split
    · simp; omega
    · have hi := (valid _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
      simpa [rules] using hi
  refine ⟨⟨by simp [system]; omega,bounds,d+1,d+1,framed d 0 d,by simp [framed],?_,?_⟩,
    unbounded d,?_⟩
  · rw [(orbit d d).1]
    exact List.prefix_append _ _
  · rw [(orbit d d).2,terminal_frame (s:=1) (le_refl d)]
    exact List.suffix_append _ _
  · intro m k w wn wp ws
    obtain ⟨hm,hk,rfl⟩ := overlap d m k w wn wp ws
    exact ⟨len,hm,hk⟩

theorem rule_size (d : ℕ) : (system d).length = 2*d+7 ∧
    ∀ v ∈ system d, 0 < v.length ∧ v.length ≤ 4 := by
  constructor
  · simp only [system,List.length_ofFn]; omega
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    unfold grow
    split
    · decide
    · have mem : rule d true i.val ∈ rules d true := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact ⟨List.length_pos_iff.mpr ((rules_valid d true).2 _ mem).1,rule_width d true _ mem⟩

end OMA.WordOverlap.GrowingExamples
