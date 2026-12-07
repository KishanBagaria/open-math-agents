import OMAStatements.S_mo_250290
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic

namespace OMA.WordOverlap.Examples
open OMA.S_mo_250290

def stage (d side j : ℕ) := if j < d then 6+2*j+side else 6+2*d
def pad (guarded : Bool) : List ℕ := if guarded then [4] else []
def rule (d : ℕ) (g : Bool) (i : ℕ) : List ℕ :=
  if i = 0 then [2,stage d 0 0,3] ++ pad g else
  if i = 1 then pad g ++ [2,stage d 1 0,3] else
  if i < 6+2*d ∧ 6 ≤ i then [min (i+2) (6+2*d), min (i+2) (6+2*d)] else [i]
def rules (d : ℕ) (g : Bool) := List.ofFn (fun i : Fin (7+2*d) => rule d g i.val)
def block (d side j : ℕ) := List.replicate (2^(min j d)) (stage d side j)
def framed (d side j : ℕ) := 2 :: block d side j ++ [3]

theorem stage_range (d s j : ℕ) (hs : s≤1) : 6 ≤ stage d s j ∧ stage d s j < 7+2*d := by
  unfold stage
  split <;> omega

theorem rule_entry {d i : ℕ} (g : Bool) (hi : i < 7+2*d) :
    (rules d g)[i]?.getD [] = rule d g i := by
  simp [rules,hi]

theorem rule_active {d side j : ℕ} (g : Bool) (hs : side ≤ 1) (hj : j<d) :
    rule d g (stage d side j) = [stage d side (j+1),stage d side (j+1)] := by
  have h := stage_range d side j hs
  simp only [rule,stage,if_pos hj]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> congr 1 <;> simp_all [Nat.min_def] <;> (first | omega | split <;> omega)

theorem rule_done {d side j : ℕ} (g : Bool) (hj : d ≤ j) :
    rule d g (stage d side j) = [stage d side (j+1)] := by
  simp [rule,stage,show 6+2*d ≠ 1 by omega,show ¬j<d by omega,show ¬j+1<d by omega]

theorem double_copies {α β : Type} (f : α → List β) (x : α) (y : β) (n : ℕ)
    (h : f x = [y,y]) : (List.replicate n x).flatMap f = List.replicate (n*2) y := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,h,ih,Nat.succ_mul]

theorem single_copies {α β : Type} (f : α → List β) (x : α) (y : β) (n : ℕ)
    (h : f x = [y]) : (List.replicate n x).flatMap f = List.replicate n y := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,h,ih]

theorem block_step (d side j : ℕ) (g : Bool) (hs : side ≤ 1) :
    substitute (rules d g) (block d side j) = block d side (j+1) := by
  unfold block substitute
  by_cases h : j<d
  · simp only [Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (show j+1≤d by omega),pow_succ]
    apply double_copies
    rw [rule_entry _ (stage_range d side j hs).2,rule_active g hs h]
  · simp only [Nat.min_eq_right (show d≤j by omega),Nat.min_eq_right (show d≤j+1 by omega)]
    apply single_copies
    rw [rule_entry _ (stage_range d side j hs).2,rule_done g (show d≤j by omega)]

theorem pad_step (d : ℕ) (g : Bool) : substitute (rules d g) (pad g) = pad g := by
  cases g <;> simp [pad,substitute,rule_entry (d:=d) _ (i:=4) (by omega),rule]

theorem frame_step (d s j : ℕ) (g : Bool) (hs : s≤1) :
    substitute (rules d g) (framed d s j) = framed d s (j+1) := by
  have h := block_step d s j g hs
  simp only [substitute] at h
  simp [substitute,framed,h,rule_entry (d:=d) _ (i:=2) (by omega),
    rule_entry (d:=d) _ (i:=3) (by omega),rule]

theorem iterates (d j : ℕ) (g : Bool) :
    (substitute (rules d g))^[j+1] [0] = framed d 0 j ++ pad g ∧
    (substitute (rules d g))^[j+1] [1] = pad g ++ framed d 1 j := by
  induction j with
  | zero =>
    simp [substitute,framed,block,rule_entry (d:=d) _ (i:=0) (by omega),
      rule_entry (d:=d) _ (i:=1) (by omega),rule]
  | succ j ih =>
    simp only [Function.iterate_succ_apply' (n:=j+1),ih.1,ih.2]
    have dist (a b : List ℕ) : substitute (rules d g) (a++b) =
        substitute (rules d g) a ++ substitute (rules d g) b := List.flatMap_append
    simp only [dist,pad_step,frame_step _ _ _ _ (by decide : 0≤1),
      frame_step _ _ _ _ (by decide : 1≤1),and_self]

private theorem block_omits {d s j x : ℕ} (hs : s≤1) (hx : x<6) :
    x ∉ block d s j := by
  intro h
  have e := (List.mem_replicate.mp h).2
  have := (stage_range d s j hs).1
  omega

theorem seed_omissions (d n : ℕ) (g : Bool) :
    1 ∉ (substitute (rules d g))^[n] [0] ∧ 0 ∉ (substitute (rules d g))^[n] [1] := by
  cases n with
  | zero => simp
  | succ n =>
    rw [(iterates d n g).1,(iterates d n g).2]
    cases g <;> simp [pad,framed,block_omits (by decide : 0≤1) (by decide : 1<6),
      block_omits (by decide : 1≤1) (by decide : 0<6)]

private theorem marked_suffix {s : ℕ} {u v : List ℕ} (hn : s ∉ v)
    (h : (s::u).IsSuffix (s::v)) : u = v := by
  obtain ⟨p,e⟩ := h
  cases p with
  | nil => simpa using e
  | cons a p =>
    simp only [List.cons_append,List.cons.injEq] at e
    exact False.elim (hn (e.2 ▸ (by simp : s ∈ p++s::u)))

private theorem guard_marked_suffix (g : Bool) {u v : List ℕ} (hn : 2 ∉ v)
    (h : (2::u).IsSuffix (pad g ++ (2::v))) : u = v := by
  cases g with
  | false => exact marked_suffix hn h
  | true =>
    obtain ⟨p,e⟩ := h
    cases p with
    | nil => simp [pad] at e
    | cons a p =>
      change a::(p++2::u) = 4::2::v at e
      exact marked_suffix hn ⟨p,(List.cons.inj e).2⟩

private theorem positive_indices (d m k : ℕ) (g : Bool) (w : List ℕ) (ne : w ≠ [])
    (p : w.IsPrefix ((substitute (rules d g))^[m] [0]))
    (s : w.IsSuffix ((substitute (rules d g))^[k] [1])) : 0<m ∧ 0<k := by
  have lw := List.length_pos_iff.mpr ne
  constructor
  · by_contra! h
    have em : m = 0 := by omega
    subst m
    change w.IsPrefix [0] at p
    have e : w = [0] := p.eq_of_length (by have := p.length_le; simp_all; omega)
    apply (seed_omissions d k g).2
    exact s.subset (e ▸ (by simp : 0 ∈ [0]))
  · by_contra! h
    have ek : k = 0 := by omega
    subst k
    change w.IsSuffix [1] at s
    have e : w = [1] := s.eq_of_length (by have := s.length_le; simp_all; omega)
    apply (seed_omissions d m g).1
    exact p.subset (e ▸ (by simp : 1 ∈ [1]))

private theorem nonempty_block (d s j : ℕ) :
    ∃ l, block d s j = stage d s j :: l := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (min j d) (by decide : (2:ℕ) ≠ 0))
  exact ⟨List.replicate n (stage d s j),by simp [block,hn,List.replicate_succ]⟩

theorem overlap_unique (d m k : ℕ) (g : Bool) (w : List ℕ) (ne : w ≠ [])
    (p : w.IsPrefix ((substitute (rules d g))^[m] [0]))
    (s : w.IsSuffix ((substitute (rules d g))^[k] [1])) :
    d<m ∧ d<k ∧ w = framed d 0 d := by
  obtain ⟨hm,hk⟩ := positive_indices d m k g w ne p s
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [(iterates d i g).1] at p
  rw [(iterates d j g).2] at s
  change w.IsPrefix (2::((block d 0 i ++ [3]) ++ pad g)) at p
  obtain ⟨u,rfl,up⟩ := (List.prefix_cons_iff.mp p).resolve_left ne
  change (2::u).IsSuffix (pad g ++ (2::(block d 1 j ++ [3]))) at s
  have eu := guard_marked_suffix g (by simp [block_omits (by decide : 1≤1) (by decide : 2<6)]) s
  subst u
  obtain ⟨a,ha⟩ := nonempty_block d 0 i
  obtain ⟨b,hb⟩ := nonempty_block d 1 j
  rw [ha,hb] at up
  have ev := (List.cons_prefix_cons.mp up).1
  unfold stage at ev
  split at ev <;> split at ev
  all_goals try omega
  rename_i hj hi
  refine ⟨by omega,by omega,?_⟩
  simp [framed,block,stage,show ¬j<d by omega,Nat.min_eq_right (by omega : d≤j)]

theorem terminal_frame {d s i : ℕ} (hi : d≤i) :
    framed d s i = framed d 0 d := by
  simp [framed,block,stage,show ¬i<d by omega,Nat.min_eq_right hi]

theorem rules_valid (d : ℕ) (g : Bool) : (rules d g).length = 2*d+7 ∧
    (∀ v ∈ rules d g, v ≠ [] ∧ ∀ x ∈ v, x < (rules d g).length) := by
  constructor
  · simp only [rules,List.length_ofFn]; omega
  · intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    have il := i.isLt
    have s0 := (stage_range d 0 0 (by decide)).2
    have s1 := (stage_range d 1 0 (by decide)).2
    simp only [rules,List.length_ofFn]
    unfold rule
    split
    · cases g <;> simp [pad] <;> omega
    split
    · cases g <;> simp [pad] <;> omega
    split
    · simp [Nat.min_def]; split <;> omega
    · simp

theorem terminal_witness (d : ℕ) (g : Bool) :
    (framed d 0 d).length = 2^d+2 ∧
    (framed d 0 d).IsPrefix ((substitute (rules d g))^[d+1] [0]) ∧
    (framed d 0 d).IsSuffix ((substitute (rules d g))^[d+1] [1]) := by
  rw [(iterates d d g).1,(iterates d d g).2,terminal_frame (s:=1) (le_refl d)]
  exact ⟨by simp [framed,block],List.prefix_append _ _,List.suffix_append _ _⟩

theorem rule_width (d : ℕ) (g : Bool) (v : List ℕ) (hv : v ∈ rules d g) :
    v.length ≤ 4 := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  unfold rule
  split
  · cases g <;> simp [pad]
  split
  · cases g <;> simp [pad]
  split <;> simp

/-- A linear-size nonerasing rule system with exactly one nonempty overlap;
it has length 2^d+2. The first possible iterate of either seed has index d+1. -/
theorem exponential_witness (d : ℕ) (g : Bool) :
    (rules d g).length = 2*d+7 ∧ ([] : List ℕ) ∉ rules d g ∧ HasOverlap (rules d g) ∧
    ∀ (m k : ℕ) (w : List ℕ), w ≠ [] →
      w.IsPrefix ((substitute (rules d g))^[m] [0]) →
      w.IsSuffix ((substitute (rules d g))^[k] [1]) →
      w.length = 2^d+2 ∧ d<m ∧ d<k ∧
        (if g then
          w ≠ (substitute (rules d g))^[m] [0] ∧ w ≠ (substitute (rules d g))^[k] [1]
         else w = (substitute (rules d g))^[m] [0] ∧ w = (substitute (rules d g))^[k] [1]) := by
  obtain ⟨rl,valid⟩ := rules_valid d g
  obtain ⟨len,p,s⟩ := terminal_witness d g
  have ne : framed d 0 d ≠ [] := by simp [framed]
  refine ⟨rl,fun h => (valid [] h).1 rfl,⟨by omega,fun v hv => (valid v hv).2,d+1,d+1,_,ne,p,s⟩,?_⟩
  intro m k w wn wp ws
  obtain ⟨hm,hk,rfl⟩ := overlap_unique d m k g w wn wp ws
  refine ⟨len,hm,hk,?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [(iterates d i g).1,(iterates d j g).2,terminal_frame (s:=0) (by omega : d≤i),
    terminal_frame (s:=1) (by omega : d≤j)]
  cases g with
  | false => simp [pad]
  | true =>
    simp only [if_true,pad]
    constructor <;> intro e <;> have h := congrArg List.length e <;> simp at h

end OMA.WordOverlap.Examples
