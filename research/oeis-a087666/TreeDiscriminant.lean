import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA.PeriodWords

/-- All binary strings of the prescribed length, with lexicographic labels. -/
def branches : ℕ → List (List Bool)
  | 0 => [[]]
  | k+1 => (branches k).map (false :: ·) ++ (branches k).map (true :: ·)

/-- The branch-prefixLen length measures the 3-adic distance of distinct roots. -/
def prefixLen : List Bool → List Bool → ℕ
  | u::us, v::vs => if u=v then 1+prefixLen us vs else 0
  | _, _ => 0

/-- Ordered pairs of distinct roots in the discriminant. -/
def pairs (words : List (List Bool)) : ℕ :=
  (words.map (fun u => (words.map (fun v => if u=v then 0 else prefixLen u v)).sum)).sum

theorem branches_length (k : ℕ) : (branches k).length=2^k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [branches,ih,pow_succ];omega

theorem branches_nodup (k : ℕ) : (branches k).Nodup := by
  induction k with
  | zero => simp [branches]
  | succ n ih =>
    rw [branches,List.nodup_append]; refine ⟨ih.map (by intro a b h;simpa using h),ih.map (by intro a b h;simpa using h),?_⟩
    intro x hx y hy
    cases List.mem_map.mp hx with | intro a ha =>
      cases List.mem_map.mp hy with | intro b hb =>
        rcases ha with ⟨_,rfl⟩;rcases hb with ⟨_,rfl⟩;simp

private lemma inside (b : Bool) (u : List Bool) (us : List (List Bool)) :
    (us.map (fun v => if b::u=b::v then 0 else prefixLen (b::u) (b::v))).sum =
    (us.map (fun v => if u=v then 0 else prefixLen u v)).sum + (us.length-us.count u) := by
  induction us with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [ih]
    by_cases h : u=v
    · subst v; simp
    · have h' : v≠u := Ne.symm h
      have le := List.count_le_length (a:=u) (l:=vs)
      simp [h,h',prefixLen];omega

private lemma plus_lengths (us rest : List (List Bool)) (h : ∀u∈rest, us.count u=1) :
    (rest.map (fun u => (us.map (fun v => if u=v then 0 else prefixLen u v)).sum+(us.length-us.count u))).sum =
    (rest.map (fun u => (us.map (fun v => if u=v then 0 else prefixLen u v)).sum)).sum + rest.length*(us.length-1) := by
  induction rest with
  | nil => simp
  | cons u rest ih =>
    have hv := h u (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [ht,hv,Nat.succ_mul];omega

private lemma duplicate_step (us : List (List Bool)) (hn : us.Nodup) :
    pairs (us.map (false::·) ++ us.map (true::·)) =
      2*pairs us+2*us.length*(us.length-1) := by
  have h : ∀u∈us, us.count u=1 := fun u hu => List.count_eq_one_of_mem hn hu
  have hi (b : Bool) : ((us.map (fun u => (us.map (fun v => if b::u=b::v then 0 else prefixLen (b::u) (b::v))).sum)).sum) = pairs us+us.length*(us.length-1) := by
    simp only [inside];exact plus_lengths us us h
  unfold pairs
  simp only [List.map_append,List.map_map,List.sum_append]
  have off (u : List Bool) (a b : Bool) (h : a≠b) :
      (us.map (fun v => if a::u=b::v then 0 else prefixLen (a::u) (b::v))).sum=0 := by
    simp [h,prefixLen]
  simp only [Function.comp_def]
  simp only [off _ false true (by decide),off _ true false (by decide),Nat.zero_add,Nat.add_zero,hi]
  unfold pairs;ring

/-- Exact valuation sum for the full monic return polynomial. -/
theorem full_discriminant (k : ℕ) : pairs (branches k)=2^k*(2^k-k-1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [branches,duplicate_step _ (branches_nodup n),ih,branches_length,pow_succ]
    have h : n < 2^n := Nat.lt_two_pow_self
    have le : n+1≤2^n := by omega
    have e1 : 2^n-n-1+(n+1)=2^n := by omega
    have e2 : 2^n-1+1=2^n := by omega
    have e3 : 2^n*2-(n+1)-1+(n+2)=2^n*2 := by omega
    nlinarith [congrArg (fun t => 2^n*t) e1,congrArg (fun t => 2^n*t) e2,congrArg (fun t => 2^n*t) e3]

end OMA.PeriodWords
