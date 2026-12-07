import OMAReductions.R_mo_250290_R1
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Order.WellQuasiOrder

namespace OMA.WordOverlap.Growth
open OMA.S_mo_250290

theorem iterate_append (r : List (List ℕ)) (n : ℕ) (u v : List ℕ) :
    (substitute r)^[n] (u++v) = (substitute r)^[n] u ++ (substitute r)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,substitute,List.flatMap_append]

theorem iterate_flatten (r : List (List ℕ)) (n : ℕ) (w : List ℕ) :
    (substitute r)^[n] w = w.flatMap (fun a => (substitute r)^[n] [a]) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih w]
    simp only [substitute,List.flatMap_assoc]

theorem iterate_perm (r : List (List ℕ)) (n : ℕ) {u v : List ℕ} (h : u.Perm v) :
    ((substitute r)^[n] u).Perm ((substitute r)^[n] v) := by
  rw [iterate_flatten r n u,iterate_flatten r n v]
  exact List.Perm.flatMap_right _ h

theorem dead_early (r : List (List ℕ)) (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (e : List ℕ) (valid : ∀ x ∈ e, x < r.length) (k : ℕ) (dead : (substitute r)^[k] e = []) :
    ∃ t < 2^r.length, (substitute r)^[t] e = [] := by
  let S (n : ℕ) (a : Fin r.length) := ((substitute r)^[n] [a.val]).isEmpty
  have dec {i j : ℕ} (h : S i = S j) (a : Fin r.length) :
      (substitute r)^[i] [a.val] = [] ↔ (substitute r)^[j] [a.val] = [] := by
    have e := congrFun h a
    simpa [S] using congrArg (· = true) e |> Iff.of_eq
  have adv (n a : ℕ) : (substitute r)^[n+1] [a] =
      (r[a]?.getD []).flatMap (fun b => (substitute r)^[n] [b]) := by
    rw [Function.iterate_succ_apply]
    simpa [substitute] using iterate_flatten r n (r[a]?.getD [])
  have next (i j : ℕ) (h : S i = S j) : S (i+1) = S (j+1) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [S,List.isEmpty_iff,adv,List.flatMap_eq_nil_iff]
    exact forall₂_congr fun x hx => dec h ⟨x,entry_closed r closed _ a.isLt _ hx⟩
  obtain ⟨t,ht,eq⟩ := earlier_state S next k
  refine ⟨t,by simpa using ht,?_⟩
  rw [iterate_flatten,List.flatMap_eq_nil_iff] at dead ⊢
  exact fun x hx => (dec eq ⟨x,valid x hx⟩).mpr (dead x hx)

theorem iterates_closed (r : List (List ℕ)) (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (a : ℕ) (ha : a < r.length) (n : ℕ) : ∀ x ∈ (substitute r)^[n] [a], x < r.length := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp hx
    exact entry_closed r closed b (ih b hb) x he

theorem bounded_orbit_period (r : List (List ℕ)) (closed : ∀ v ∈ r, ∀ i ∈ v, i < r.length)
    (a i j : ℕ) (ha : a < r.length) (ij : i<j)
    (cover : ∀ x < r.length, ((substitute r)^[i] [a]).count x ≤ ((substitute r)^[j] [a]).count x)
    (bounded : ∃ B : ℕ, ∀ n : ℕ, ((substitute r)^[n] [a]).length ≤ B) :
    ∃ t < 2^r.length, ∀ n : ℕ,
      ((substitute r)^[i+t+n] [a]).length = ((substitute r)^[j+t+n] [a]).length := by
  let f := substitute r
  have c : (f^[i] [a]).Subperm (f^[j] [a]) := by
    apply List.subperm_iff_count.mpr
    intro x
    by_cases hx : x < r.length
    · exact cover x hx
    · simp [f,List.count_eq_zero_of_not_mem (fun h => hx (iterates_closed r closed a ha i x h))]
  obtain ⟨v,pv,sv⟩ := List.subperm_iff.mp c
  obtain ⟨e,pe⟩ := sv.exists_perm_append
  have perm : (f^[j] [a]).Perm (f^[i] [a]++e) := pv.symm.trans pe
  have sums (n : ℕ) : (f^[j+n] [a]).length = (f^[i+n] [a]).length + (f^[n] e).length := by
    have h := (iterate_perm r n perm).length_eq
    rw [iterate_append] at h
    simpa only [Nat.add_comm j n,Nat.add_comm i n,Function.iterate_add_apply,List.length_append] using h
  have dies : ∃ n, f^[n] e = [] := by
    by_contra! never
    obtain ⟨B,hB⟩ := bounded
    have grows (k : ℕ) : k ≤ (f^[i+k*(j-i)] [a]).length := by
      induction k with
      | zero => omega
      | succ k ih =>
        have h := sums (k*(j-i))
        have pos := List.length_pos_iff.mpr (never (k*(j-i)))
        rw [show i+(k+1)*(j-i) = j+k*(j-i) by rw [Nat.add_mul]; omega]
        omega
    have := grows (B+1)
    have := hB (i+(B+1)*(j-i))
    change (f^[i+(B+1)*(j-i)] [a]).length ≤ B at this
    omega
  obtain ⟨n,hn⟩ := dies
  have evalid (x : ℕ) (hx : x∈e) : x < r.length :=
    iterates_closed r closed a ha j x (perm.mem_iff.mpr (by simp [hx]))
  obtain ⟨t,ht,dt⟩ := dead_early r closed e evalid n hn
  refine ⟨t,ht,?_⟩
  intro n
  have de : f^[t+n] e = [] := by
    rw [Nat.add_comm,Function.iterate_add_apply]
    change f^[n] ((substitute r)^[t] e) = []
    rw [dt,iterate_flatten]
    rfl
  have ee := sums (t+n)
  simp only [de,List.length_nil,Nat.add_zero] at ee
  simpa only [Nat.add_assoc] using ee.symm

end OMA.WordOverlap.Growth

namespace OMA.WordOverlap.Growth
open OMA.S_mo_250290

abbrev Cover (r : List (List ℕ)) (s : ℕ) :=
  ∃ i < s, ∃ j < s, i < j ∧ ∀ a < r.length, ∀ x < r.length,
    ((substitute r)^[i] [a]).count x ≤ ((substitute r)^[j] [a]).count x

theorem cover_exists (r : List (List ℕ)) : ∃ s, Cover r s := by
  let v (n : ℕ) (a x : Fin r.length) := ((substitute r)^[n] [a.val]).count x.val
  obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le v
  exact ⟨j+1,i,by omega,j,by omega,hij,fun a ha x hx => h ⟨a,ha⟩ ⟨x,hx⟩⟩

theorem prim_forall_lt {α : Type} [Primcodable α] {b : α → ℕ} {R : ℕ → α → Prop}
    (hb : Primrec b) (hR : PrimrecRel R) : PrimrecPred (fun z => ∀ x < b z, R x z) :=
  (hR.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq fun _ => by simp

theorem prim_count : Primrec₂ (fun (w : List ℕ) (x : ℕ) => w.count x) := by
  have p := (Primrec.eq (α := ℕ)).listFilter
  apply (Primrec.list_length.comp p).of_eq
  rintro ⟨w,x⟩
  simp [List.count_eq_length_filter]
  congr 1

theorem prim_seed {α : Type} [Primcodable α] {r : α → List (List ℕ)} {n a : α → ℕ}
    (hr : Primrec r) (hn : Primrec n) (ha : Primrec a) :
    Primrec (fun z => (substitute (r z))^[n z] [a z]) :=
  Primrec.nat_iterate hn (Primrec.list_cons.comp ha (Primrec.const []))
    (prim_substitute.comp (hr.comp Primrec.fst) Primrec.snd)

theorem prim_covers {α : Type} [Primcodable α]
    {r : α → List (List ℕ)} {i j : α → ℕ}
    (hr : Primrec r) (hi : Primrec i) (hj : Primrec j) :
    PrimrecPred (fun z => i z < j z ∧ ∀ a < (r z).length, ∀ x < (r z).length,
      ((substitute (r z))^[i z] [a]).count x ≤ ((substitute (r z))^[j z] [a]).count x) := by
  apply (Primrec.nat_lt.comp hi hj).and
  apply prim_forall_lt (Primrec.list_length.comp hr)
  apply prim_forall_lt ((Primrec.list_length.comp hr).comp Primrec.snd)
  let hR := (hr.comp (Primrec.snd (α := ℕ) (β := α))).comp (Primrec.snd (α := ℕ) (β := ℕ × α))
  let hI := (hi.comp (Primrec.snd (α := ℕ) (β := α))).comp (Primrec.snd (α := ℕ) (β := ℕ × α))
  let hJ := (hj.comp (Primrec.snd (α := ℕ) (β := α))).comp (Primrec.snd (α := ℕ) (β := ℕ × α))
  exact Primrec.nat_le.comp
    (prim_count.comp (prim_seed hR hI (Primrec.fst.comp Primrec.snd)) Primrec.fst)
    (prim_count.comp (prim_seed hR hJ (Primrec.fst.comp Primrec.snd)) Primrec.fst)

theorem prim_cover : PrimrecRel Cover := by
  apply prim_ex_lt Primrec.snd
  apply prim_ex_lt (Primrec.snd.comp Primrec.snd)
  exact prim_covers ((Primrec.fst.comp Primrec.snd).comp Primrec.snd)
    (Primrec.fst.comp Primrec.snd) Primrec.fst

theorem row_width (r : List (List ℕ)) (a : ℕ) : (r[a]?.getD []).length ≤ r.flatten.length+1 := by
  cases e : r[a]? with
  | none => simp
  | some v =>
    have m := List.mem_of_getElem? e
    obtain ⟨s,t,et⟩ := List.append_of_mem m
    simp [et]
    omega

theorem length_one_step (r : List (List ℕ)) (w : List ℕ) :
    (substitute r w).length ≤ (r.flatten.length+1)*w.length := by
  induction w with
  | nil => simp [substitute]
  | cons a w ih =>
    change ((r[a]?.getD []) ++ substitute r w).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    have := row_width r a
    omega

theorem length_seed (r : List (List ℕ)) (a n : ℕ) :
    ((substitute r)^[n] [a]).length ≤ (r.flatten.length+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ, Nat.mul_comm _ (r.flatten.length+1)]
    exact (length_one_step _ _).trans (Nat.mul_le_mul_left _ ih)

theorem bounded_from_cover (r : List (List ℕ)) (closed : ∀ v ∈ r, ∀ x ∈ v, x < r.length)
    (s : ℕ) (cov : Cover r s) (a : ℕ) (ha : a<r.length)
    (bounded : ∃ B, ∀ n : ℕ, ((substitute r)^[n] [a]).length ≤ B) :
    ∀ n : ℕ, ((substitute r)^[n] [a]).length ≤ (r.flatten.length+1)^(s+2^r.length) := by
  obtain ⟨i,hi,j,hj,ij,cover⟩ := cov
  obtain ⟨t,ht,h⟩ := bounded_orbit_period r closed a i j ha ij (cover a ha) bounded
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ s+2^r.length
    · exact (length_seed _ _ _).trans (Nat.pow_le_pow_right (by omega) small)
    · have e := h (n-(j+t))
      rw [show j+t+(n-(j+t))=n by omega] at e
      rw [← e]
      exact ih _ (by omega)

theorem bounded_orbit_computable : OMA.R_mo_250290_R1.H1 := by
  classical
  let K (r : List (List ℕ)) := Nat.find (cover_exists r)
  have hK : Computable K := Computable.find prim_cover.computablePred cover_exists
  let F (r : List (List ℕ)) := (r.flatten.length+1)^(K r+2^r.length)
  have hF : Computable F := prim_power.to_comp.comp
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.list_flatten)).to_comp
    (Primrec.nat_add.to_comp.comp hK
      (prim_power.comp (Primrec.const 2) Primrec.list_length).to_comp)
  exact ⟨F,hF,fun r _ hc a ha hb => bounded_from_cover r hc (K r) (Nat.find_spec (cover_exists r)) a ha hb⟩

/-- A single computable predicate agrees with overlap on every input for which
at least one of the two seed length orbits is bounded. -/
theorem overlap_on_bounded_seed :
    ∃ Q : List (List ℕ) → Prop, ComputablePred Q ∧ ∀ r : List (List ℕ),
      ((∃ B : ℕ, ∀ n : ℕ, ((substitute r)^[n] [0]).length ≤ B) ∨
       (∃ B : ℕ, ∀ n : ℕ, ((substitute r)^[n] [1]).length ≤ B)) →
        (Q r ↔ HasOverlap r) := by
  obtain ⟨F,cf,hF⟩ := bounded_orbit_computable
  refine ⟨_,bounded_computable F cf,?_⟩
  intro r h
  constructor
  · rintro ⟨⟨N2,closed⟩,certificate⟩
    obtain ⟨m,k,w,ne,_,p,s⟩ := (local_iff_test r (F r) N2 closed).mpr certificate
    exact ⟨N2,closed,m,k,w,ne,p,s⟩
  · rintro ⟨N2,closed,m,k,w,ne,p,s⟩
    refine ⟨⟨N2,closed⟩,(local_iff_test r (F r) N2 closed).mp ⟨m,k,w,ne,?_,p,s⟩⟩
    rcases h with hl|hr
    · exact p.length_le.trans (hF r N2 closed 0 (by omega) hl m)
    · exact s.length_le.trans (hF r N2 closed 1 (by omega) hr k)

end OMA.WordOverlap.Growth

theorem OMA.solution : OMA.R_mo_250290_R1.H1 := OMA.WordOverlap.Growth.bounded_orbit_computable
