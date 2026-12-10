import FastInverse
import Stability

namespace OMA.Xausa
open OMA.S_oeis_a380414

private def previous (q t : ℕ) : List ℕ :=
  ((totientPreimages t).filter (fun m => decide (q ≤ m ∧ (m-q)%2=0))).map (·-q)

private theorem previous_iff {q t z : ℕ} : z ∈ previous q t ↔ Even z ∧ (q+z).totient=t := by
  simp only [previous,List.mem_map,List.mem_filter,decide_eq_true_eq,mem_totientPreimages]
  constructor
  · rintro ⟨m,⟨he,le,parity⟩,rfl⟩
    exact ⟨Nat.even_iff.mpr parity,by simpa only [Nat.add_sub_of_le le] using he⟩
  · rintro ⟨hz,he⟩
    refine ⟨q+z, ⟨he, by omega, ?_⟩, by omega⟩
    simpa using Nat.even_iff.mp hz

private def frontier (t : ℕ) : ℕ → List ℕ
  | 0 => [t]
  | k+1 => ((frontier t k).flatMap (previous (first k))).dedup

private theorem frontier_complete {k t z : ℕ} (hk : k ≤ 20) (hz : k=0 ∨ Even z)
    (out : applyPrefix k z=t) : z∈frontier t k := by
  induction k generalizing z with
  | zero => simpa [frontier,applyPrefix] using out
  | succ k ih =>
    have ev : k=0 ∨ Even ((q k+z).totient) := by
      by_cases h : k=0
      · exact Or.inl h
      · apply Or.inr
        apply Nat.totient_even
        have hq := q_mono (show 0<k by omega)
        rw [q_zero] at hq
        omega
    have mem := ih (by omega) ev out
    apply List.mem_dedup.mpr
    refine List.mem_flatMap.mpr ⟨_,mem,previous_iff.mpr ⟨hz.resolve_left (by omega),?_⟩⟩
    rw [←first_eq (show k<20 by omega)]

/-- Target value and first prefix depth that makes it impossible on even inputs. -/
def sharpCutoffs : List (ℕ × ℕ) := [(138,11),(140,10),(148,11),(216,9)]
private def lastWitness : ℕ → ℕ
  | 138 => 8142
  | 140 => 12634
  | 148 => 4726
  | 216 => 5882
  | _ => 0

private theorem certificate_138_0 : frontier 138 0 = [138] := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_1 : frontier 138 1 = [276] := by
  change (((frontier 138 0).flatMap (previous (first 0))).dedup) = [276]
  rw [certificate_138_0]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_2 : frontier 138 2 = [326, 420, 414, 274] := by
  change (((frontier 138 1).flatMap (previous (first 1))).dedup) = [326, 420, 414, 274]
  rw [certificate_138_1]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_3 : frontier 138 3 = [942, 1074, 990, 840, 1274, 1262, 838] := by
  change (((frontier 138 2).flatMap (previous (first 2))).dedup) = [942, 1074, 990, 840, 1274, 1262, 838]
  rw [certificate_138_2]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_4 : frontier 138 4 = [986, 894, 918, 1070, 1220, 1050, 1414, 1486, 1612, 1258, 834] := by
  change (((frontier 138 3).flatMap (previous (first 3))).dedup) = [986, 894, 918, 1070, 1220, 1050, 1414, 1486, 1612, 1258, 834]
  rw [certificate_138_3]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_5 : frontier 138 5 = [912, 1044, 1480, 1606, 1252] := by
  change (((frontier 138 4).flatMap (previous (first 4))).dedup) = [912, 1044, 1480, 1606, 1252]
  rw [certificate_138_4]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_6 : frontier 138 6 = [1824, 2282, 1820, 2740, 2734, 2234, 2084, 3178, 3130, 3270, 2954, 3206] := by
  change (((frontier 138 5).flatMap (previous (first 5))).dedup) = [1824, 2282, 1820, 2740, 2734, 2234, 2084, 3178, 3130, 3270, 2954, 3206]
  rw [certificate_138_5]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_7 : frontier 138 7 = [2276, 3426, 2724, 2732, 3262] := by
  change (((frontier 138 6).flatMap (previous (first 6))).dedup) = [2276, 3426, 2724, 2732, 3262]
  rw [certificate_138_6]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_8 : frontier 138 8 = [4090] := by
  change (((frontier 138 7).flatMap (previous (first 7))).dedup) = [4090]
  rw [certificate_138_7]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_9 : frontier 138 9 = [4078] := by
  change (((frontier 138 8).flatMap (previous (first 8))).dedup) = [4078]
  rw [certificate_138_8]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_10 : frontier 138 10 = [8142] := by
  change (((frontier 138 9).flatMap (previous (first 9))).dedup) = [8142]
  rw [certificate_138_9]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_138_11 : frontier 138 11 = [] := by
  change (((frontier 138 10).flatMap (previous (first 10))).dedup) = []
  rw [certificate_138_10]
  decide +kernel

private theorem certificate_140_0 : frontier 140 0 = [140] := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_1 : frontier 140 1 = [282, 424] := by
  change (((frontier 140 0).flatMap (previous (first 0))).dedup) = [282, 424]
  rw [certificate_140_0]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_2 : frontier 140 2 = [280, 532] := by
  change (((frontier 140 1).flatMap (previous (first 1))).dedup) = [280, 532]
  rw [certificate_140_1]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_3 : frontier 140 3 = [634, 564, 706, 848, 558] := by
  change (((frontier 140 2).flatMap (previous (first 2))).dedup) = [634, 564, 706, 848, 558]
  rw [certificate_140_2]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_4 : frontier 140 4 = [844, 1600] := by
  change (((frontier 140 3).flatMap (previous (first 3))).dedup) = [844, 1600]
  rw [certificate_140_3]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_5 : frontier 140 5 = [1710, 2118, 2248, 1998, 3068, 1594] := by
  change (((frontier 140 4).flatMap (previous (first 4))).dedup) = [1710, 2118, 2248, 1998, 3068, 1594]
  rw [certificate_140_4]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_6 : frontier 140 6 = [4496, 5622, 6748, 3990] := by
  change (((frontier 140 5).flatMap (previous (first 5))).dedup) = [4496, 5622, 6748, 3990]
  rw [certificate_140_5]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_7 : frontier 140 7 = [8436, 5614] := by
  change (((frontier 140 6).flatMap (previous (first 6))).dedup) = [8436, 5614]
  rw [certificate_140_6]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_8 : frontier 140 8 = [12646] := by
  change (((frontier 140 7).flatMap (previous (first 7))).dedup) = [12646]
  rw [certificate_140_7]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_9 : frontier 140 9 = [12634] := by
  change (((frontier 140 8).flatMap (previous (first 8))).dedup) = [12634]
  rw [certificate_140_8]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_140_10 : frontier 140 10 = [] := by
  change (((frontier 140 9).flatMap (previous (first 9))).dedup) = []
  rw [certificate_140_9]
  decide +kernel

private theorem certificate_148_0 : frontier 148 0 = [148] := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_1 : frontier 148 1 = [296] := by
  change (((frontier 148 0).flatMap (previous (first 0))).dedup) = [296]
  rw [certificate_148_0]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_2 : frontier 148 2 = [444] := by
  change (((frontier 148 1).flatMap (previous (first 1))).dedup) = [444]
  rw [certificate_148_1]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_3 : frontier 148 3 = [888, 1334] := by
  change (((frontier 148 2).flatMap (previous (first 2))).dedup) = [888, 1334]
  rw [certificate_148_2]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_4 : frontier 148 4 = [1038, 1110, 1336] := by
  change (((frontier 148 3).flatMap (previous (first 3))).dedup) = [1038, 1110, 1336]
  rw [certificate_148_3]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_5 : frontier 148 5 = [1032] := by
  change (((frontier 148 4).flatMap (previous (first 4))).dedup) = [1032]
  rw [certificate_148_4]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_6 : frontier 148 6 = [2414, 3106, 2058] := by
  change (((frontier 148 5).flatMap (previous (first 5))).dedup) = [2414, 3106, 2058]
  rw [certificate_148_5]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_7 : frontier 148 7 = [2392] := by
  change (((frontier 148 6).flatMap (previous (first 6))).dedup) = [2392]
  rw [certificate_148_6]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_8 : frontier 148 8 = [2480, 2984, 2382] := by
  change (((frontier 148 7).flatMap (previous (first 7))).dedup) = [2480, 2984, 2382]
  rw [certificate_148_7]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_9 : frontier 148 9 = [4652, 4466, 2370] := by
  change (((frontier 148 8).flatMap (previous (first 8))).dedup) = [4652, 4466, 2370]
  rw [certificate_148_8]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_10 : frontier 148 10 = [4726] := by
  change (((frontier 148 9).flatMap (previous (first 9))).dedup) = [4726]
  rw [certificate_148_9]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_148_11 : frontier 148 11 = [] := by
  change (((frontier 148 10).flatMap (previous (first 10))).dedup) = []
  rw [certificate_148_10]
  decide +kernel

private theorem certificate_216_0 : frontier 216 0 = [216] := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_1 : frontier 216 1 = [492, 530, 516, 434, 646, 682, 700, 664, 754, 796, 808, 652] := by
  change (((frontier 216 0).flatMap (previous (first 0))).dedup) = [492, 530, 516, 434, 646, 682, 700, 664, 754, 796, 808, 652]
  rw [certificate_216_0]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_2 : frontier 216 2 = [578, 744, 644, 680, 778, 698, 832, 794, 806, 650] := by
  change (((frontier 216 1).flatMap (previous (first 1))).dedup) = [578, 744, 644, 680, 778, 698, 832, 794, 806, 650]
  rw [certificate_216_1]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_3 : frontier 216 3 = [1488, 2234, 1692, 1798, 2116, 2540, 3176] := by
  change (((frontier 216 2).flatMap (previous (first 2))).dedup) = [1488, 2234, 1692, 1798, 2116, 2540, 3176]
  rw [certificate_216_2]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_4 : frontier 216 4 = [1860, 1484, 1976, 2542, 1688] := by
  change (((frontier 216 3).flatMap (previous (first 3))).dedup) = [1860, 1484, 1976, 2542, 1688]
  rw [certificate_216_3]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_5 : frontier 216 5 = [2170, 2876, 2792, 1854, 2222, 2536] := by
  change (((frontier 216 4).flatMap (previous (first 4))).dedup) = [2170, 2876, 2792, 1854, 2222, 2536]
  rw [certificate_216_4]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_6 : frontier 216 6 = [5748, 8626] := by
  change (((frontier 216 5).flatMap (previous (first 5))).dedup) = [5748, 8626]
  rw [certificate_216_5]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_7 : frontier 216 7 = [5740, 8618] := by
  change (((frontier 216 6).flatMap (previous (first 6))).dedup) = [5740, 8618]
  rw [certificate_216_6]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_8 : frontier 216 8 = [5882, 5730] := by
  change (((frontier 216 7).flatMap (previous (first 7))).dedup) = [5882, 5730]
  rw [certificate_216_7]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem certificate_216_9 : frontier 216 9 = [] := by
  change (((frontier 216 8).flatMap (previous (first 8))).dedup) = []
  rw [certificate_216_8]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem cutChecks : sharpCutoffs.all (fun td =>
    decide (frontier td.1 td.2 = [] ∧ (lastWitness td.1)%2=0 ∧
       compute (td.2-1) (lastWitness td.1)=td.1 ∧
       2≤td.2 ∧ td.2≤20 ∧ 2*td.2<td.1)) = true := by
  simp only [sharpCutoffs, List.all_cons, List.all_nil, certificate_138_11, certificate_140_10, certificate_148_11, certificate_216_9]
  decide +kernel

/-- For each certified target, exactly the positive depths below its cutoff admit a witness. -/
theorem sharp_cutoff {t d k : ℕ} (member : (t,d) ∈ sharpCutoffs) (hk : 1≤k) :
    (∃ z, Even z ∧ applyPrefix k z=t) ↔ k<d := by
  obtain ⟨empty,parity,hit,low,hi,_⟩ := of_decide_eq_true (List.all_eq_true.mp cutChecks _ member)
  change frontier t d = [] at empty
  change (lastWitness t)%2=0 at parity
  change compute (d-1) (lastWitness t)=t at hit
  change 2≤d at low
  change d≤20 at hi
  constructor
  · rintro ⟨z,hz,out⟩
    by_contra! le
    obtain ⟨y,hy,he⟩ := prefix_image_nested (by omega : 1≤d) le z hz
    have contra := frontier_complete hi (Or.inr hy) (he.trans out)
    rw [empty] at contra
    exact List.not_mem_nil contra
  · intro smaller
    rw [compute_eq (by omega : d-1≤20)] at hit
    obtain ⟨y,hy,he⟩ := prefix_image_nested hk (by omega : k≤d-1) (lastWitness t) (Nat.even_iff.mpr parity)
    exact ⟨y,hy,he.trans hit⟩

theorem deep_omitted {t d : ℕ} (member : (t,d)∈sharpCutoffs) (n : ℕ) : a n ≠ t := by
  obtain ⟨_,_,_,low,_,bound⟩ := of_decide_eq_true (List.all_eq_true.mp cutChecks _ member)
  change 2≤d at low
  change 2*d<t at bound
  intro equality
  by_cases le : d≤n
  · have impossible := (sharp_cutoff (k:=d) member (by omega)).mp
          ⟨inner n (n-d),tail_even _ _ (by omega),(prefix_inner n d le).trans equality⟩
    omega
  · by_cases zero : n=0
    · subst n; change 0=t at equality; omega
    · have upper := linear (show 0<n by omega)
      omega

end OMA.Xausa
