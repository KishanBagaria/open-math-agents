import A329733RecordProof
import Mathlib.Tactic.Ring

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733

/-- The three terms k, 2k and 4k multiply to the cube of 2k. -/
theorem endpoint_fourfold (k : Nat) : a732 k ≤ 4*k := by
  apply Nat.sInf_le (s := {m : Nat | ∃ S : Finset Nat, validSet k m S})
  by_cases hk : k=0
  · subst k
    refine ⟨{0},?_,?_,?_,0,?_⟩ <;> simp
  · have k2 : k ≠ 2*k := by omega
    have k4 : k ≠ 4*k := by omega
    have d4 : 2*k ≠ 4*k := by omega
    refine ⟨{k,2*k,4*k},by simp,by simp,?_,2*k,?_⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      omega
    · simp [k2,k4,d4]
      ring

theorem record_with_large_count
    (records : OMA.R_oeis_a329733_R1.H1)
    (low : OMA.A329733RecordSplit.H2)
    (supply : OMA.A329733RecordSplit.H3)
    (endpoint : ∀ p : Nat, p.Prime → 972 ≤ p → a732 p=3*p)
    {n : Nat} (hn : 5000 ≤ n) :
    ∃ j, n < j ∧ j < 2*n ∧ j.Prime ∧ j ≠ 2 ∧
      (∀ i < j, a i < a j) ∧ 2^(2*n+9) ≤ a j := by
  classical
  have earlierBound (k : Nat) (hk : k ≤ n) : a k ≤ 2^(2*n+1) := by
    by_cases large : 972 ≤ k
    · by_cases hp : k.Prime
      · apply (Record329733CubeRecord.count_le_open_endpoint k).trans
        apply Nat.pow_le_pow_right (by decide)
        rw [endpoint k hp large]
        omega
      · exact (Record329733CubeRecord.composite_count_all k (by omega) hp).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Record329733CubeRecord.count_le_open_endpoint k).trans
        (Nat.pow_le_pow_right (by decide) (by have := endpoint_fourfold k;omega))
  obtain ⟨p,before,hp,cut,e⟩ := supply (2*n) (by omega)
  have enough := (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans (low p hp cut)
  let P (j : Nat) := 2^(2*n+9) ≤ a j
  have ex : ∃ j, P j := ⟨p,enough⟩
  let j := Nat.find ex
  have hit : 2^(2*n+9) ≤ a j := Nat.find_spec ex
  have jle : j ≤ p := Nat.find_min' ex enough
  have rec_at : ∀ i < j, a i < a j := by
    intro i hi
    have miss : ¬P i := Nat.find_min ex hi
    dsimp [P] at miss
    omega
  have above : n < j := by
    by_contra! small
    have upper := earlierBound j small
    have bigger : (2:Nat)^(2*n+1) < 2^(2*n+9) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain hz | ⟨prime,odd⟩ := records j rec_at
  · omega
  · exact ⟨j,above,by omega,prime,odd,rec_at,hit⟩

end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733
/-- Every sufficiently large dyadic interval contains an odd-prime strict record. -/
theorem odd_prime_record_between {n : Nat} (hn : 5000 ≤ n) :
  ∃ j, n < j ∧ j < 2*n ∧ j.Prime ∧ j ≠ 2 ∧ (∀ i < j, a i < a j) ∧ 2^(2*n+9) ≤ a j :=
  record_with_large_count OMA.solution OMA.Record329733CubePrime.prime_count OMA.recordTail
    (fun _ hp large => OMA.Record329733CubePrime.prime_a732 hp large) hn
end OMA.CubeDyadic



namespace OMA.CubeDyadic
open OMA.S_oeis_a329733

/-- Each pair records a cube root and the additional factors needed alongside k, 2k, 3k. -/
private def extras : List (Nat × List Nat) :=
  [(18,[972]), (90,[324,375]), (48,[128,144]), (6,[36]), (36,[81,96]),
   (12,[16,18]), (120,[500,576]), (12,[288]), (12,[12,24]), (30,[50,90])]

private def chooseExtra (k : Nat) : Nat × List Nat :=
  (extras.find? fun z => z.2.all fun u => decide (k < u ∧ u < 3*k ∧ u ≠ 2*k)).getD (0,[])

private def seedSet (k : Nat) : Finset Nat :=
  ([k,2*k,3*k] ++ (chooseExtra k).2).toFinset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem checked_small_seeds : ∀ i : Fin 972,
    7 ≤ i.val → i.val ≠ 8 → i.val ≠ 18 →
    i.val ∈ seedSet i ∧ 3*i.val ∈ seedSet i ∧
    (∀ z ∈ seedSet i, i.val ≤ z ∧ z ≤ 3*i.val) ∧
    (∏ z ∈ seedSet i, z) = ((chooseExtra i).1*i.val)^3 := by decide +kernel

theorem prime_endpoint_upper {p : Nat} (hp : p.Prime) (h7 : 7 ≤ p) : a732 p ≤ 3*p := by
  by_cases large : 972 ≤ p
  · exact (Record329733CubePrime.prime_a732 hp large).le
  have h8 : p ≠ 8 := by rintro rfl; revert hp; decide
  have h18 : p ≠ 18 := by rintro rfl; revert hp; decide
  obtain ⟨start,stop,span,prod⟩ := checked_small_seeds ⟨p,by omega⟩ h7 h8 h18
  exact Nat.sInf_le (s := {m : Nat | ∃ S : Finset Nat, validSet p m S})
    ⟨seedSet p,start,stop,span,(chooseExtra p).1*p,prod⟩

/-- A kernel verification of the prime endpoint formula recorded in OEIS A329732. -/
theorem prime_endpoint_exact_from_seven {p : Nat} (hp : p.Prime) (h7 : 7 ≤ p) : a732 p = 3*p := by
  apply Nat.le_antisymm (prime_endpoint_upper hp h7)
  by_cases large : 972 ≤ p
  · exact (Record329733CubePrime.prime_a732 hp large).ge
  have h8 : p ≠ 8 := by rintro rfl; revert hp; decide
  have h18 : p ≠ 18 := by rintro rfl; revert hp; decide
  obtain ⟨start,stop,span,prod⟩ := checked_small_seeds ⟨p,by omega⟩ h7 h8 h18
  let A := {m : Nat | ∃ S : Finset Nat, validSet p m S}
  have wit : 3*p ∈ A := ⟨seedSet p,start,stop,span,(chooseExtra p).1*p,prod⟩
  obtain ⟨S,first,last,inside,c,power⟩ := Nat.sInf_mem (s := A) ⟨_,wit⟩
  have vl : Record329733CubePrime.Valid p (a732 p) S.toList :=
    ⟨S.nodup_toList, Finset.mem_toList.mpr first, Finset.mem_toList.mpr last,
      fun x hx => inside x (Finset.mem_toList.mp hx),c,S.prod_toList.trans power⟩
  exact Record329733CubePrime.prime_endpoint_lower (Nat.prime_def.mp hp) (by omega) vl

/-- Every interval (n,2n) from n=75 onward contains a record at an odd prime,
with at least two to the power 2n+7 optimal cube-product sets at that prime. -/
theorem odd_prime_record_between_75 {n : Nat} (hn : 75 ≤ n) :
    ∃ j, n < j ∧ j < 2*n ∧ j.Prime ∧ j ≠ 2 ∧
      (∀ i < j, a i < a j) ∧ 2^(2*n+7) ≤ a j := by
  classical
  by_cases large : 5000 ≤ n
  · obtain ⟨j,h1,h2,h3,h4,h5,h6⟩ := odd_prime_record_between large
    exact ⟨j,h1,h2,h3,h4,h5,(Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*n+7 ≤ 2*n+9)).trans h6⟩
  have earlier (k : Nat) (hk : k ≤ n) : a k ≤ 2^(2*n+1) := by
    by_cases h7 : 7 ≤ k
    · by_cases hp : k.Prime
      · exact (Record329733CubeRecord.count_le_open_endpoint k).trans
          (Nat.pow_le_pow_right (by decide) (by have := prime_endpoint_upper hp h7;omega))
      · exact (Record329733CubeRecord.composite_count_all k (by omega) hp).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (Record329733CubeRecord.count_le_open_endpoint k).trans
        (Nat.pow_le_pow_right (by decide) (by have := endpoint_fourfold k;omega))
  obtain ⟨p,before,_,minimal,family,count,valid,separate⟩ :=
    Record329733CubePrime.Numerical.finite_prime_comparison (2*n) (by omega) (by omega)
  have atp : 2^(2*n+7) ≤ a p :=
    Record329733CubePrime.Mid.lower_count ⟨3*p,minimal,family,count,valid,separate⟩
  let P (j : Nat) := 2^(2*n+7) ≤ a j
  have ex : ∃ j, P j := ⟨p,atp⟩
  let j := Nat.find ex
  have hit : 2^(2*n+7) ≤ a j := Nat.find_spec ex
  have jle : j ≤ p := Nat.find_min' ex atp
  have rec_at : ∀ i < j, a i < a j := by
    intro i hi
    have miss : ¬P i := Nat.find_min ex hi
    dsimp [P] at miss
    omega
  have above : n < j := by
    by_contra! small
    have upper := earlier j small
    have bigger : (2:Nat)^(2*n+1) < 2^(2*n+7) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have records := OMA.solution
  obtain hz | ⟨prime,odd⟩ := records j rec_at
  · omega
  · exact ⟨j,above,by omega,prime,odd,rec_at,hit⟩

end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid

private theorem belongs {u : List Nat} (cols : List Nat) (hu : u ∈ subsets cols) :
    ∀ x ∈ u, x ∈ cols := by
  induction cols generalizing u with
  | nil => simp [subsets] at hu; simp [hu]
  | cons a cols ih =>
    simp only [subsets,List.mem_append,List.mem_map] at hu
    obtain h|⟨s,hs,rfl⟩ := hu
    · exact fun x hx => List.mem_cons_of_mem _ (ih h x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp
      · exact List.mem_cons_of_mem _ (ih hs x hx)

private theorem in_optional {p M : Nat} {s : Finset Nat} (hs : validSet p M s)
    (bad : List Nat) (cert : ∀ q ∈ bad, Atomic q ∧ ¬q^3 ∣ (span p M).prod)
    (x : Nat) (mem : x ∈ s) (ne : x≠p) : x ∈ optional p M bad := by
  obtain ⟨first,last,inside,c,power⟩ := hs
  have vl : Valid p M s.toList :=
    ⟨s.nodup_toList,Finset.mem_toList.mpr first,Finset.mem_toList.mpr last,
      fun z hz => inside z (Finset.mem_toList.mp hz),c,s.prod_toList.trans power⟩
  obtain ⟨t,ht,equiv⟩ := covered bad [] cert (by simp) (Nat.le_refl _) vl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
  exact belongs _ hu x ((List.mem_cons.mp ((equiv x).mp (Finset.mem_toList.mpr mem))).resolve_left ne)

def freeCols (p M : Nat) (bad : List Nat) := (optional p M bad).toFinset.erase M

theorem weighted_upper {p M e : Nat} (endpoint : a732 p=M) (bad : List Nat)
    (cert : ∀ q ∈ bad, Atomic q ∧ ¬q^3 ∣ (span p M).prod)
    (test : Finset Nat → Bool)
    (necessary : ∀ S : Finset Nat, validSet p M S → test ((S.erase p).erase M)=true)
    (cap : ((freeCols p M bad).powerset.filter fun s => test s).card ≤ 2^e) : a p ≤ 2^e := by
  classical
  let U := (freeCols p M bad).powerset.filter (fun s => test s)
  let F := U.image (fun s => insert p (insert M s))
  have sub : {s : Finset Nat | validSet p (a732 p) s} ⊆ (F : Set (Finset Nat)) := by
    intro S hs
    change validSet p (a732 p) S at hs
    rw [endpoint] at hs
    refine Finset.mem_image.mpr ⟨(S.erase p).erase M, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,necessary S hs⟩,?_⟩
    · intro z hz
      simp only [Finset.mem_erase] at hz
      exact Finset.mem_erase.mpr ⟨hz.1,List.mem_toFinset.mpr (in_optional hs bad cert z hz.2.2 hz.2.1)⟩
    · ext z
      by_cases hz : z=p
      · subst z; simp [hs.1]
      by_cases hM : z=M
      · subst z; simp [hs.2.1]
      · simp [hz,hM]
  exact (Set.ncard_le_ncard sub F.finite_toSet).trans
    ((Set.ncard_coe_finset F).le.trans (Finset.card_image_le.trans cap))

theorem cardinal_upper {p M e : Nat} (endpoint : a732 p=M) (bad : List Nat)
    (cert : ∀ q ∈ bad, Atomic q ∧ ¬q^3 ∣ (span p M).prod)
    (cap : (freeCols p M bad).card ≤ e) : a p ≤ 2^e := by
  apply weighted_upper endpoint bad cert (fun _ => true) (by simp)
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) cap

private theorem erased_prod {p M : Nat} (ne : p≠M) (S : Finset Nat) (hs : validSet p M S) :
    ∃ c : Nat, p*M*(∏ x ∈ (S.erase p).erase M,x)=c^3 := by
  obtain ⟨first,last,_,c,power⟩ := hs
  refine ⟨c,?_⟩
  rw [Nat.mul_assoc,Finset.mul_prod_erase _ (fun x : Nat => x) (Finset.mem_erase.mpr ⟨ne.symm,last⟩),
    Finset.mul_prod_erase _ (fun x : Nat => x) first,power]

def modTest (p M m word : Nat) (S : Finset Nat) : Bool :=
  word.testBit ((p*M*(∏ x ∈ S,x))%m)

theorem modTest_correct {p M m word : Nat} (ne : p≠M) (hm : 0 < m)
    (lookup : ∀ i : Fin m, word.testBit (i.val^3%m)=true) (S : Finset Nat)
    (hs : validSet p M S) : modTest p M m word ((S.erase p).erase M)=true := by
  obtain ⟨c,prod⟩ := erased_prod ne S hs
  unfold modTest
  rw [prod,Nat.pow_mod]
  exact lookup ⟨c%m,Nat.mod_lt _ hm⟩
end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem upper_11 : a 11 ≤ 2^11 := by
  let bad : List Nat := [13, 17, 19, 23, 29, 31]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 11 33).prod := by decide +kernel
  let check (S : Finset Nat) := modTest 11 33 31 1753317655 S && modTest 11 33 37 71613566275 S
  apply weighted_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 11) (by decide)) bad
    (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) check
  · intro S hs
    have h31 := modTest_correct (word := 1753317655) (m := 31) (by decide : 11 ≠ 33) (by decide) (by decide +kernel) S hs
    have h37 := modTest_correct (word := 71613566275) (m := 37) (by decide : 11 ≠ 33) (by decide) (by decide +kernel) S hs
    simp only [check,Bool.and_eq_true]
    exact ⟨h31,h37⟩
  · decide +kernel
end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem upper_13 : a 13 ≤ 2^14 := by
  let bad : List Nat := [11, 17, 19, 23, 29, 31, 37]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 13 39).prod := by decide +kernel
  let check (S : Finset Nat) := modTest 13 39 31 1753317655 S
  apply weighted_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 13) (by decide)) bad
    (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) check
  · intro S hs
    have h31 := modTest_correct (word := 1753317655) (m := 31) (by decide : 13 ≠ 39) (by decide) (by decide +kernel) S hs
    exact h31
  · decide +kernel
end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid
theorem upper_17 : a 17 ≤ 2^21 := by
  let bad : List Nat := [13, 19, 23, 29, 31, 37, 41, 43, 47]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 17 51).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 17) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_19 : a 19 ≤ 2^26 := by
  let bad : List Nat := [17, 23, 29, 31, 37, 41, 43, 47, 53]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 19 57).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 19) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_23 : a 23 ≤ 2^31 := by
  let bad : List Nat := [19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 23 69).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 23) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_29 : a 29 ≤ 2^38 := by
  let bad : List Nat := [23, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 29 87).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 29) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_31 : a 31 ≤ 2^43 := by
  let bad : List Nat := [29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 31 93).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 31) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_37 : a 37 ≤ 2^48 := by
  let bad : List Nat := [29, 31, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 37 111).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 37) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_41 : a 41 ≤ 2^55 := by
  let bad : List Nat := [31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 41 123).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 41) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_43 : a 43 ≤ 2^60 := by
  let bad : List Nat := [37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 43 129).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 43) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_47 : a 47 ≤ 2^64 := by
  let bad : List Nat := [37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 47 141).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 47) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_53 : a 53 ≤ 2^72 := by
  let bad : List Nat := [41, 43, 47, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 53 159).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 53) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_59 : a 59 ≤ 2^84 := by
  let bad : List Nat := [47, 53, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 59 177).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 59) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_61 : a 61 ≤ 2^85 := by
  let bad : List Nat := [47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 61 183).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 61) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_67 : a 67 ≤ 2^94 := by
  let bad : List Nat := [53, 59, 61, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 67 201).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 67) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_71 : a 71 ≤ 2^101 := by
  let bad : List Nat := [59, 61, 67, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 71 213).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 71) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

theorem upper_73 : a 73 ≤ 2^103 := by
  let bad : List Nat := [59, 61, 67, 71, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
  have cert : ∀ q ∈ bad, primeTest q=true ∧ ¬q^3 ∣ (span 73 219).prod := by decide +kernel
  exact cardinal_upper (prime_endpoint_exact_from_seven (by decide : Nat.Prime 73) (by decide))
    bad (fun q h => ⟨primeTest_sound (cert q h).1,(cert q h).2⟩) (by decide +kernel)

end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow13 : Lower 13 5 := by
  let rows : Array Nat := #[2,3,5,7,11,17,19]
  let base : List Nat := [13,26,36,39]
  let data : List (List Nat) := [[0,3],[1,2],[0,0,0,0],[5],[0,1,1],[6],[0,0,2],[1,3],[0,4],[0,0,0,1],[2,2],[1,1,1],[0,0,3],[0,1,2],[0,0,0,0,0],[1,4],[0,5],[2,3],[0,6]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 13 39 base := ⟨by decide,by decide,by decide,by decide,78,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=5 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨39,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow19 : Lower 19 12 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,23]
  let base : List Nat := [19,36,38,57]
  let data : List (List Nat) := [[0,0,2],[1,3],[0,4],[7],[0,0,0,1],[2,2],[0,5],[1,1,1],[0,0,3],[0,1,2],[0,0,0,0,0],[1,4],[0,6],[2,3],[1,5],[0,0,0,2],[0,1,3],[0,0,4],[1,1,2],[0,7],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 19 57 base := ⟨by decide,by decide,by decide,by decide,114,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=12 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨57,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow23 : Lower 23 15 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,29,31]
  let base : List Nat := [23,36,46,69]
  let data : List (List Nat) := [[0,0,0,1],[2,2],[0,5],[1,1,1],[0,0,3],[8],[0,1,2],[9],[0,0,0,0,0],[1,4],[0,6],[2,3],[0,7],[1,5],[0,0,0,2],[0,1,3],[0,0,4],[1,1,2],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,8],[0,0,1,2],[0,9],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 23 69 base := ⟨by decide,by decide,by decide,by decide,138,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=15 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨69,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow31 : Lower 31 23 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,37,41,43]
  let base : List Nat := [31,36,62,93]
  let data : List (List Nat) := [[0,0,0,0,0],[1,4],[0,6],[2,3],[10],[0,7],[1,5],[0,0,0,2],[11],[0,1,3],[12],[0,0,4],[1,1,2],[0,8],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[0,0,1,2],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[0,10],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,11],[0,0,1,3],[2,6],[0,12],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 31 93 base := ⟨by decide,by decide,by decide,by decide,186,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=23 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨93,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow37 : Lower 37 27 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,41,43,47,53]
  let base : List Nat := [37,45,74,100,111]
  let data : List (List Nat) := [[0,7],[1,5],[0,0,0,2],[11],[0,1,3],[12],[0,0,4],[0,8],[13],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[14],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[0,0,1,2],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,11],[0,0,1,3],[2,6],[0,12],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,13],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,1,6],[0,0,0,5],[1,2,3],[0,14],[0,0,1,1,1],[0,2,4]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 37 111 base := ⟨by decide,by decide,by decide,by decide,1110,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=27 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨111,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow43 : Lower 43 35 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,47,53,59,61]
  let base : List Nat := [43,45,86,100,129]
  let data : List (List Nat) := [[0,0,4],[0,8],[13],[0,0,0,0,1],[3,3],[0,2,2],[1,6],[0,0,5],[14],[0,1,1,1],[2,4],[0,0,0,3],[1,7],[0,9],[15],[0,0,1,2],[16],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[0,0,6],[1,8],[0,2,3],[0,0,0,1,1],[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[0,0,0,0,2],[1,1,1,1],[0,12],[0,0,1,3],[2,6],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,13],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,1,6],[0,0,0,5],[1,2,3],[0,14],[0,0,1,1,1],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,15],[3,6],[0,0,0,1,2],[4,4],[0,16],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 43 129 base := ⟨by decide,by decide,by decide,by decide,1290,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=35 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨129,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow53 : Lower 53 45 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,59,61,67,71,73,79]
  let base : List Nat := [53,54,106,144,159]
  let data : List (List Nat) := [[2,4],[0,0,0,3],[1,7],[0,9],[15],[0,0,1,2],[16],[0,10],[1,1,3],[0,0,0,0,0,0],[2,5],[0,1,4],[17],[0,0,6],[1,8],[0,2,3],[18],[0,0,0,1,1],[19],[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[20],[0,0,0,0,2],[1,1,1,1],[0,12],[0,0,1,3],[2,6],[0,13],[1,9],[0,0,0,4],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,14],[2,7],[0,0,0,0,0,1],[0,3,3],[1,1,4],[0,0,2,2],[0,1,6],[0,0,0,5],[1,2,3],[0,0,1,1,1],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,15],[3,6],[0,0,0,1,2],[4,4],[0,16],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0],[1,13],[0,2,5],[0,0,1,4],[3,7],[0,17],[1,1,1,2],[0,0,0,6],[0,1,8],[0,0,2,3],[1,14],[0,18],[4,5],[2,9],[0,19],[1,3,3],[0,0,11],[0,1,2,2],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,20]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 53 159 base := ⟨by decide,by decide,by decide,by decide,1908,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=45 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨159,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow73 : Lower 73 68 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,79,83,89,97,101,103,107,109]
  let base : List Nat := [73,81,96,146,219]
  let data : List (List Nat) := [[0,11],[1,2,2],[0,0,7],[3,4],[0,1,5],[20],[0,0,0,0,2],[0,12],[21],[0,0,1,3],[2,6],[0,13],[1,9],[0,0,0,4],[22],[0,1,1,2],[3,5],[0,0,8],[1,10],[0,14],[2,7],[23],[0,3,3],[1,1,4],[0,0,2,2],[24],[0,1,6],[25],[0,0,0,5],[1,2,3],[0,15],[26],[0,0,1,1,1],[27],[0,2,4],[1,11],[0,0,0,0,3],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,16],[3,6],[0,0,0,1,2],[4,4],[0,17],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[0,0,0,0,0,0,0],[1,13],[0,2,5],[0,0,1,4],[3,7],[0,18],[1,1,1,2],[0,0,0,6],[0,1,8],[0,0,2,3],[1,14],[0,19],[4,5],[0,0,0,0,1,1],[2,9],[1,3,3],[0,0,11],[0,1,2,2],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,20],[1,15],[0,0,0,0,0,2],[3,8],[0,1,1,1,1],[0,0,12],[1,2,4],[0,21],[0,0,0,1,3],[5,5],[0,2,6],[1,1,7],[0,0,13],[0,1,9],[2,2,3],[0,0,0,0,4],[1,16],[0,22],[0,0,1,1,2],[0,3,5],[1,17],[0,0,0,8],[2,11],[0,1,10],[4,6],[0,0,14],[1,1,1,3],[0,2,7],[0,0,0,0,0,0,1],[0,23],[1,2,5],[0,0,3,3],[0,1,1,4],[0,0,0,2,2],[1,18],[0,24],[3,9],[0,0,1,6],[2,12],[0,25],[1,1,8],[0,0,0,0,5],[4,7],[0,1,2,3],[0,0,15],[1,19],[0,26],[2,13],[0,0,0,1,1,1],[3,10],[0,27]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 73 219 base := ⟨by decide,by decide,by decide,by decide,2628,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=68 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨219,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem boundLow103 : Lower 103 106 := by
  let rows : Array Nat := #[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,107,109,113,127,131,137,139,149,151]
  let base : List Nat := [103,206,288,309]
  let data : List (List Nat) := [[0,0,0,5],[1,2,3],[0,15],[26],[0,0,1,1,1],[27],[0,2,4],[1,11],[0,0,0,0,3],[28],[0,1,7],[2,8],[0,0,9],[1,1,5],[0,16],[3,6],[0,0,0,1,2],[4,4],[0,17],[1,12],[0,0,10],[2,2,2],[0,1,1,3],[29],[0,0,0,0,0,0,0],[1,13],[0,2,5],[30],[0,0,1,4],[3,7],[0,18],[1,1,1,2],[0,0,0,6],[31],[0,1,8],[32],[0,0,2,3],[1,14],[0,19],[4,5],[0,0,0,0,1,1],[2,9],[0,20],[1,3,3],[0,0,11],[33],[0,1,2,2],[34],[0,0,0,7],[1,1,6],[0,3,4],[2,10],[0,0,1,5],[0,21],[1,15],[0,0,0,0,0,2],[3,8],[0,1,1,1,1],[0,0,12],[1,2,4],[0,22],[0,0,0,1,3],[5,5],[0,2,6],[1,1,7],[0,0,13],[0,1,9],[2,2,3],[0,0,0,0,4],[1,16],[0,23],[0,0,1,1,2],[0,3,5],[1,17],[0,0,0,8],[2,11],[0,1,10],[4,6],[0,0,14],[1,1,1,3],[0,2,7],[0,0,0,0,0,0,1],[0,24],[1,2,5],[0,0,3,3],[0,1,1,4],[0,0,0,2,2],[1,18],[0,25],[3,9],[0,0,1,6],[2,12],[1,1,8],[0,0,0,0,5],[4,7],[0,1,2,3],[0,0,15],[1,19],[0,26],[2,13],[0,0,0,1,1,1],[3,10],[0,27],[1,20],[0,0,2,4],[5,6],[0,1,11],[0,0,0,0,0,3],[1,1,2,2],[0,28],[0,0,1,7],[0,2,8],[1,3,4],[0,0,0,9],[0,1,1,5],[2,14],[0,0,16],[1,21],[0,3,6],[0,0,0,0,1,2],[0,4,4],[1,1,1,1,1],[0,0,17],[2,3,3],[0,1,12],[5,7],[0,0,0,10],[1,22],[0,2,2,2],[0,0,1,1,3],[4,8],[0,29],[1,2,6],[0,0,0,0,0,0,0,0],[0,1,13],[3,11],[0,0,2,5],[1,1,9],[0,30],[0,0,0,1,4],[2,15],[0,3,7],[1,23],[0,0,18],[0,1,1,1,2],[0,0,0,0,6],[1,3,5],[0,31],[2,2,4],[0,0,1,8],[0,32],[1,1,10],[0,0,0,2,3],[0,1,14],[0,0,19],[1,2,7],[0,4,5],[3,12],[6,6],[0,2,9],[1,24],[0,0,20],[0,1,3,3],[2,16],[0,0,0,11],[1,1,1,4],[0,33],[5,8],[0,0,1,2,2],[3,13],[0,34],[1,25],[0,0,0,0,7],[2,17],[0,1,1,6],[0,0,3,4]]
  let decode (is : List Nat) := is.map (fun (j : Nat) => rows.getD j 2)
  let cols := data.map (fun is => (decode is).prod)
  have vb : Valid 103 309 base := ⟨by decide,by decide,by decide,by decide,1236,by decide⟩
  have families := family_from_products base rows data 2 (by decide) decode cols
    (fun _ => rfl) rfl vb (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have exponent : cols.length-2*rows.size=106 := by simp only [cols,List.length_map];decide +kernel
  rw [exponent] at families
  refine ⟨309,?_,families⟩
  exact fun _ _ h => prime_endpoint_lower (primeTest_sound (by decide +kernel)) (by decide) h

end OMA.CubeDyadic

namespace OMA.CubeDyadic
open OMA.S_oeis_a329733 OMA.Record329733CubePrime OMA.Record329733CubePrime.Mid
private def upperRows : List (Nat × Nat) := [(0, 0), (2, 0), (3, 1), (5, 2), (7, 3), (11, 11), (13, 14), (17, 21), (19, 26), (23, 31), (29, 38), (31, 43), (37, 48), (41, 55), (43, 60), (47, 64), (53, 72), (59, 84), (61, 85), (67, 94), (71, 101), (73, 103)]
private def lowerRows : List (Nat × Nat) := [(13, 5), (19, 12), (23, 15), (31, 23), (37, 27), (43, 35), (53, 45), (73, 68), (103, 106)]
private theorem upperSound {z : Nat × Nat} (hz : z ∈ upperRows) : a z.1 ≤ 2^z.2 := by
  simp only [upperRows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change a 0 ≤ 2^0;rw [Record329733CubeSmall.small_value (by decide)];decide
  · change a 2 ≤ 2^0;rw [Record329733CubeSmall.small_value (by decide)];decide
  · change a 3 ≤ 2^1;rw [Record329733CubeSmall.small_value (by decide)];decide
  · change a 5 ≤ 2^2;rw [Record329733CubeSmall.small_value (by decide)];decide
  · change a 7 ≤ 2^3;rw [Record329733CubeSmall.small_value (by decide)];decide
  · exact upper_11
  · exact upper_13
  · exact upper_17
  · exact upper_19
  · exact upper_23
  · exact upper_29
  · exact upper_31
  · exact upper_37
  · exact upper_41
  · exact upper_43
  · exact upper_47
  · exact upper_53
  · exact upper_59
  · exact upper_61
  · exact upper_67
  · exact upper_71
  · exact upper_73
private theorem lowerSound {z : Nat × Nat} (hz : z ∈ lowerRows) : 2^z.2 ≤ a z.1 := by
  simp only [lowerRows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lower_count boundLow13
  · exact lower_count boundLow19
  · exact lower_count boundLow23
  · exact lower_count boundLow31
  · exact lower_count boundLow37
  · exact lower_count boundLow43
  · exact lower_count boundLow53
  · exact lower_count boundLow73
  · exact lower_count boundLow103
private def pick (n : Nat) : Nat × Nat :=
  if n ≤ 10 then (13,5) else if n ≤ 12 then (19,12) else if n ≤ 16 then (23,15)
  else if n ≤ 18 then (31,23) else if n ≤ 22 then (37,27) else if n ≤ 28 then (43,35)
  else if n ≤ 36 then (53,45) else if n ≤ 52 then (73,68) else (103,106)

private def bound (k : Nat) : Nat := ((upperRows.find? (fun z => z.1==k)).getD (0,0)).2

set_option maxRecDepth 10000 in
private theorem score : ∀ n : Fin 75, 7 ≤ n.val →
    pick n ∈ lowerRows ∧ n.val < (pick n).1 ∧ (pick n).1 < 2*n.val ∧
    ∀ k : Fin 75, k.val ≤ n.val → (k.val=0 ∨ k.val.Prime) →
      (k.val,bound k) ∈ upperRows ∧ bound k < (pick n).2 := by decide +kernel

/-- A strict record occurs at an odd prime between n and 2n for every n ≥ 2. -/
theorem odd_prime_record_in_every_dyadic_interval {n : Nat} (hn : 2 ≤ n) :
    ∃ j, n < j ∧ j < 2*n ∧ j.Prime ∧ j ≠ 2 ∧ ∀ i < j, a i < a j := by
  classical
  by_cases large : 75 ≤ n
  · obtain ⟨j,lo,hi,hp,odd,rec,_⟩ := odd_prime_record_between_75 large
    exact ⟨j,lo,hi,hp,odd,rec⟩
  by_cases tiny : n < 7
  · have seed (p : Nat) (hp : p.Prime) (h10 : p ≤ 10) (two : p ≠ 2) (lo : n < p) (hi : p < 2*n) :
        ∃ j, n < j ∧ j < 2*n ∧ j.Prime ∧ j ≠ 2 ∧ ∀ i < j, a i < a j :=
      ⟨p,lo,hi,hp,two,(Record329733CubeSmall.small_records h10).mpr (Or.inr ⟨hp,two⟩)⟩
    by_cases h : n < 3
    · exact seed 3 (by decide) (by decide) (by decide) (by omega) (by omega)
    by_cases h : n < 5
    · exact seed 5 (by decide) (by decide) (by decide) (by omega) (by omega)
    exact seed 7 (by decide) (by decide) (by decide) (by omega) (by omega)
  let z := pick n
  obtain ⟨data,_,last,lowers⟩ := score ⟨n,by omega⟩ (by change 7 ≤ n;omega)
  have atp : 2^z.2 ≤ a z.1 := lowerSound data
  let P (j : Nat) := 2^z.2 ≤ a j
  have ex : ∃ j, P j := ⟨z.1,atp⟩
  let j := Nat.find ex
  have hit : 2^z.2 ≤ a j := Nat.find_spec ex
  have before : j ≤ z.1 := Nat.find_min' ex atp
  have rec_at : ∀ i < j, a i < a j := by
    intro i hi
    have miss : ¬P i := Nat.find_min ex hi
    dsimp [P] at miss
    omega
  have records := OMA.solution
  have status := records j rec_at
  have c : j=0 ∨ j.Prime := status.imp id (fun h => h.1)
  have lo : n < j := by
    by_contra! small
    have u := lowers ⟨j,by omega⟩ small c
    have up : a j ≤ 2^(bound j) := upperSound u.1
    have below : (2:Nat)^(bound j) < 2^z.2 := Nat.pow_lt_pow_right (by decide) u.2
    omega
  obtain hz|⟨hq,odd⟩ := status
  · omega
  · exact ⟨j,lo,lt_of_le_of_lt before last,hq,odd,rec_at⟩

end OMA.CubeDyadic
