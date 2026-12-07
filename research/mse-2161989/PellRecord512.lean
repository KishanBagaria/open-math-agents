import PellRecordCofactors
import Mathlib.NumberTheory.Pell

namespace OMA.PellRecordClassification
open OMA.S_mse_2161989 OMA.PellBench

theorem record_cofactor_gt_512 {s q k m : ℕ} (hq : q.Prime) (big : 226153980≤f s)
    (eq : f s=q^(k+1)*m) (strict : ∀ n<s, ¬IsSquare n → f n<f s) : 512<m := by
  by_contra! b
  have mp : 0<m := by
    by_contra! bad
    rw [show m=0 by omega,mul_zero] at eq
    omega
  have cutoff := bounded_cofactor_records (h:=9) hq mp b eq strict
  norm_num at cutoff
  let S := {b : ℕ | 0<b ∧ IsSquare (s*b^2+1)}
  have ne : S.Nonempty := by
    by_contra! h
    change 226153980≤sInf S at big
    rw [h,Nat.sInf_empty] at big
    omega
  obtain ⟨x,hx⟩ := (Nat.sInf_mem (s:=S) ne).2
  change s*(f s)^2+1=x*x at hx
  have sx : 0<s := by
    by_contra! zero
    have zz : s=0 := by omega
    have v : f 0≤1 := Nat.sInf_le (show 1∈{b : ℕ | 0<b ∧ IsSquare (0*b^2+1)} from ⟨by decide,1,by decide⟩)
    rw [zz] at big
    omega
  have norm : x^2=s*(f s)^2+1 := by simpa only [pow_two] using hx.symm
  have cf := cofactor_bound (k:=k) (m:=m) hq sx mp (eq ▸ norm)
  rw [←eq] at cf
  have m4 := Nat.pow_le_pow_left b 4
  have cap := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right cutoff 1)) m4
  have bound := cf.trans cap
  norm_num at bound
  nlinarith
end OMA.PellRecordClassification

namespace OMA.PellRecordClassification
open OMA.S_mse_2161989

/-- The negative-Pell certificates below are adapted from @ordinarybob's
upstream reduction mse-2161989.R2, PR #135044. -/
private theorem minimum_mem {d : ℕ} (hd : 0 < d) (hns : ¬ IsSquare d) :
    0 < f d ∧ IsSquare (d * (f d)^2 + 1) := by
  obtain ⟨unit, _, positive⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show (0 : ℤ) < d by exact_mod_cast hd) (fun h => hns (Int.isSquare_natCast_iff.mp h))
  apply Nat.sInf_mem (s := {c : ℕ | 0 < c ∧ IsSquare (d * c^2 + 1)})
  refine ⟨unit.y.toNat, by omega, Int.isSquare_natCast_iff.mp ⟨unit.x, ?_⟩⟩
  push_cast
  rw [Int.toNat_of_nonneg positive.le, ← sq, unit.prop_x, add_comm]

private theorem finite_exclusion (d shift limit : ℕ)
    (checked : ∀ j : Fin limit, j.val = 0 ∨ ¬ IsSquare ((d : ℤ) * (j.val : ℤ)^2 - shift))
    {t : ℤ} (pos : 0 < t) (small : t < limit) : ¬ IsSquare ((d : ℤ) * t^2 - shift) := by
  let idx : Fin limit := ⟨t.toNat, by omega⟩
  have coe : (idx.val : ℤ) = t := Int.toNat_of_nonneg pos.le
  rcases checked idx with zero | notSquare
  · have : t.toNat = 0 := zero
    omega
  · simpa only [coe] using notSquare

private theorem negative_seed {d a b : ℕ} (hp : d.Prime) (hb : 0 < b)
    (hn : a^2 + 1 = d * b^2)
    (least : ∀ t : ℤ, 0 < t → t < b → ¬ IsSquare ((d : ℤ) * t^2 - 1)) : 2*a*b ≤ f d := by
  obtain ⟨pos, x, eqx⟩ := minimum_mem hp.pos hp.prime.not_isSquare
  let y : ℤ := f d
  have posy : 0 < y := by dsimp only [y]; exact_mod_cast pos
  have norm : (a : ℤ)^2 + 1 = (d : ℤ) * (b : ℤ)^2 := by exact_mod_cast hn
  have eqn : (x : ℤ)^2 = (d : ℤ)*y^2 + 1 := by
    dsimp only [y]
    exact_mod_cast (show x^2 = d * (f d)^2 + 1 by simpa [sq] using eqx.symm)
  by_contra! tooSmall
  have small : y < 2*(a : ℤ)*b := by dsimp only [y]; exact_mod_cast tooSmall
  have energy : ((b : ℤ)*x)^2 - ((a : ℤ)*y)^2 = (b : ℤ)^2 + y^2 := by
    linear_combination (b : ℤ)^2 * eqn - y^2 * norm
  have gt : ((a : ℤ)*y)^2 < ((b : ℤ)*x)^2 := by
    have bypos : (0 : ℤ) < (b : ℤ)^2 := by positivity
    linarith only [energy, bypos, sq_nonneg y]
  have lower : 0 < (b : ℤ)*x - a*y :=
    sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp gt)
  have delta : ((a : ℤ)*y+b)^2 - ((b : ℤ)*x)^2 = y*(2*a*b-y) := by linear_combination -energy
  have prod := mul_pos posy (sub_pos.mpr small)
  have lt : ((b : ℤ)*x)^2 < ((a : ℤ)*y+b)^2 := by linarith only [prod, delta]
  have upper : (b : ℤ)*x - a*y < b := by
    have := (sq_lt_sq₀ (by positivity) (by positivity)).mp lt
    linarith only [this]
  apply least _ lower upper
  refine ⟨(a : ℤ)*x - d*b*y, ?_⟩
  rw [← sq]
  linear_combination -((a : ℤ)^2-d*(b : ℤ)^2) * eqn - norm

private theorem lower61 : 226153980 ≤ f 61 := by
  apply negative_seed (a := 29718) (b := 3805) (by decide) (by decide) (by decide)
  intro t pos bound
  rintro ⟨root, eqroot⟩
  let v := |root|
  have vpos : 0 ≤ v := abs_nonneg _
  have norm : v^2 = 61*t^2 - 1 := by
    rw [show v^2 = root^2 from sq_abs root]
    simpa [sq] using eqroot.symm
  have energy : (453*t)^2 - (58*v)^2 = 5*t^2 + 58^2 := by linear_combination -58^2 * norm
  have gap : (58*v)^2 - (453*t-21)^2 = (3805-t)*(5*t-1) := by linear_combination 58^2 * norm
  have lo : 0 < 453*t-58*v := by
    have hsq : (58*v)^2 < (453*t)^2 := by nlinarith only [energy, sq_nonneg t]
    exact sub_pos.mpr ((sq_lt_sq₀ (by positivity) (by positivity)).mp hsq)
  have prod : 0 < (3805-t)*(5*t-1) := mul_pos (by omega) (by omega)
  have hi : 453*t-58*v < 21 := by
    have hsq : (453*t-21)^2 < (58*v)^2 := by linarith only [gap, prod]
    have := (sq_lt_sq₀ (by omega) (by positivity)).mp hsq
    omega
  apply finite_exclusion 61 5 21 (by decide +kernel) lo hi
  refine ⟨453*v-3538*t, ?_⟩
  rw [← sq]
  linear_combination -5 * norm

private def prefixValue (n : ℕ) : ℕ := #[0,0,2,1,0,4,2,3,1,0,6,3,2,180,4,1,0,8,4,39,2,12,42,5,1,0,10,5,24,1820,2,273,3,4,6,1,0,12,6,4,3,320,2,531,30,24,3588,7,1,0,14,7,90,9100,66,12,2,20,2574,69,4][n]!

private theorem short_minimum {d y : ℕ} (hd : 0<d) (hy : 0<y) (square : IsSquare (d*y^2+1))
    (short : ∀ t : ℕ, 0<t → t<y → 2*t^2≤y → ¬IsSquare (d*t^2+1)) : f d=y := by
  let S := {b : ℕ | 0<b ∧ IsSquare (d*b^2+1)}
  have yS : y∈S := ⟨hy,square⟩
  have minimal := Nat.sInf_mem (s:=S) ⟨_,yS⟩
  change 0<f d ∧ IsSquare (d*(f d)^2+1) at minimal
  apply le_antisymm (Nat.sInf_le yS)
  by_contra! low
  obtain ⟨a,aa⟩ := minimal.2
  obtain ⟨z,zz⟩ := square
  have ap : 0<a := by nlinarith
  have zp : 0<z := by nlinarith
  have eq1 : (a:ℤ)^2-(d:ℤ)*(f d)^2=1 := by
    zify at aa
    nlinarith
  have eq2 : (z:ℤ)^2-(d:ℤ)*y^2=1 := by
    zify at zz
    nlinarith
  have gap := OMA.PellBench.next_gap (d:=(d:ℤ)) (x:=(a:ℤ)) (y:=((f d:ℕ):ℤ)) (z:=(z:ℤ)) (w:=(y:ℤ))
    (by exact_mod_cast hd) (by exact_mod_cast ap) (by exact_mod_cast minimal.1)
    (by exact_mod_cast zp) (by exact_mod_cast low) eq1 eq2 (by
      intro u v hu hv h
      lift u to ℕ using (by omega : 0≤u)
      lift v to ℕ using (by omega : 0≤v)
      apply Int.ofNat_le.mpr
      apply Nat.sInf_le (s:=S)
      refine ⟨by omega,u,?_⟩
      zify
      nlinarith)
  have g : 2*a*f d≤y := by exact_mod_cast gap
  have fa : f d≤a := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
    nlinarith [Nat.mul_le_mul_right ((f d)^2) (show 1≤d by omega)]
  apply short _ minimal.1 low _ minimal.2
  nlinarith [Nat.mul_le_mul_right (f d) fa]

private theorem prefix_value (n : Fin 61) (ns : ¬IsSquare n.val) : f n.val=prefixValue n.val := by
  have cert : ∀ j : Fin 61, ¬IsSquare j.val →
      (0<prefixValue j.val ∧ IsSquare (j.val*(prefixValue j.val)^2+1)) ∧ prefixValue j.val≤9100 ∧
      ∀ i : Fin 68, (0 : ℕ) < i.val → i.val<prefixValue j.val → ¬IsSquare (j.val*i.val^2+1) := by decide +kernel
  obtain ⟨⟨pos,ok⟩,limit,short⟩ := cert n ns
  have np : 0<n.val := by
    by_contra! h
    apply ns
    exact ⟨0,by omega⟩
  apply short_minimum np pos ok
  intro t ht tiny twice
  exact short ⟨t,by nlinarith⟩ ht tiny

theorem records_with_cofactor_at_most_512 (s : ℕ) :
    (¬IsSquare s ∧ (∃ q k m : ℕ, q.Prime ∧ m≤512 ∧ f s = q^(k+1)*m) ∧
      ∀ n<s, ¬IsSquare n → f n<f s) ↔ s∈([2,5,10,13,29,46,53] : List ℕ) := by
  constructor
  · rintro ⟨ns,⟨q,k,m,hq,hm,fac⟩,strict⟩
    by_cases small : s<61
    · let j : Fin 61 := ⟨s,small⟩
      have rs : ∀ i : Fin 61, i.val<j.val → ¬IsSquare i.val → prefixValue i.val<prefixValue j.val := by
        intro i lt ns'
        simpa only [←prefix_value i ns',←prefix_value j ns] using strict i.val lt ns'
      have cert : ∀ j : Fin 61, ¬IsSquare j.val →
          (∀ i : Fin 61, i.val<j.val → ¬IsSquare i.val → prefixValue i.val<prefixValue j.val) →
          j.val∈([2,5,10,13,29,46,53] : List ℕ) := by decide +kernel
      exact cert j ns rs
    · have big : 226153980≤f s := by
        by_cases e : s=61
        · simpa only [e] using lower61
        · exact lower61.trans (strict 61 (by omega) (by decide +kernel)).le
      have := record_cofactor_gt_512 hq big fac strict
      omega
  · intro cases
    have small : s<61 := by simp at cases; omega
    let j : Fin 61 := ⟨s,small⟩
    have cert : ∀ j : Fin 61, j.val∈([2,5,10,13,29,46,53] : List ℕ) →
        ¬IsSquare j.val ∧
        (∃ q : Fin 30, ∃ k : Fin 5, q.val.Prime ∧
          prefixValue j.val=q.val^(k.val+1)*(prefixValue j.val/q.val^(k.val+1)) ∧
          prefixValue j.val/q.val^(k.val+1)≤512) ∧
        ∀ i : Fin 61, i.val<j.val → ¬IsSquare i.val → prefixValue i.val<prefixValue j.val := by decide +kernel
    obtain ⟨ns,⟨q,k,hq,fac,mle⟩,rs⟩ := cert j cases
    have v := prefix_value j ns
    refine ⟨ns,⟨q,k,_,hq,mle,v.trans fac⟩,?_⟩
    intro n lt nonsq
    let i : Fin 61 := ⟨n,by omega⟩
    exact (prefix_value i nonsq).trans_lt ((rs i lt nonsq).trans_eq v.symm)
end OMA.PellRecordClassification
