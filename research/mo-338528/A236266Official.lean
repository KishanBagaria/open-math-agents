import OMAStatements.S_mo_338528
import A236266AngularGrowth

namespace OMA.Angular

/-- A236266 exceeds 31n/30 at arbitrarily large indices. -/
theorem a236266_above (N : Nat) :
    ∃ i, N ≤ i ∧ 31 * i < 30 * OMA.S_mo_338528.u i := by
  refine recursion_growth OMA.S_mo_338528.u (fun P => sInf {m : Nat | P m}) ?_ ?_ N
  · intro P h
    exact Nat.sInf_mem (s := {m : Nat | P m}) h
  · intro n
    rw [OMA.S_mo_338528.u]

end OMA.Angular
