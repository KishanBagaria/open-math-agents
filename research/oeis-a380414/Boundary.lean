import Endpoint

namespace OMA.Xausa
open OMA.S_oeis_a380414

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private theorem first16 : num 0 30=16 := by decide +kernel

theorem at_1109 : inner 1109 (1109-16)=198 := by
  apply at_endpoint 30 8438 1109 16 198 first16 <;> decide +kernel

theorem at_1110 : inner 1110 (1110-16)=104 := by
  apply at_endpoint 30 8472 1110 16 104 first16 <;> decide +kernel

theorem at_1141 : inner 1141 (1141-16)=80 := by
  apply at_endpoint 30 8718 1141 16 80 first16 <;> decide +kernel

private theorem depth15 {n z : ℕ} (hn : 16≤n) (h : inner n (n-16)=z) :
    inner n (n-15)=phi (29+z) := by
  rw [phi_eq]
  have e : n-16+1 = n-15 := by omega
  conv_lhs => rw [←e,inner]
  rw [show n-(n-16+1)=15 by omega,h,first_eq (by decide : 15<20)]
  rfl

theorem boundary_depths :
    inner 1109 (1109-15)=226 ∧ inner 1110 (1110-15)=108 ∧ inner 1141 (1141-15)=108 ∧
    a 1109=8 ∧ a 1110=4 ∧ a 1141=4 := by
  have x := depth15 (by decide) at_1109
  have y := depth15 (by decide) at_1110
  have z := depth15 (by decide) at_1141
  have h₁ : phi (29+198)=226 := by decide +kernel
  have h₂ : phi (29+104)=108 := by decide +kernel
  have h₃ : phi (29+80)=108 := by decide +kernel
  rw [h₁] at x; rw [h₂] at y; rw [h₃] at z
  refine ⟨x,y,z,?_,?_,?_⟩ <;>
    rw [←prefix_inner _ 15 (by decide), ←compute_eq (by decide : 15≤20)]
  · rw [x]; decide +kernel
  · rw [y]; decide +kernel
  · rw [z]; decide +kernel

end OMA.Xausa
