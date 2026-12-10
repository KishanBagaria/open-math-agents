import Xausa

namespace OMA.Xausa
open OMA.S_oeis_a380414

/-- Additional outer levels restrict the image on even continuations. -/
theorem prefix_image_nested {k l : ℕ} (hk : 1 ≤ k) (hl : k ≤ l) (z : ℕ) (hz : Even z) :
    ∃ y : ℕ, Even y ∧ applyPrefix k y = applyPrefix l z := by
  induction l, hl using Nat.le_induction generalizing z with
  | base => exact ⟨z,hz,rfl⟩
  | succ l hl ih =>
    have hq := q_mono (show 0 < l by omega)
    rw [q_zero] at hq
    exact ih ((q l + z).totient) (Nat.totient_even (by omega))

private def witness20 : ℕ → ℕ
  | 4 => 6
  | 6 => 1
  | 8 => 0
  | 12 => 523
  | 16 => 783
  | 18 => 4524
  | 20 => 955
  | 22 => 1651
  | 24 => 2473
  | 28 => 4870
  | 30 => 6051
  | 32 => 3198
  | 36 => 2458
  | 40 => 4720
  | 42 => 3484
  | 48 => 6055
  | 52 => 16336
  | 54 => 3739
  | 60 => 10015
  | 64 => 8758
  | 72 => 5074
  | 80 => 10585
  | 88 => 17221
  | 92 => 17305
  | 96 => 22734
  | 100 => 16021
  | _ => 0

set_option maxRecDepth 8192 in
private theorem witness_check :
    sixLevelImage.all (fun t => compute 20 (2 * witness20 t) == t) = true := by decide +kernel

/-- The exact image through 100 stays constant at every depth from six to twenty. -/
theorem image_six_through_twenty {k t : ℕ} (lo : 6 ≤ k) (hi : k ≤ 20) (ht : t ≤ 100) :
    (∃ z : ℕ, Even z ∧ applyPrefix k z = t) ↔ t ∈ sixLevelImage := by
  constructor
  · rintro ⟨z, hz, out⟩
    obtain ⟨y,hy,he⟩ := prefix_image_nested (by decide : 1 ≤ 6) lo z hz
    exact (six_level_image ht).mp ⟨y,hy,he.trans out⟩
  · intro h
    have he := beq_iff_eq.mp (List.all_eq_true.mp witness_check t h)
    rw [compute_eq (by decide : 20 ≤ 20)] at he
    obtain ⟨y,hy,eq⟩ := prefix_image_nested (by omega : 1 ≤ k) hi (2*witness20 t) (even_two_mul _)
    exact ⟨y,hy,eq.trans he⟩

end OMA.Xausa
