import ReflectionExtra

namespace OMA.FourReflection
open Finset

/-- A failure at a particular numerator forces success at each representative
of its reflected residue. This extracts the necessary condition for the
remaining cases in the greedy recurrence. -/
theorem mirror_after_failure {u M v : Nat} (hp : 0<M) (divides : u∣M)
    (cop : Nat.Coprime u v) {ok : Nat → Prop} (failure : ¬ok v)
    (paired : ∀ r, r<M → Nat.Coprime u r →
      (∀ k, ok (r+k*M)) ∨ (∀ k, ok (M-r+k*M))) :
    ∀ k, ok (M-(v%M)+k*M) := by
  obtain ⟨s,hs⟩ := divides
  have restore : v%M+(v/M)*M=v := by simpa [Nat.mul_comm] using Nat.mod_add_div v M
  have contact : v%M+((v/M)*s)*u=v := by
    calc v%M+((v/M)*s)*u=v%M+(v/M)*M := by rw [Nat.mul_assoc,show s*u=M by simpa [Nat.mul_comm] using hs.symm]
         _ = v := restore
  have rc : Nat.Coprime u (v%M) := by
    have hc : Nat.Coprime u (v%M+((v/M)*s)*u) := by rwa [contact]
    simpa only [Nat.coprime_add_mul_right_right] using hc
  rcases paired (v%M) (Nat.mod_lt _ hp) rc with pos|neg
  · exact (failure (restore ▸ pos (v/M))).elim
  · exact neg

theorem four_mirror_after_failure {u v : Nat} (hu : 1<u) (evenu : 2∣u)
    (cop : Nat.Coprime u v) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    C (4*u) (4*v) < 2*C u v+2*C (4*u) v →
      ∀ k, let w := u-v%u+k*u
           2*C u w+2*C (4*u) w+2≤C (4*u) (4*w) := by
  dsimp only
  intro failure
  apply mirror_after_failure (M:=u) (v:=v) (u:=u) (by omega) (dvd_refl _) cop
    (ok:=fun z => 2*((range z).filter (Nat.Coprime u)).card+
      2*((range z).filter (Nat.Coprime (4*u))).card+2 ≤
      ((range (4*z)).filter (Nat.Coprime (4*u))).card)
  · omega
  · exact fun r hr cp => four_residue_pair_official hu hr evenu cp

theorem six_mirror_after_failure {u v : Nat} (hu : 1<u) (odd : ¬2∣u) (three : 3∣u)
    (cop : Nat.Coprime u v) :
    let C := fun (m t : Nat) => ((range t).filter (Nat.Coprime m)).card
    C (6*u) (6*v) < 2*C u v+2*C (6*u) v →
      ∀ k, let w := 6*u-v%(6*u)+k*(6*u)
           2*C u w+2*C (6*u) w+1≤C (6*u) (6*w) := by
  dsimp only
  intro failure
  apply mirror_after_failure (M:=6*u) (v:=v) (u:=u) (by omega) (Nat.dvd_mul_left _ _) cop
    (ok:=fun z => 2*((range z).filter (Nat.Coprime u)).card+
      2*((range z).filter (Nat.Coprime (6*u))).card+1 ≤
      ((range (6*z)).filter (Nat.Coprime (6*u))).card)
  · omega
  · exact fun r hr cp => six_residue_pair hu hr cp odd three

end OMA.FourReflection
