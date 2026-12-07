import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace OMA.ChenMass

/-- Multiplication gives the same number of preimages to every admissible
product in a finite group, including a product restricted by several tests. -/
def productTestEquiv {G : Type} [Group G] (P : G → Prop) :
    {w : G × G // P (w.1*w.2)} ≃ G × {z : G // P z} where
  toFun w := (w.1.1,⟨w.1.1*w.1.2,w.2⟩)
  invFun w := ⟨(w.1,w.1⁻¹*w.2.1),by simpa using w.2.2⟩
  left_inv w := by ext <;> simp
  right_inv w := by ext <;> simp

theorem product_test_card {G : Type} [Group G] [Fintype G] (P : G → Prop) [DecidablePred P] :
    Fintype.card {w : G × G // P (w.1*w.2)} =
      Fintype.card G * Fintype.card {z : G // P z} := by
  rw [Fintype.card_congr (productTestEquiv P), Fintype.card_prod]

theorem allowed_pairs (p : ℕ) [Fact p.Prime] (c : (ZMod p)ˣ) :
    Fintype.card {w : (ZMod p)ˣ × (ZMod p)ˣ // w.1*w.2≠c} = (p-1)*(p-2) := by
  rw [product_test_card (fun z => z ≠ c), ZMod.card_units,
      Fintype.card_subtype_compl (fun z => z=c)]
  simp [Nat.totient_prime (Fact.out : p.Prime),Nat.sub_sub]

end OMA.ChenMass
