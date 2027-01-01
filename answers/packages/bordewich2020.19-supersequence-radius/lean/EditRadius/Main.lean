module

public import EditRadius.Transfer
public import EditRadius.CenterCost

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem center_iff {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem center_alphabet {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (lengthOK : ℕ → Prop) (bounds : ∀ i, b i ≤ r)
    (alphabet : ∀ i, inside A (T i)) (ha : A.Nonempty) (C : Finset I) (hc : t < C.card) :
    searches T b t r A lengthOK C ↔
      ∃ X, inside A X ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

end EditRadius
