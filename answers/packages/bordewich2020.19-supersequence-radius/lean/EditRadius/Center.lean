module

public import EditRadius.Feasible

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem center_search {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t : ℕ)
    (P : Grid) (r : ℕ) (W : Word) (A : Finset ℕ) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hw : inside A W) (hc : ∀ i, cuts P r W A (T i)) :
    accepts T b t P r W A lengthOK ↔
      ∃ X, lev W X ≤ r ∧ lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

theorem center_any {I : Type} [Fintype I] (T : I → Word) (b : I → ℕ) (t r : ℕ)
    (A : Finset ℕ) (P : I → Grid) (lengthOK : ℕ → Prop)
    (bounds : ∀ i, b i ≤ r) (alphabet : ∀ i, inside A (T i))
    (ha : A.Nonempty) (hc : ∀ i j, cuts (P i) r (T i) A (T j))
    (C : Finset I) (hcand : t < C.card) :
    (∃ i ∈ C, accepts T b t (P i) r (T i) A lengthOK) ↔
      ∃ X, lengthOK X.length ∧ (failed T b X).card ≤ t := by
  sorry

end EditRadius
