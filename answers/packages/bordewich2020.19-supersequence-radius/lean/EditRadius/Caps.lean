module

public import EditRadius.Length
public import EditRadius.Main

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem supersequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, (T i).length ≤ L) (hi : ∀ i, L - (T i).length ≤ r) :
    searches T (fun i => L - (T i).length) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ X.length ≤ L ∧ ∀ i, (T i).Sublist X := by
  sorry

theorem subsequence_search {I : Type} [Fintype I] (T : I → Word) (A : Finset ℕ) (i₀ : I)
    (L r : ℕ) (ha : A.Nonempty) (ht : ∀ i, inside A (T i))
    (lo : ∀ i, L ≤ (T i).length) (hi : ∀ i, (T i).length - L ≤ r) :
    searches T (fun i => (T i).length - L) 0 r A (fun n => n = L) {i₀} ↔
      ∃ X : Word, inside A X ∧ L ≤ X.length ∧ ∀ i, X.Sublist (T i) := by
  sorry

end EditRadius
