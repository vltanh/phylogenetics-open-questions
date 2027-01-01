module

public import EditRadius.Distance
public import EditRadius.Slide

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem arrange {q : ℕ} (U A : Fin q → Word) (E : ℕ) (X : Word)
    (Z : (Fin q → ℕ) → Word) (h : Layout U A univ X Z) :
    (∀ c, lev X (restrictTo Z E c) ≤ penalty (gapFee U A E) c) ∧
    (∀ c e, lev (restrictTo Z E c) (restrictTo Z E e) ≤ travel (jump U E) c e) := by
  sorry

end EditRadius
