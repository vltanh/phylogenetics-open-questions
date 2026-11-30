import Mathlib

namespace LogCharacters

def UniqueMP {Tree : Type*} (score : Tree → ℕ) (T : Tree) : Prop :=
  ∀ U : Tree, U ≠ T → score T < score U

theorem row_bound {X Tree : Type*} [DecidableEq X] {k r : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) :
    S.card ≤ r ^ k := by
  sorry

theorem cherry_row_bound {X Tree : Type*} [DecidableEq X] {k r n c : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) (hcard : S.card = n - c) :
    n - c ≤ r ^ k := by
  sorry

end LogCharacters
