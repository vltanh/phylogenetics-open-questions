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
  classical
  let f : ↥S → Fin k → Fin r := fun x => row x.val
  have hf : Function.Injective f := by
    intro x y h
    by_contra hn
    have hv : x.val ≠ y.val := fun he => hn (Subtype.ext he)
    have ht := hsep x.val x.property y.val y.property hv
    have hs : score T < score (swap x.val y.val T) := hu _ ht
    have he : score (swap x.val y.val T) = score T :=
      hinv x.val y.val h
    exact (ne_of_lt hs) he.symm
  have hc := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_fun] using hc

theorem cherry_row_bound {X Tree : Type*} [DecidableEq X] {k r n c : ℕ}
    (S : Finset X) (row : X → (Fin k → Fin r))
    (score : Tree → ℕ) (T : Tree) (swap : X → X → Tree → Tree)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → swap x y T ≠ T)
    (hinv : ∀ x y, row x = row y → score (swap x y T) = score T)
    (hu : UniqueMP score T) (hcard : S.card = n - c) :
    n - c ≤ r ^ k := by
  rw [← hcard]
  exact row_bound S row score T swap hsep hinv hu

end LogCharacters
