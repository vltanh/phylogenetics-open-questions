import PhylogeneticNumber.Model

open scoped BigOperators
open Finset

namespace PhylogeneticNumber

theorem componentSum {n r : ℕ} (T : Tree n) (value : Vertex n → Fin r) :
    (∑ s, componentCount T value s) = (changing T value).card + 1 := by
  sorry

theorem binaryLengthBound {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (ℓ : ℕ) (positive : 1 ≤ ℓ) (cap : binaryCap T code ℓ) :
    (∑ e, hamming (code (T.parent e)) (code e.succ)) ≤ k * (2 * ℓ - 1) := by
  sorry

theorem saturatedProjection {n k : ℕ} (T : Tree n) (code : Vertex n → Code k)
    (P : Finset (Code k)) (ℓ : ℕ) (positive : 1 ≤ ℓ)
    (size : P.card = k * (2 * ℓ - 1) + 1)
    (present : ∀ p ∈ P, ∃ v, code v = p)
    (cap : binaryCap T code ℓ) : saturated T code P := by
  sorry

theorem distinctWitnessesBound {n : ℕ} {A I : Type*} [DecidableEq A] [Fintype I]
    (T : Tree n) (value : Vertex n → A) (s : A) (witness : I → Vertex n)
    (same : ∀ i, value (witness i) = s)
    (separate : ∀ i j, i ≠ j → ¬ connectedWithin T value s (witness i) (witness j)) :
    Fintype.card I ≤ componentCount T value s := by
  sorry

theorem markerWitnessObstruction {n k : ℕ} (T : Tree n) (value : Vertex n → Fin 3)
    (visited marked : Finset (Code k)) (ℓ : ℕ)
    (long : 2 * ℓ + 1 ≤ visited.card) (markCap : marked.card ≤ ℓ)
    (witness : ↥(visited \ marked) → Vertex n)
    (stateTwo : ∀ i, value (witness i) = 2)
    (separate : ∀ i j, i ≠ j → ¬ connectedWithin T value 2 (witness i) (witness j)) :
    ℓ < componentCount T value 2 := by
  sorry

end PhylogeneticNumber
