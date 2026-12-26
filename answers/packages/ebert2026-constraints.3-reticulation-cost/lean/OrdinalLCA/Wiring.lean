module

public import OrdinalLCA.Cell

open scoped Classical Topology

@[expose] public noncomputable section

namespace OrdinalLCA

open Finset

namespace Cell

variable {w i j : ℕ}

set_option maxHeartbeats 600000 in
lemma parents (hw : 0 < w) (hj : 0 < j) (h : j ≤ span w) :
    (¬ hybrid w j ∧ ∃ a, ∀ i, arc w i j ↔ i = a) ∨
    (hybrid w j ∧ ∃ a b, a ≠ b ∧ ∀ i, arc w i j ↔ i = a ∨ i = b) := by
  unfold span at h
  split at h
  · left
    exact ⟨by unfold hybrid; omega, 0, fun i => by unfold arc; omega⟩
  let r := w - 2
  by_cases h0 : j ≤ r
  · left
    exact ⟨by unfold hybrid; omega, j-1, fun i => by unfold arc; omega⟩
  by_cases h1 : j ≤ 2*r+1
  · left
    exact ⟨by unfold hybrid; omega, j-r-1, fun i => by unfold arc; omega⟩
  by_cases h2 : j = 2*r+2
  · left
    exact ⟨by unfold hybrid; omega, r, fun i => by unfold arc; omega⟩
  by_cases h3 : j = 2*r+3
  · right
    exact ⟨by unfold hybrid; omega, r+1, r+2, by omega, fun i => by unfold arc; omega⟩
  by_cases h4 : j ≤ 4*r+3
  · by_cases ho : j % 2 = 1
    · right
      exact ⟨by unfold hybrid; omega, (j+1)/2, j-1, by omega, fun i => by unfold arc; omega⟩
    · left
      exact ⟨by unfold hybrid; omega, j-1, fun i => by unfold arc; omega⟩
  by_cases h5 : j ≤ 5*r+5
  · left
    exact ⟨by unfold hybrid; omega, j-3*r-3, fun i => by unfold arc; omega⟩
  by_cases h6 : j < 6*r+6
  · left
    exact ⟨by unfold hybrid; omega, 2*j-8*r-8, fun i => by unfold arc; omega⟩
  left
  exact ⟨by unfold hybrid; omega, 4*r+3, fun i => by unfold arc; omega⟩

set_option maxHeartbeats 600000 in
lemma children (hw : 0 < w) (hi : i < boundary w) :
    (hybrid w i ∧ ∃ a, ¬ hybrid w a ∧ ∀ j, arc w i j ↔ j = a) ∨
    (¬ hybrid w i ∧ ∃ a b, a ≠ b ∧ ¬ hybrid w a ∧
      ((boundary w ≤ a ∧ a < span w) ∨ ¬ hybrid w b) ∧ ∀ j, arc w i j ↔ j = a ∨ j = b) := by
  unfold boundary at hi
  split at hi
  · right
    exact ⟨by unfold hybrid; omega, 1, 2, by omega, by unfold hybrid; omega,
      .inr (by unfold hybrid; omega), fun j => by unfold arc; omega⟩
  let r := w-2
  by_cases h0 : i < r
  · right
    exact ⟨by unfold hybrid; omega, i+1, i+r+1, by omega, by unfold hybrid; omega,
      .inr (by unfold hybrid; omega), fun j => by unfold arc; omega⟩
  by_cases h1 : i = r
  · right
    exact ⟨by unfold hybrid; omega, 2*r+1, 2*r+2, by omega, by unfold hybrid; omega,
      .inr (by unfold hybrid; omega), fun j => by unfold arc; omega⟩
  by_cases h2 : i = r+1
  · right
    exact ⟨by unfold hybrid; omega, i+3*r+3, 2*r+3, by omega, by unfold hybrid; omega,
      .inl (by unfold boundary span; split_ifs; omega), fun j => by unfold arc; omega⟩
  by_cases h3 : i ≤ 2*r+2
  · right
    exact ⟨by unfold hybrid; omega, i+3*r+3, 2*i-1, by omega, by unfold hybrid; omega,
      .inl (by unfold boundary span; split_ifs; omega), fun j => by unfold arc; omega⟩
  by_cases h4 : i = 4*r+3
  · left
    exact ⟨by unfold hybrid; omega, 6*r+6, by unfold hybrid; omega, fun j => by unfold arc; omega⟩
  by_cases h5 : i % 2 = 1
  · left
    exact ⟨by unfold hybrid; omega, i+1, by unfold hybrid; omega, fun j => by unfold arc; omega⟩
  right
  exact ⟨by unfold hybrid; omega, (8*r+8+i)/2, i+1, by omega, by unfold hybrid; omega,
    .inl (by unfold boundary span; split_ifs; omega), fun j => by unfold arc; omega⟩

end Cell
end OrdinalLCA
