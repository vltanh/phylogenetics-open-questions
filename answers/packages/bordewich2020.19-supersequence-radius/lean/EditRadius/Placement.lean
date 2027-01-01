module

public import EditRadius.Starts

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem placed_lengths {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : xs.length = ss.length ∧ i ≤ W.length := by
  sorry

theorem placed_earlier {W : Word} {r i j : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) (le : j ≤ i) : placed W r J j ss xs := by
  sorry

theorem placed_keys {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r ∅ i ss xs) (agree : ∀ k x, k < ss.length → (k,x) ∈ J → (k,x) ∈ startKeys xs) :
    placed W r J i ss xs := by
  sorry

theorem greedy_sound {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : greedy W r J i ss = some xs) : placed W r J i ss xs := by
  sorry

theorem greedy_complete {W : Word} {r i : ℕ} {J : Finset Start} {ss : List Slot} {xs : List ℕ}
    (h : placed W r J i ss xs) : ∃ ys, greedy W r J i ss = some ys := by
  sorry

end EditRadius
