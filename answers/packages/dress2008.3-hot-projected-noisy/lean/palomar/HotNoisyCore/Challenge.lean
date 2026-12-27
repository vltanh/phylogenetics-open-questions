import HotNoisyCore.Defs

namespace HotNoisyCoreChallenge

open HotNoisyCore

set_option autoImplicit false

theorem sharedPairs (h t : HotNoisyCore.Alignment) (x y : Residue) :
    (h x = h y ∧ t x = t y) ↔ indices h t x = indices h t y := by
  sorry

theorem columnOrder (h t : HotNoisyCore.Alignment) (hh : rowOrdered h) (ht : rowOrdered t) :
    rowOrdered (columnKey h t) ∧ columnKey h t = columnKey t h := by
  sorry

theorem binaryCount (a b r : ℕ) (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    r * shuffledCount (a + b) (binaryMultiplicity a b) (2 * r) =
      (a + b) * Nat.choose (a - 1) (r - 1) * Nat.choose (b - 1) (r - 1) := by
  sorry

theorem shuffleRecurrence {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (hm : 0 < m) (counts : α → ℕ) (first last : α) (e : ℕ)
    (hasLast : 0 < counts last) :
    linearCount (m + 1) counts first last e =
      ∑ p : α, let increment : ℕ := if p = last then 0 else 1
        if increment ≤ e then linearCount m (decCount counts last) first p (e - increment)
        else 0 := by
  sorry

theorem prefixMinimum {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (counts : α → ℕ) (first last a : α) :
    minimumInternal (word ++ [a]) counts first last =
      nextMinimum word counts first last a := by
  sorry

theorem thresholdOptimal {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (tau : ℚ) (positive : 0 < tau) (atMostOne : tau ≤ 1) :
    bestByCounts word tau = literalBest word tau := by
  sorry

theorem classwiseOptimal {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (classes : Fin n → List α) (tau : ℚ) (positive : 0 < tau) (atMostOne : tau ≤ 1) :
    IsGreatest {score : ℕ | ∃ choice : Fin n → List α,
      (∀ i, choice i ∈ subwords (classes i) ∧ acceptable tau (choice i)) ∧
      score = ∑ i : Fin n, Nat.choose (choice i).length 2}
      (∑ i : Fin n, Nat.choose (bestByCounts (classes i) tau) 2) := by
  sorry

end HotNoisyCoreChallenge
