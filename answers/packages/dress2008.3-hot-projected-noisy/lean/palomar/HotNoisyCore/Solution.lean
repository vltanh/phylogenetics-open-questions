import HotNoisyCore.Main

namespace HotNoisyCoreChallenge

open HotNoisyCore

set_option autoImplicit false

theorem sharedPairs (h t : HotNoisyCore.Alignment) (x y : Residue) :
    (h x = h y ∧ t x = t y) ↔ indices h t x = indices h t y := by
  exact HotNoisyCore.sharedPairs h t x y

theorem columnOrder (h t : HotNoisyCore.Alignment) (hh : rowOrdered h) (ht : rowOrdered t) :
    rowOrdered (columnKey h t) ∧ columnKey h t = columnKey t h := by
  exact HotNoisyCore.columnOrder h t hh ht

theorem binaryCount (a b r : ℕ) (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    r * shuffledCount (a + b) (binaryMultiplicity a b) (2 * r) =
      (a + b) * Nat.choose (a - 1) (r - 1) * Nat.choose (b - 1) (r - 1) := by
  exact HotNoisyCore.binaryCount a b r hr ha hb

theorem shuffleRecurrence {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (hm : 0 < m) (counts : α → ℕ) (first last : α) (e : ℕ)
    (hasLast : 0 < counts last) :
    linearCount (m + 1) counts first last e =
      ∑ p : α, let increment : ℕ := if p = last then 0 else 1
        if increment ≤ e then linearCount m (decCount counts last) first p (e - increment)
        else 0 := by
  exact HotNoisyCore.shuffleRecurrence m hm counts first last e hasLast

theorem prefixMinimum {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (counts : α → ℕ) (first last a : α) :
    minimumInternal (word ++ [a]) counts first last =
      nextMinimum word counts first last a := by
  exact HotNoisyCore.prefixMinimum word counts first last a

theorem thresholdOptimal {α : Type} [Fintype α] [DecidableEq α]
    (word : List α) (tau : ℚ) (positive : 0 < tau) (atMostOne : tau ≤ 1) :
    bestByCounts word tau = literalBest word tau := by
  exact HotNoisyCore.thresholdOptimal word tau positive atMostOne

theorem classwiseOptimal {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (classes : Fin n → List α) (tau : ℚ) (positive : 0 < tau) (atMostOne : tau ≤ 1) :
    IsGreatest {score : ℕ | ∃ choice : Fin n → List α,
      (∀ i, choice i ∈ subwords (classes i) ∧ acceptable tau (choice i)) ∧
      score = ∑ i : Fin n, Nat.choose (choice i).length 2}
      (∑ i : Fin n, Nat.choose (bestByCounts (classes i) tau) 2) := by
  exact HotNoisyCore.classwiseOptimal classes tau positive atMostOne

end HotNoisyCoreChallenge
