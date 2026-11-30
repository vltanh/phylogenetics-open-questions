import MTP2Information.Main

/-! Source-reviewed draft; no compilation or Comparator success is claimed.
These signatures exactly match the independent Challenge.
-/

noncomputable section
open scoped BigOperators
namespace MTP2InformationChallenge
open MTP2Information

theorem law_structure (n : ℕ) :
    (∑ w : Word (n + 1), mass (n + 1) w) = 1 ∧
    (∀ w : Word (n + 1), 0 < mass (n + 1) w) ∧
    MTP2 (n + 1) (mass (n + 1)) ∧
    (∀ (e : Equiv.Perm (Fin (n + 1))) (w : Word (n + 1)),
      mass (n + 1) (w ∘ e) = mass (n + 1) w) ∧
    (∀ w : Word (n + 1), mass (n + 1) (flip w) = mass (n + 1) w) := by
  exact MTP2Information.law_structure n

theorem information_profiles (m : ℕ) :
    jointInfo (m + 1) = informationConstant / denom (m + 1) ∧
    singleInfo m = binaryInfo (1 / denom (m + 1)) ∧
    allSinglesInfo m = (m + 1 : ℝ) * singleInfo m ∧
    0 < singleInfo m := by
  exact MTP2Information.information_profiles m

theorem four_bit_gap :
    jointInfo 3 - 3 * singleInfo 2 =
      (51 * Real.log 3 - 46 * Real.log 2 - 15 * Real.log 5) / 9 := by
  exact MTP2Information.four_bit_gap

theorem four_bit_obstruction :
    MTP2 4 (mass 4) ∧
    (∑ w : Word 4, mass 4 w) = 1 ∧
    (∀ w : Word 4, 0 < mass 4 w) ∧
    allSinglesInfo 2 < jointInfo 3 := by
  exact MTP2Information.four_bit_obstruction

theorem exponential_amplification (m : ℕ) :
    amplification m * allSinglesInfo m ≤ jointInfo (m + 1) := by
  exact MTP2Information.exponential_amplification m

theorem no_uniform_constant (K : ℕ) :
    ∃ m : ℕ, (K : ℝ) * allSinglesInfo m < jointInfo (m + 1) := by
  exact MTP2Information.no_uniform_constant K

end MTP2InformationChallenge
