module

public import AlignmentFields.Defs

public section

open AlignmentFields
open scoped BigOperators

namespace AlignmentFieldsChallenge

theorem expected_score_change {A : Type*} [Fintype A] (p q score : A → ℝ)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (lo hi : ℝ) (bounds : ∀ a, lo ≤ score a ∧ score a ≤ hi) :
    |(∑ a, p a * score a) - ∑ a, q a * score a| ≤
      (hi - lo) * ((∑ a, |p a - q a|) / 2) := by
  sorry

theorem log_field_change {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r) (p : RowPath m n i)
    (d : Fin r → Fin r → Fin m → ℝ) (hd : oscillatorBounds (n := n) w d) :
    |logField w q i p - logField w q' i p| ≤
      ∑ j ∈ Finset.univ.erase i, (∑ s, d i j s) * totalVariation q q' j := by
  sorry

theorem log_field_change_oscillation {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r) (p p' : RowPath m n i)
    (d : Fin r → Fin r → Fin m → ℝ) (hd : oscillatorBounds (n := n) w d) :
    |(logField w q i p - logField w q' i p) -
      (logField w q i p' - logField w q' i p')| ≤
      2 * ∑ j ∈ Finset.univ.erase i, (∑ s, d i j s) * totalVariation q q' j := by
  sorry

theorem logarithmic_row_gain {r m : ℕ} {n : Fin r → ℕ} (w : Scores r)
    (q q' : RowLaws m n) (i : Fin r)
    (hupdate : q'.prob i = normalize (logUnnormalized w q) i) :
    (∑ p, q'.prob i p * (Real.log (centerWeight w p) + logField w q i p -
        Real.log (q'.prob i p))) -
      (∑ p, q.prob i p * (Real.log (centerWeight w p) + logField w q i p -
        Real.log (q.prob i p))) =
      ∑ p, q.prob i p * (Real.log (q.prob i p) - Real.log (q'.prob i p)) := by
  sorry

theorem arithmetic_slot_change {r m : ℕ} {n : Fin r → ℕ} (hr : 0 < r)
    (w : Scores r) (q q' : RowLaws m n) (i : Fin r) (s : Fin m) (x : Fin (n i))
    (lo hi : ℝ) (bounds : ∀ j y, i ≠ j →
      lo ≤ Real.exp (interaction (n := n) w i j (some x) y) ∧
      Real.exp (interaction (n := n) w i j (some x) y) ≤ hi) :
    |arithSlot w q i s x - arithSlot w q' i s x| ≤
      ((hi - lo) * ∑ j ∈ Finset.univ.erase i, totalVariation q q' j) / (r : ℝ) := by
  sorry

end AlignmentFieldsChallenge
