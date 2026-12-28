module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

variable {t : ℕ}

def arcSide (a b i : Fin t) : ℝ := if a ≤ i ∧ i < b then 1 else 0

theorem previous_val (i : Fin t) :
    (previous i).val = if i.val = 0 then t - 1 else i.val - 1 := by
  unfold previous
  simp only
  split
  · next h => rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · next h =>
    rw [show i.val + t - 1 = (i.val - 1) + t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

theorem jumps {a b : Fin t} (ab : a < b) (i : Fin t) :
    arcSide a b i - arcSide a b (previous i) =
      if i = a then 1 else if i = b then -1 else 0 := by
  have hx := previous_val i
  split at hx <;> unfold arcSide <;> split_ifs <;> norm_num1
  all_goals omega

theorem column_formula (a b i j : Fin t) :
    splitColumn a b i j = arcSide a b i + arcSide a b j -
      2 * arcSide a b i * arcSide a b j := by
  unfold splitColumn arcSide
  by_cases h : a ≤ i ∧ i < b <;> by_cases g : a ≤ j ∧ j < b <;> norm_num [h,g]

theorem circular_column_inverse {t : ℕ} (i j a b : Fin t) (_size : 3 ≤ t)
    (ij : i < j) (ab : a < b) :
    circularCoefficient (splitColumn a b) i j = if i = a ∧ j = b then 1 else 0 := by
  have he : circularCoefficient (splitColumn a b) i j =
      -(arcSide a b i - arcSide a b (previous i)) *
       (arcSide a b j - arcSide a b (previous j)) := by
    simp only [circularCoefficient, column_formula]
    ring
  rw [he, jumps ab, jumps ab]
  split_ifs <;> first | omega | norm_num

/-- Left inversion for every linear combination, including zero weights. -/
theorem circular_linear_inverse (size : 3 ≤ t) (i j : Fin t) (ij : i < j)
    (r : Fin t → Fin t → ℝ) :
    circularCoefficient (fun u v => ∑ a, ∑ b, if a < b then r a b * splitColumn a b u v else 0)
      i j = r i j := by
  have h (a b : Fin t) : circularCoefficient
      (fun u v => if a < b then r a b * splitColumn a b u v else 0) i j =
      if i = a then if j = b then r a b else 0 else 0 := by
    by_cases ab : a < b
    · simp only [ab, ↓reduceIte]
      have he : circularCoefficient (fun u v => r a b * splitColumn a b u v) i j =
          r a b * circularCoefficient (splitColumn a b) i j := by unfold circularCoefficient; ring
      rw [he, circular_column_inverse i j a b size ij ab]
      split_ifs <;> simp
      all_goals omega
    · simp only [ab, ↓reduceIte, circularCoefficient]
      split_ifs <;> norm_num
      omega
  have hm : (∑ a, ∑ b, circularCoefficient
      (fun u v => if a < b then r a b * splitColumn a b u v else 0) i j) = r i j := by
    simp [h]
  rw [← hm]
  simp only [circularCoefficient, ← sum_div, sum_sub_distrib, sum_add_distrib]

end ConfidenceNetworks
