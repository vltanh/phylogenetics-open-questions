module
public import LocationMetric.Metric
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LocationMetric
open Finset
open scoped ENNReal NNReal

variable {α : Type} [DecidableEq α]

theorem letter_metric (c : ℝ≥0) (positive : 0 < c) :
    PriceMetric (letterPrice (α := α) c) ∧ UniformIndels (letterPrice (α := α) c) := by
  have pos : c ≠ 0 := ne_of_gt positive
  refine ⟨⟨?_,?_,?_⟩,⟨c,positive,?_,?_⟩⟩
  · intro a b
    by_cases eq : a = b
    · simp [letterPrice,eq]
    · unfold letterPrice
      simp only [eq,ite_false]
      cases a <;> cases b <;> simp_all [token]
  · intro a b
    simp [letterPrice,eq_comm,add_comm]
  · intro a b u
    by_cases same : a = u
    · simp [letterPrice,same]
    by_cases first : a = b
    · simp [letterPrice,first]
    by_cases last : b = u
    · simp [letterPrice,last]
    simp only [letterPrice,same,first,last,ite_false]
    exact add_le_add (le_add_right le_rfl) (le_add_left le_rfl)
  · intro a
    simp [letterPrice,token]
  · intro a b ne
    simp [letterPrice,token,ne]

theorem block_metric (c : ℝ≥0) (pos : 0 < c) (s : Spacing) (mono : Monotone s) :
    IsFiniteMetric (blockDistance (α := α) c s) := by
  obtain ⟨price,uniform⟩ := letter_metric (α := α) c pos
  have m : Monotone (continued s) := by
    intro i j ij
    by_cases h : i = 0
    · simp [continued,h]
    · simpa [continued,h,show j ≠ 0 by omega] using mono ij
  refine charged_metric _ _ _ price m mono ?_ ?_ (.inr uniform)
  · intro k
    by_cases hz : k = 0 <;> simp [continued,hz]
  · intro j
    by_cases hj : j = 0 <;> simp [continued,hj]

end LocationMetric
