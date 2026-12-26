module
public import LocationMetric.Runs
public import LocationMetric.Threshold
public import LocationMetric.Waiting
public import LocationMetric.Example
public import LocationMetric.DP
public import LocationMetric.Suffix
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal

theorem protected_scores {α : Type} [DecidableEq α] (d : Prices α) (f : Spacing)
    (price : PriceMetric d) (m : Monotone f) (cancel : ShiftedSubadditive f ∨ UniformIndels d) :
    waterman (distance d f) = distance d f := by
  exact preserves _ (spacing_metric d f price m cancel)

theorem location_effect :
    waterman (distance unitPrice (fun r => 2 + r)) [false,false] [true,false] <
    waterman (distance unitPrice (fun r => 2 + r)) [false,false] [false,true] := by
  have p : PriceMetric unitPrice := by
    refine ⟨by simp [unitPrice],?_,?_⟩
    · intro a b; simp [unitPrice,eq_comm]
    · intro a b c
      by_cases h : a = b
      · subst b; simp [unitPrice]
      · simp [unitPrice,h]
        split <;> simp
  have c : UniformIndels unitPrice :=
    ⟨1,one_pos,by simp [unitPrice],by intro a b ne; simp [unitPrice,ne]⟩
  have m : Monotone (fun r : ℕ => 2 + (r : ℝ≥0)) := by
    intro i j h
    exact add_le_add le_rfl (Nat.cast_le.mpr h)
  rw [protected_scores _ _ p m (.inr c),location_example.1,location_example.2.1]
  norm_num

end LocationMetric
