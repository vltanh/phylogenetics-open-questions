module
public import LocationMetric.Charges
@[expose] public noncomputable section
namespace LocationMetric
open scoped ENNReal NNReal

abbrev Scores (α : Type) := List α → List α → ℝ≥0∞

inductive Route {α : Type} (P : Scores α) : List α → List α → ℝ≥0∞ → Prop
  | stop (x) : Route P x x 0
  | next {x y z w} (tail : Route P y z w) : Route P x z (P x y + w)

def directed {α : Type} (P : Scores α) (x y : List α) : ℝ≥0∞ :=
  sInf {v | Route P x y v}

def waterman {α : Type} (P : Scores α) : Scores α :=
  fun x y => max (directed P x y) (directed P y x)

def Triangle {α : Type} (P : Scores α) : Prop := ∀ x y z, P x z ≤ P x y + P y z

end LocationMetric
