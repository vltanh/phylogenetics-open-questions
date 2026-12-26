module

public import Mathlib

@[expose] public section

namespace GaussianNJ

abbrev Distances (α : Type*) := (α × α) → ℝ

noncomputable def coordinate {α : Type*} (p : α × α) : Distances α →L[ℝ] ℝ :=
  ContinuousLinearMap.proj p

noncomputable def qScore {α : Type*} [Fintype α] (a b : α) : Distances α →L[ℝ] ℝ :=
  ((Fintype.card α : ℝ) - 2) • coordinate (a,b) -
    (∑ c, coordinate (a,c)) - (∑ c, coordinate (b,c))

abbrev Reduced (α : Type*) (a b : α) := Option {c : α // c ≠ a ∧ c ≠ b}

noncomputable def reduce {α : Type*} (a b : α) :
    Distances α →L[ℝ] Distances (Reduced α a b) :=
  ContinuousLinearMap.pi fun
    | (none, none) => 0
    | (some c, some d) => coordinate (c.val,d.val)
    | (some c, none) | (none, some c) => (1 / 2 : ℝ) •
        (coordinate (a,c.val) + coordinate (b,c.val) -
          coordinate (a,b))

def choiceCell {ι X : Type*} [LinearOrder ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (score : ι → X →L[ℝ] ℝ) (i : ι) : Set X :=
  {x | (∀ j, score i x ≤ score j x) ∧ (∀ j, j < i → score i x < score j x)}

inductive DecisionTree (X T : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  | leaf (output : T)
  | branch (n : ℕ) (nonempty : 0 < n) (score : Fin n → X →L[ℝ] ℝ)
      (next : Fin n → DecisionTree X T)

noncomputable def event {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [DecidableEq T] : DecisionTree X T → T → Set X
  | .leaf label, output => if label = output then Set.univ else ∅
  | .branch _ _ score next, output => ⋃ i, choiceCell score i ∩ event (next i) output

noncomputable def historyMass {X T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [DecidableEq T] (μ : MeasureTheory.Measure X) :
    DecisionTree X T → Set X → T → ENNReal
  | .leaf label, prior, output => if label = output then μ prior else 0
  | .branch _ _ score next, prior, output =>
      ∑ i, historyMass μ (next i) (prior ∩ choiceCell score i) output

end GaussianNJ
