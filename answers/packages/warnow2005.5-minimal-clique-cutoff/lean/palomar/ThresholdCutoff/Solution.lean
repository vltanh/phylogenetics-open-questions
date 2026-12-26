import ThresholdCutoff.Defs

open ThresholdCutoff

namespace ThresholdCutoffChallenge

variable {X E : Type} [Fintype X] [DecidableEq X]

/-- Theorem 1, lifting the representative and NNI witness arguments to a cutoff. -/
theorem exact_cutoff (D : Distance X) (depth q : ℚ)
    (treeQuartet : Quartet X → Prop) (representative : Quartet X → Prop)
    (determines : (Quartet X → Prop) → Prop)
    (hmon : ∀ A B, (∀ s, A s → B s) → determines A → determines B)
    (hrep : determines representative)
    (hwidth : ∀ s, representative s → treeQuartet s ∧ quartetWidth D s ≤ depth)
    (hnni : q < depth → ¬ determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q)) :
    determines (fun s => treeQuartet s ∧ quartetWidth D s ≤ q) ↔ depth ≤ q := by
  sorry

/-- Theorem 2, four-point recovery from a margin above 4δ. -/
theorem four_point_stability (δ ab ce ac be ae bc ab' ce' ac' be' ae' bc' : ℚ)
    (herrors : |ab' - ab| ≤ δ ∧ |ce' - ce| ≤ δ ∧ |ac' - ac| ≤ δ ∧
      |be' - be| ≤ δ ∧ |ae' - ae| ≤ δ ∧ |bc' - bc| ≤ δ)
    (hgap : ab + ce + 4 * δ < min (ac + be) (ae + bc)) :
    ab' + ce' < min (ac' + be') (ae' + bc') := by
  sorry

/-- Theorem 2, sandwich for the first successful width after the closure bridges. -/
theorem first_successful_cutoff (d : Distance X) (depth δ q q₀ : ℚ)
    (complete conflicts : ℚ → Prop)
    (hfirst : firstAt d (fun q => complete q ∨ conflicts q) q)
    (hwidth : ∃ x y, x ≠ y ∧ q₀ = d x y)
    (hgood : q₀ ≤ depth + δ ∧ complete q₀)
    (hclean : ∀ q' ≤ q₀, ¬ conflicts q')
    (hinsufficient : ∀ q' < depth - δ, ¬ complete q') :
    complete q ∧ ¬ conflicts q ∧ depth - δ ≤ q ∧ q ≤ depth + δ := by
  sorry

/-- Theorem 3, oracle graph between the lower and enlarged observed widths. -/
theorem oracle_graph_sandwich (d D : Distance X) (depth δ q : ℚ)
    (hδ : 0 ≤ δ) (hq : q ≤ depth + δ) (hgood : goodShort d D (depth + 3 * δ) δ) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge D (q + δ) x y) ∧
    ∀ x y, thresholdEdge D (q + δ) x y → thresholdEdge d (q + 2 * δ) x y := by
  sorry

/-- Equation (3), normalizing positive lengths and strict long-pair margins. -/
theorem normalize_completion [Fintype E] (d : Distance X)
    (path : X → X → Finset E) (u : E → ℚ) (q t r : ℚ)
    (hpos : ∀ e, 0 < u e)
    (hinclude : ∀ x y, thresholdEdge d q x y → pathDistance path u x y ≤ r)
    (hexclude : ∀ x y, x ≠ y → t < d x y → r < pathDistance path u x y) :
    ∃ u' r', feasibleCompletion d path q t r' u' := by
  sorry

/-- Equation (4), the two cutoffs certify edge containment for any feasible fit. -/
theorem completion_sandwich (d : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (q t r : ℚ) (hf : feasibleCompletion d path q t r u) :
    (∀ x y, thresholdEdge d q x y → thresholdEdge (pathDistance path u) r x y) ∧
    ∀ x y, thresholdEdge (pathDistance path u) r x y → thresholdEdge d t x y := by
  sorry

/-- Theorem 3, diameter containment for every edge of the output completion. -/
theorem completion_diameter (d D : Distance X) (path : X → X → Finset E)
    (u : E → ℚ) (depth δ q t r : ℚ)
    (hgood : goodShort d D (depth + 3 * δ) δ)
    (hf : feasibleCompletion d path q t r u)
    (hq : q ≤ depth + δ) (ht : t ≤ q + 2 * δ) :
    ∀ x y, thresholdEdge (pathDistance path u) r x y →
      thresholdEdge D (depth + 4 * δ) x y := by
  sorry

end ThresholdCutoffChallenge
