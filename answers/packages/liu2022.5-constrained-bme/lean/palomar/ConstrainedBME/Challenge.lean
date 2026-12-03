module
public import ConstrainedBME.Defs

@[expose] public section

namespace ConstrainedBME

open scoped BigOperators ENNReal
open MeasureTheory

variable {n : ℕ}

/-- Theorem 1, given the four-branch description of the split replacement. -/
theorem legal_nni_iff (S T T' : PhyloTree n) (central new : Set (Fin n))
    (feasible : T.Refines S) (disjoint : Disjoint (split central) (split new))
    (replaced : T'.splits = (T.splits \ split central) ∪ split new) :
    T'.Refines S ↔ Disjoint S.splits (split central) := by
  sorry

/-- Theorem 1, Cartesian decomposition on split systems (topologies). -/
theorem refinement_product (S : PhyloTree n) (hn : 3 ≤ n) :
    ∃ glue : Refinements S ≃ PortProfiles S,
      ∀ U W, NNI U.val.val W.val.val ↔
        ∃ v, NNI (glue U v).val (glue W v).val ∧
          ∀ i, i ≠ v → glue U i = glue W i := by
  sorry

/-- Equation (1); branch averages use fixed outside distributions under an NNI. -/
theorem nni_delta (unchanged ab ac ad bc bd cd : ℚ) :
    (unchanged + (ac + bd)/2 + (ab + cd + ad + bc)/4) -
      (unchanged + (ab + cd)/2 + (ac + bd + ad + bc)/4) =
      (ac + bd - ab - cd)/4 := by
  sorry

/-- Theorem 2, with the upper and lower bounds on BME scores proved in the text. -/
theorem relative_step_bound (steps : ℕ) (value : ℕ → ℝ) (ε lower upper : ℝ)
    (εpos : 0 < ε) (εsmall : ε < 1) (hlo : 0 < lower) (init : value 0 ≤ upper)
    (bound : ∀ t ≤ steps, lower ≤ value t)
    (decrease : ∀ t < steps, value (t + 1) < (1 - ε) * value t) :
    (steps : ℝ) ≤ Real.log (upper / lower) / ε := by
  sorry

/-- Corollary 3, same-sample union bound given seed and empirical-score events. -/
theorem seeded_consistency_event {Sample Topology : Type} [MeasurableSpace Sample]
    (law : Measure Sample) (truth : Topology) (seed output : Sample → Topology)
    (score : Sample → Topology → ℝ)
    (nonincrease : ∀ s, score s (output s) ≤ score s (seed s)) :
    law {s | output s ≠ truth} ≤
      law {s | seed s ≠ truth} + law {s | ∃ T, T ≠ truth ∧ score s T ≤ score s truth} := by
  sorry

/-- Equation (2) for the two admissible states of every degree-four block. -/
theorem maxcut_cost (G : Edges n) (state : Fin n → Bool) (penalty : ℚ) :
    cutScore G state penalty =
      (n : ℚ) * penalty / 4 + (5 * (G.card : ℚ) - (cutSize G state : ℚ)) / 16 := by
  sorry

/-- Lemma 5. The bound is on the length of the explicit list, including repetitions. -/
theorem internode_mean_lift :
    ∃ C exponent : ℕ, ∀ (n bound : ℕ) (D : Fin n → Fin n → ℤ),
      (∃ b : ℕ, n = 2 ^ b) → 8 ≤ n →
      (∀ i j, D i j = D j i) → (∀ i, D i i = 0) →
      (∀ i j, (D i j).natAbs ≤ bound) →
      ∃ (genes : List (Gene n)) (constant : ℚ),
        genes ≠ [] ∧ genes.length ≤ C * (n + bound + 1) ^ exponent ∧
        ∀ i j, i ≠ j →
          geneMean genes i j = constant +
            (2 * ((n - 4 : ℕ) : ℚ) * ((n - 5 : ℕ) : ℚ) / (genes.length : ℚ)) * (D i j : ℚ) := by
  sorry

/-- Theorem 4, the exact MaxCut decision equivalence with a degree-four backbone.
    The constructive proof on paper supplies polynomial-time computability. -/
theorem exact_maxcut_reduction :
    ∃ C exponent : ℕ, ∀ (r : ℕ) (G : Edges r), 3 ≤ r → SimpleEdges G →
      ∃ (n : ℕ) (S : PhyloTree n) (genes : List (Gene n)) (base scale : ℚ),
        3 * r ≤ n ∧ n < 6 * r ∧ S.maxDegree 4 ∧ genes ≠ [] ∧
        genes.length ≤ C * (r + 1) ^ exponent ∧ 0 < scale ∧
          ∀ target : ℕ,
            (∃ state : Fin r → Bool, target ≤ cutSize G state) ↔
              ∃ T : PhyloTree n, T.Binary ∧ T.Refines S ∧
                bme (geneMean genes) T ≤ base - scale * (target : ℚ) := by
  sorry

end ConstrainedBME
