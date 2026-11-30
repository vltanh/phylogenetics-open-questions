import NetworkMDC.Networks
import NetworkMDC.Risk

open scoped BigOperators
noncomputable section
namespace NetworkMDC

/-- Leaf sets read directly from the fifteen literal gene adjacency lists. -/
def geneLeaves (i : Fin 15) : ℕ → GeneVertex → List ℕ
  | 0, _ => []
  | fuel+1, v => if v.val < 4 then [v.val] else
      (geneEdges i).flatMap fun e =>
        if e.1 = v then geneLeaves i fuel e.2 else []

def geneMask (i : Fin 15) (v : GeneVertex) : ℕ :=
  ((geneLeaves i 7 v).map (fun j => 2^j)).sum

def graphGeneCode (i : Fin 15) : ℕ := 2^(geneMask i 4) + 2^(geneMask i 5)

/-- The probability computation and graph-history computation use the same trees. -/
theorem graph_probability_alignment : ∀ i, graphGeneCode i = geneCode i := by decide

theorem graph_cost_alignment :
    mdc trueNetwork = trueCost ∧ mdc rivalNetwork = rivalCost := by
  constructor
  · apply List.ofFn_injective
    change List.ofFn (mdc trueNetwork) = [0,0,1,1,2,1,1,3,3,2,3,3,1,3,3]
    exact literal_cost_table.1
  · apply List.ofFn_injective
    change List.ofFn (mdc rivalNetwork) = [0,1,1,1,2,0,1,2,2,2,2,1,1,2,1]
    exact literal_cost_table.2

/-- All tabulated scores are genuine attained minima, not the empty sentinel. -/
theorem graph_scores_are_minima (i : Fin 15) :
    ((∀ H, IsHistory trueNetwork i H → mdc trueNetwork i ≤ historyCost trueNetwork H) ∧
      ∃ H, IsHistory trueNetwork i H ∧ historyCost trueNetwork H = mdc trueNetwork i) ∧
    ((∀ H, IsHistory rivalNetwork i H → mdc rivalNetwork i ≤ historyCost rivalNetwork H) ∧
      ∃ H, IsHistory rivalNetwork i H ∧ historyCost rivalNetwork H = mdc rivalNetwork i) := by
  constructor
  · apply mdc_is_minimum trueNetwork true_paths_complete i
    rw [graph_cost_alignment.1]
    fin_cases i <;> norm_num [trueCost]
  · apply mdc_is_minimum rivalNetwork rival_paths_complete i
    rw [graph_cost_alignment.2]
    fin_cases i <;> norm_num [rivalCost]

def graphRisk (E : List Edge) (x y gamma : ℝ) : ℝ :=
  ∑ i : Fin 15, geneProbability x y gamma i * (mdc E i : ℝ)

theorem graph_risk_alignment (x y gamma : ℝ) :
    graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma =
      expectedDifference x y gamma := by
  simp only [graphRisk, expectedDifference, graph_cost_alignment.1,
    graph_cost_alignment.2, mul_sub, Finset.sum_sub_distrib]

theorem graph_expected_gap (x y gamma : ℝ) :
    graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma =
      gamma*(1-x)*(1-y) + x*y^3/3-x*y/2+2*x/3+y-1 := by
  rw [graph_risk_alignment, expected_gap_formula]

theorem graph_uniform_gap (x y gamma : ℝ)
    (hx : (3:ℝ)/4 ≤ x) (hy : (3:ℝ)/4 ≤ y)
    (hg0 : 0 ≤ gamma) (hg1 : gamma ≤ 1) :
    (19+16*gamma)/256 ≤
      graphRisk trueNetwork x y gamma - graphRisk rivalNetwork x y gamma := by
  rw [graph_risk_alignment]
  exact uniform_gap x y gamma hx hy hg0 hg1

theorem graph_witness_gap :
    graphRisk trueNetwork (9/10) (9/10) (1/2) -
      graphRisk rivalNetwork (9/10) (9/10) (1/2) = (3187:ℝ)/10000 := by
  rw [graph_risk_alignment, witness_gap]

/-- Any penalty depending only on reticulation count is identical here.
Taxon count is also identical, so dependence on both counts is included. -/
theorem size_penalty_cancels (x y gamma : ℝ) (penalty : ℕ → ℕ → ℝ) :
    (graphRisk trueNetwork x y gamma + penalty 4 (ReticulationCount trueNetwork)) -
      (graphRisk rivalNetwork x y gamma + penalty 4 (ReticulationCount rivalNetwork)) =
        expectedDifference x y gamma := by
  have hn : ReticulationCount trueNetwork = 1 := by decide
  have hm : ReticulationCount rivalNetwork = 1 := by decide
  rw [hn, hm]
  linarith [graph_risk_alignment x y gamma]

def graphRecoveryProbability (m : ℕ) : ℝ :=
  ∑ z : Fin m → Fin 15,
    if (∑ j, mdc trueNetwork (z j)) ≤ ∑ j, mdc rivalNetwork (z j)
      then sampleMass z else 0

theorem recovery_probability_alignment (m : ℕ) :
    graphRecoveryProbability m = witnessRecoveryProbability m := by
  simp only [graphRecoveryProbability, witnessRecoveryProbability,
    graph_cost_alignment.1, graph_cost_alignment.2]

theorem graph_recovery_bound (m : ℕ) :
    graphRecoveryProbability m ≤ ((9021:ℝ)/10000)^m := by
  rw [recovery_probability_alignment]
  exact witness_recovery_bound m

theorem graph_recovery_tends_to_zero :
    Filter.Tendsto graphRecoveryProbability Filter.atTop (nhds 0) := by
  have h : graphRecoveryProbability = witnessRecoveryProbability :=
    funext recovery_probability_alignment
  rw [h]
  exact witness_recovery_tends_to_zero

/-- Any selection event that returns the true network only when its score
beats this competitor inherits the same bound, with arbitrary tie-breaking. -/
theorem exact_selector_bound (m : ℕ) (selected : (Fin m → Fin 15) → Prop)
    [DecidablePred selected]
    (hselect : ∀ z, selected z →
      (∑ j, mdc trueNetwork (z j)) ≤ ∑ j, mdc rivalNetwork (z j)) :
    (∑ z : Fin m → Fin 15, if selected z then sampleMass z else 0) ≤
      ((9021:ℝ)/10000)^m := by
  apply le_trans _ (graph_recovery_bound m)
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : selected z
  · simp [hz, hselect z hz]
  · simp only [hz, if_false]
    split_ifs
    · exact sampleMass_nonnegative z
    · exact le_refl 0

end NetworkMDC
