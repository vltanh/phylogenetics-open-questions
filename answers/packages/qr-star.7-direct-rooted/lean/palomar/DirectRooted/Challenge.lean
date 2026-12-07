import DirectRooted.Defs

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory

namespace DirectRooted

variable {Query Quintet Edge Tree Gene : Type}
variable [DecidableEq Quintet] [DecidableEq Edge] [MeasurableSpace Gene]

theorem local_stability (sig : Signatures) (separates : Separates sig)
    (r : RootedQuintet) (p f : Frequency) (g e τ : ℝ)
    (gap : HasGap (sig r) p g) (close : Close f p e)
    (margin : 4 * e < τ) (le_gap : τ ≤ g) :
    ∀ s, s ≠ r → score (sig r) τ f < score (sig s) τ f := by
  sorry

theorem candidate_shrink (step : CentroidStep Edge) (reply : Reply) :
    (step.side reply).card - 1 ≤ (step.candidates.card - 1) / 2 := by
  sorry

theorem total_query_bound (n : ℕ) (hn : 5 ≤ n) (queries : ℕ → ℕ)
    (sizes : ℕ → ℕ → ℕ)
    (initial : ∀ k ∈ Finset.Icc 2 (n - 1), sizes k 0 ≤ 2 * k - 1)
    (active : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ t < queries k, 2 ≤ sizes k t)
    (half : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ t < queries k,
      sizes k (t + 1) - 1 ≤ (sizes k t - 1) / 2) :
    (∑ k ∈ Finset.Icc 2 (n - 1), queries k) ≤ queryBudget n := by
  sorry

theorem truth_path_agreement (program : Program Query Tree) (truth observed : Query → Reply)
    (agree : ∀ query ∈ program.trace truth, observed query = truth query) :
    program.eval observed = program.eval truth := by
  sorry

omit [DecidableEq Quintet] in
theorem coordinate_concentration (model : LocusModel Gene Quintet) (q : Quintet)
    (i : Observation) (m : ℕ) (hm : 0 < m) (τ : ℝ) (positive : 0 ≤ τ) :
    iidLaw model m {sample | τ / 5 < |empirical model sample q i - population model q i|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) := by
  sorry

theorem direct_risk (model : LocusModel Gene Quintet) (sig : Signatures)
    (decoder : Decoder sig) (separates : Separates sig)
    (program : Program Query Tree) (tree : Tree) (truth : Query → Reply)
    (pad : Query → Quintet) (trueRow : Quintet → RootedQuintet)
    (outgroup : Query → RootedQuintet → Reply)
    (right_output : program.eval truth = tree)
    (right_reply : ∀ query ∈ program.trace truth, outgroup query (trueRow (pad query)) = truth query)
    (g τ : ℝ) (gap : PathHasGap model sig program truth pad trueRow g)
    (positive : 0 < τ) (small : τ ≤ g) (m : ℕ) (hm : 0 < m) :
    iidLaw model m {sample | estimatedTree model decoder τ program pad outgroup sample ≠ tree} ≤
      ENNReal.ofReal (30 * ((PaddedPath program truth pad).card : ℝ) *
        Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) := by
  sorry

theorem direct_consistency (model : LocusModel Gene Quintet) (sig : Signatures)
    (decoder : Decoder sig) (separates : Separates sig)
    (program : Program Query Tree) (tree : Tree) (truth : Query → Reply)
    (pad : Query → Quintet) (trueRow : Quintet → RootedQuintet)
    (outgroup : Query → RootedQuintet → Reply)
    (right_output : program.eval truth = tree)
    (right_reply : ∀ query ∈ program.trace truth, outgroup query (trueRow (pad query)) = truth query)
    (g : ℝ) (positive : 0 < g) (gap : PathHasGap model sig program truth pad trueRow g) :
    Tendsto (fun m : ℕ => iidLaw model m {sample |
      estimatedTree model decoder (defaultMargin m) program pad outgroup sample ≠ tree}) atTop (𝓝 0) := by
  sorry

end DirectRooted
