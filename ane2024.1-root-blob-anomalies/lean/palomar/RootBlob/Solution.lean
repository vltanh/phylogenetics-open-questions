module

public import RootBlob.GenealogyModel

/-! Exact Challenge statements, proved from the concrete genealogy library. -/

@[expose] public section

noncomputable section

namespace RootBlobChallenge

open RootBlob
open scoped BigOperators

/-- Every two-leaf slice of the concrete finite-tree quartet kernel is positive. -/
theorem quartet_slice_positive (T : BinaryTree) (a b : T.Leaves) (w : T.Leaves → ℝ) :
    0 ≤ ∑ c, ∑ d, w c * w d * T.quartet a b c d := by
  exact T.quartet_psd a b w

/-- The exact energy identity behind the paired-sampling inequality. -/
theorem quartet_energy (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    quartetForm T.quartet μ μ ν ν - 1 / 3 =
      quartetForm T.quartet μ μ (ν - μ) (ν - μ) := by
  exact quartet_energy_identity T.quartet T.quartet_laws μ ν hμ hν

/-- Two independent draws from each of two leaf distributions match at least one third. -/
theorem paired_sampling (T : BinaryTree) (μ ν : T.Leaves → ℝ)
    (hμ : IsProbability μ) (hν : IsProbability ν) :
    1 / 3 ≤ quartetForm T.quartet μ μ ν ν := by
  exact paired_sampling_bound T.quartet T.quartet_laws T.quartet_psd μ ν hμ hν

/-- Sampling-consistent concrete two-population genealogies have matching probability at least one third. -/
theorem two_population_matching_bound (G : GenealogyFamily) (q : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) : 1 / 3 ≤ q := by
  exact RootBlob.two_population_matching_bound G q hconsistent

/-- Quantitative strengthening when pair coalescence below the shared structure is possible. -/
theorem genealogy_stem_bound (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q) (hs : 0 ≤ s) :
    1 - 2 * s / 3 ≤ (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_bound G q s hconsistent hs

/-- A positive chance of pre-boundary pair coalescence makes the one-third bound strict. -/
theorem genealogy_stem_strict (G : GenealogyFamily) (q s : ℝ)
    (hconsistent : PairConsistent (familyKernel G) q)
    (hs : 0 ≤ s) (hs1 : s < 1) : 1 / 3 < (1 - s) + s * q := by
  exact RootBlob.genealogy_stem_strict G q s hconsistent hs hs1

/-- Equal cross resolutions are no more probable than the matching resolution. -/
theorem matching_dominates_equal_alternatives (p r : ℝ)
    (hp : 1 / 3 ≤ p) (htotal : p + r + r = 1) : r ≤ p := by
  exact RootBlob.matching_dominates_equal_alternatives p r hp htotal

end RootBlobChallenge
