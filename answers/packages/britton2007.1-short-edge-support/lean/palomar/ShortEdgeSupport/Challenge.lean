import ShortEdgeSupport.Model

open ShortEdgeSupport MeasureTheory Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r m v : ℕ}

namespace ShortEdgeSupportChallenge

theorem ray_coefficient_gap (c : ℝ) (hc : -1 < c ∧ c < 1) :
    (1 - c) / 2 < 1 - max 0 c ^ 2 := by
  sorry

theorem single_edge_bootstrap_witness (trees : ι → TreeRep m v) (truth : ι)
    (e : Fin v) (f : Fidelities v) (hm : 4 ≤ m) (hr : 2 ≤ r)
    (ht : allTopologies trees) (hf : fixedBackground (trees truth) e f) :
    ∃ eps0 ∈ Set.Ioc (0 : ℝ) 1, ∀ eps ∈ Set.Ioo (0 : ℝ) eps0,
      let P : Pattern r m → ℝ := law (trees truth) (shortFidelity e f eps)
      ∃ R : Pattern r m → ℝ, positiveLaw R ∧
        (∃ j, j ≠ truth ∧
          populationProfile (trees truth) R < populationProfile (trees j) R) ∧
        divergence R P < bayesRate trees truth P := by
  sorry

theorem posterior_bootstrap_error_separation (trees : ι → TreeRep m v)
    (truth : ι) (e : Fin v) (f : Fidelities v) (hm : 4 ≤ m) (hr : 2 ≤ r)
    (ht : allTopologies trees) (hf : fixedBackground (trees truth) e f)
    (π : ι → Measure (Fidelities v)) (w : ι → ℝ) (hπ : ∀ i, fullSupport (π i))
    (hw : ∀ i, 0 < w i) (fit : ∀ n, (Fin n → Pattern r m) → ι)
    (hfit : mlSelection trees fit) :
    ∃ eps0 ∈ Set.Ioc (0 : ℝ) 1, ∀ eps ∈ Set.Ioo (0 : ℝ) eps0,
      ∃ gap : ℝ, 0 < gap ∧ ∀ x : ℕ → Pattern r m,
        (∀ a, Tendsto (fun n => empirical x n a) atTop
          (𝓝 (law (trees truth) (shortFidelity e f eps) a))) →
        ∀ᶠ n in atTop,
          let data : Fin n → Pattern r m := fun i => x i
          fit n data = truth ∧
          (∀ j, j ≠ truth → posterior trees π w data j < posterior trees π w data truth) ∧
          0 < 1 - posterior trees π w data truth ∧
          Real.exp (gap * n) ≤
            (1 - bootstrap fit x n truth) / (1 - posterior trees π w data truth) := by
  sorry

end ShortEdgeSupportChallenge
