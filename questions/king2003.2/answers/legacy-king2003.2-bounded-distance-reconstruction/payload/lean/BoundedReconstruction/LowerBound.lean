import BoundedReconstruction.LowerDefs

/-!
# The quartet-of-complete-binary-blobs obstruction

The distances below are the literal path-distance formulas for four complete
unit-edge binary trees of height `h`, attached by unit arms to a unit-edge
quartet.  The recursive within-blob formula follows the two child subtrees.

This module proves oracle indistinguishability and failure of exact distance
recovery for every height.  `docs/LOWER_BOUND.md` separately gives the elementary
graph realization, binary-degree check, and calculation of actual edge-depth
`h + 2`; those graph identifications are not encoded as a general SimpleGraph
development here.  In particular, no hypothesis below assumes oracle equality.

Source-reviewed proof draft: no Lean compilation has been performed.
-/

namespace BoundedReconstruction

namespace LowerBound

noncomputable section

theorem blob_leaf_count (h : ℕ) : Fintype.card (BlobLeaf h) = 4 * 2 ^ h := by
  simp [BlobLeaf]

theorem cross_blob_distance_lower (h : ℕ) (q : Quartet) (x y : BlobLeaf h)
    (hxy : x.1 ≠ y.1) :
    2 * (h : ℝ) + 2 ≤ quartetBlobDistance h q x y := by
  simp only [quartetBlobDistance, if_neg hxy]
  split_ifs <;> linarith

/-- Below `2h+2`, every cross-blob answer is undefined and the within-blob
answers are independent of the central quartet. -/
theorem quartet_oracles_identical (h : ℕ) (q q' : Quartet) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2) :
    quartetOracle h q τ = quartetOracle h q' τ := by
  funext x y
  by_cases hxy : x.1 = y.1
  · simp [quartetOracle, quartetBlobDistance, hxy]
  · have hq : τ < quartetBlobDistance h q x y :=
      lt_of_lt_of_le hτ (cross_blob_distance_lower h q x y hxy)
    have hq' : τ < quartetBlobDistance h q' x y :=
      lt_of_lt_of_le hτ (cross_blob_distance_lower h q' x y hxy)
    simp [quartetOracle, not_le.mpr hq, not_le.mpr hq']

theorem quartet_path_metrics_distinct (h : ℕ) :
    quartetBlobDistance h .q01_23 ≠ quartetBlobDistance h .q02_13 := by
  intro heq
  have he := congrFun (congrFun heq (blobZero h 0)) (blobZero h 1)
  norm_num [quartetBlobDistance, quartetSide, blobZero] at he <;> linarith

/-- No function of the entire bounded-oracle table can recover both distance
matrices.  Consequently a query algorithm cannot recover both either. -/
theorem no_common_exact_reconstruction (h : ℕ) (τ : ℝ)
    (hτ : τ < 2 * (h : ℝ) + 2)
    (recover : (BlobLeaf h → BlobLeaf h → Option ℝ) →
      (BlobLeaf h → BlobLeaf h → ℝ)) :
    ¬ (recover (quartetOracle h .q01_23 τ) = quartetBlobDistance h .q01_23 ∧
      recover (quartetOracle h .q02_13 τ) = quartetBlobDistance h .q02_13) := by
  rintro ⟨h0, h1⟩
  have ho := quartet_oracles_identical h .q01_23 .q02_13 τ hτ
  exact quartet_path_metrics_distinct h
    (h0.symm.trans ((congrArg recover ho).trans h1))

theorem cutoff_is_twice_depth_minus_two (h : ℕ) :
    2 * (h : ℝ) + 2 = 2 * ((h : ℝ) + 2) - 2 := by
  ring

/-- Any proposed coefficient strictly below two eventually lies below the
indistinguishability cutoff.  The actual graph edge-depth is `h+2`, as proved
in the accompanying graph-realization note. -/
theorem eventually_below_cutoff (c : ℝ) (hc : c < 2) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → c * ((h : ℝ) + 2) < 2 * (h : ℝ) + 2 := by
  have hpos : 0 < 2 - c := by linarith
  obtain ⟨H, hH⟩ := exists_nat_gt ((2 * c - 2) / (2 - c))
  refine ⟨H, ?_⟩
  intro h hh
  have hHh : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hquot : (2 * c - 2) / (2 - c) < (h : ℝ) := lt_of_lt_of_le hH hHh
  have hprod : 2 * c - 2 < (h : ℝ) * (2 - c) := (div_lt_iff₀ hpos).mp hquot
  nlinarith

/-- Uniform, arbitrary-height counterexamples for every coefficient `c<2`.
No asymptotic bound is inferred from finite experimental cases. -/
theorem coefficient_below_two_fails (c : ℝ) (hc : c < 2) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h →
      quartetOracle h .q01_23 (c * ((h : ℝ) + 2)) =
        quartetOracle h .q02_13 (c * ((h : ℝ) + 2)) ∧
      quartetBlobDistance h .q01_23 ≠ quartetBlobDistance h .q02_13 := by
  obtain ⟨H, hH⟩ := eventually_below_cutoff c hc
  refine ⟨H, ?_⟩
  intro h hh
  exact ⟨quartet_oracles_identical h .q01_23 .q02_13
    (c * ((h : ℝ) + 2)) (hH h hh), quartet_path_metrics_distinct h⟩

end

end LowerBound

end BoundedReconstruction
