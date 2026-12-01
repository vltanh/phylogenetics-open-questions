import CladeSummary

namespace CladeSummaryChallenge

open CladeSummary

noncomputable section

theorem tree_depth_bridge (T : Tree) (h : T.Valid) (i j : ℕ)
    (hij : i ≠ j) (hi : i ∈ T.leaves) (hj : j ∈ T.leaves) :
    T.cladeSum (shares i j) = (T.mrcaDepth i j : ℝ) + 1 ∧
      T.mrcaDepth i j + 2 ≤ T.leafCount := by
  exact ⟨mrca_depth_clades T h i j hij hi hj, mrca_depth_bound T i j hij hi hj⟩

theorem three_tree_obstruction (a : ℕ → ℝ) (d r : ℕ) :
    IsLaw (positiveLaw d r) ∧ IsLaw (negativeLaw d r) ∧
      Complete (d + r + 4) (positiveLaw d r) ∧
      Complete (d + r + 4) (negativeLaw d r) ∧
      (∀ C, cladeProbability (positiveLaw d r) C = cladeProbability (negativeLaw d r) C) ∧
      starDistance a (positiveLaw d r) 0 1 - starDistance a (negativeLaw d r) 0 1 =
        (2 / 3 : ℝ) * curvature a d := by
  exact ⟨uniformThree_law _, uniformThree_law _, positive_complete d r,
    negative_complete d r, witness_same_clades d r, witness_star_gap a d r⟩

theorem classification (n : ℕ) (a : ℕ → ℝ) :
    CladeDetermined n a ↔ AffineOn n a := by
  exact clade_characterization n a

theorem marginal_formula (n : ℕ) (a : ℕ → ℝ) (A B : ℝ)
    (ha : ∀ k : ℕ, k + 2 ≤ n → a k = A + B * k)
    (μ : Law) (hμ : IsLaw μ) (hc : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    starDistance a μ i j = 2 * (A + B * (sharedSummary n μ i j - 1)) := by
  exact affine_distance_formula n a A B ha μ hμ hc i j hi hj hij

theorem augmentation (n : ℕ) (a : ℕ → ℝ)
    (μ : Law) (hμ : IsLaw μ) (hc : Complete n μ)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    starDistance a μ i j = 2 * (a 0 + (a 1 - a 0) *
      (sharedSummary n μ i j - 1) +
        ∑ d ∈ Finset.range (n - 3), curvature a d * hingeMoment μ i j d) := by
  exact augmented_distance_formula n a μ hμ hc i j hi hj hij

theorem hinge_diagonal (d r j : ℕ) :
    hingeMoment (positiveLaw d r) 0 1 j - hingeMoment (negativeLaw d r) 0 1 j =
      (if d = j then 1 else 0 : ℝ) / 3 := by
  exact witness_hinge_gap d r j

theorem linear_feature_lower_bound (n m : ℕ) (F : Fin m → Tree → ℝ)
    (h : HasLinearHingeReconstruction n m F) : n - 3 ≤ m := by
  exact linear_augmentation_lower_bound n m F h

theorem linear_feature_attainment (n : ℕ) :
    HasLinearHingeReconstruction n (n - 3)
      (fun d T => hinge d (T.mrcaDepth 0 1)) := by
  exact hinge_family_reconstructs n

theorem example_distance_tables (k : Fin 6) :
    starDistance exampleNumbering (positiveLaw 0 0) (fourPair k).1 (fourPair k).2 =
      ![6, 20/3, 8, 20/3, 20/3, 6] k ∧
    starDistance exampleNumbering (negativeLaw 0 0) (fourPair k).1 (fourPair k).2 =
      ![20/3, 6, 8, 20/3, 6, 20/3] k := by
  exact ⟨positive_example_distances k, negative_example_distances k⟩

theorem four_taxon_topology  :
    FourUPGMACertificate (starDistance exampleNumbering (positiveLaw 0 0)) 0 1 2 3 ∧
      FourUPGMACertificate (starDistance exampleNumbering (negativeLaw 0 0)) 0 2 1 3 := by
  exact different_upgma_certificates

theorem upgma_second_merge (D : ℕ → ℕ → ℝ) (a b c d : ℕ)
    (h : FourUPGMACertificate D a b c d) :
    D c d < (D a c + D b c) / 2 ∧ D c d < (D a d + D b d) / 2 ∧
      D a b < (D a c + D a d) / 2 ∧ D a b < (D b c + D b d) / 2 := by
  exact certificate_second_merge D a b c d h

end

end CladeSummaryChallenge
