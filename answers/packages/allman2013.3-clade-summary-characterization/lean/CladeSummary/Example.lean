import CladeSummary.Hinges

namespace CladeSummary

noncomputable section

private theorem star_distance_three (a : ℕ → ℝ) (trees : Fin 3 → Tree) (i j : ℕ) :
    starDistance a (uniformThree trees) i j =
      2 * (∑ k : Fin 3, (1 / 3 : ℝ) * a ((trees k).mrcaDepth i j)) := rfl

theorem positive_example_distances (k : Fin 6) :
    starDistance exampleNumbering (positiveLaw 0 0) (fourPair k).1 (fourPair k).2 =
      ![6, 20/3, 8, 20/3, 20/3, 6] k := by
  fin_cases k <;>
    norm_num [positiveLaw, star_distance_three,
      positiveGadget, wrap, tail, fourPair, exampleNumbering,
      Tree.mrcaDepth, Tree.leaves, Fin.sum_univ_succ]

theorem negative_example_distances (k : Fin 6) :
    starDistance exampleNumbering (negativeLaw 0 0) (fourPair k).1 (fourPair k).2 =
      ![20/3, 6, 8, 20/3, 6, 20/3] k := by
  fin_cases k <;>
    norm_num [negativeLaw, star_distance_three,
      negativeGadget, wrap, tail, fourPair, exampleNumbering,
      Tree.mrcaDepth, Tree.leaves, Fin.sum_univ_succ]

/-- The two equal-clade samples force different balanced UPGMA outputs for the
numbering (4,3,1) specifically proposed in the source paper. -/
theorem different_upgma_certificates :
    FourUPGMACertificate (starDistance exampleNumbering (positiveLaw 0 0)) 0 1 2 3 ∧
      FourUPGMACertificate (starDistance exampleNumbering (negativeLaw 0 0)) 0 2 1 3 := by
  norm_num [FourUPGMACertificate, positiveLaw, negativeLaw, star_distance_three, positiveGadget, negativeGadget,
    wrap, tail, exampleNumbering, Tree.mrcaDepth, Tree.leaves, Fin.sum_univ_succ]

/-- After either minimal pair is merged, average linkage chooses its disjoint
partner next. This checks the second merge, not just the first-pair ranking. -/
theorem certificate_second_merge (D : ℕ → ℕ → ℝ) (a b c d : ℕ)
    (h : FourUPGMACertificate D a b c d) :
    D c d < (D a c + D b c) / 2 ∧ D c d < (D a d + D b d) / 2 ∧
      D a b < (D a c + D a d) / 2 ∧ D a b < (D b c + D b d) / 2 := by
  rcases h with ⟨he, h1, h2, h3, h4⟩
  constructor
  · linarith
  · constructor
    · linarith
    · constructor <;> linarith

end

end CladeSummary
