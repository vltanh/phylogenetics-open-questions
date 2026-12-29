module

public import DecodingAttribution.Defs

noncomputable section

@[expose] public section

namespace DecodingAttribution

/-- Theorem 1. The synthetic posterior is supported on valid, equal-length alignments. -/
theorem toyPosterior :
    ∀ A ∈ toyDraws, Valid toyLengths A ∧ A.length = 4 ∧ (pairs A).card = 7 := by
  sorry

/-- Theorem 1. Strict preference for the singleton tail under the historical objective. -/
theorem toyMaximizer :
    Maximizes toyLengths toyDraws toyDecode ∧
    ∀ B : Alignment 4, Maximizes toyLengths toyDraws B →
      B.length = 5 ∧ pairs B = pairs [anchor] ∧
      ∀ R ∈ toyDraws, expansion B R = 5/4 ∧ precision B R = 1 ∧ «recall» B R = 6/7 := by
  sorry

/-- Theorem 2. The pair intersection is itself realized by splitting reference columns. -/
theorem common_alignment {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R) :
    Valid lengths (overlapAlignment B R) ∧
      pairs (overlapAlignment B R) = pairs B ∩ pairs R := by
  sorry

/-- Theorem 2. Each attribution corner is compatible with the same point alignments. -/
theorem attributionCorners {m : ℕ} (lengths : Counts m) (B R : Alignment m)
    (hB : Valid lengths B) (hR : Valid lengths R)
    (hM : (misses B R).Nonempty) :
    let M := (misses B R).card
    ∀ triple ∈ ([(M, 0, 0), (0, M, 0), (0, 0, M)] : List (ℕ × ℕ × ℕ)),
      ∃ S E : Alignment m, Valid lengths S ∧ Valid lengths E ∧
        pairs B ∩ pairs R ⊆ pairs E ∧ pairs E ⊆ pairs S ∧ pairs S ⊆ pairs R ∧
        attribution B R S E = triple := by
  sorry

/-- Section 4. The draw-mean «recall» is the mean inclusion probability of reference pairs. -/
theorem recall_mean_frequency {m : ℕ} (draws : List (Alignment m)) (R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) :
    mean (draws.map fun A => «recall» A R) =
      (∑ e ∈ pairs R, pairFrequency draws e) / (pairs R).card := by
  sorry

/-- Section 4. Signed decomposition of «recall» loss and expansion on fixed draws. -/
theorem same_draw_decomposition {m : ℕ} (draws : List (Alignment m)) (B R : Alignment m)
    (hDraws : draws ≠ []) (hR : (pairs R).Nonempty) (hColumns : R ≠ []) :
    (1 - «recall» B R =
      (1 - mean (draws.map fun A => «recall» A R)) +
        (mean (draws.map fun A => «recall» A R) - «recall» B R)) ∧
    (expansion B R - 1 =
      (mean (draws.map fun A => (A.length : ℚ)) / R.length - 1) +
        ((B.length : ℚ) - mean (draws.map fun A => (A.length : ℚ))) / R.length) := by
  sorry

end DecodingAttribution
