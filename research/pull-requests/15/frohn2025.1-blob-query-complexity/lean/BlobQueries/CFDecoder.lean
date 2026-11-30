module

public import BlobQueries.CFDefs
public import BlobQueries.TraceReplay
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace BlobQueries

/-- The strict-cut decoder accepts both ordinary and anomalous matching CFs. -/
theorem exactCF_first (p : ConcordanceFactors)
    (heq : p 1 = p 2) (hne : p 0 ≠ p 1) : exactCF p = .first := by
  have hne' : p 0 ≠ p 2 := by simpa [← heq] using hne
  simp [exactCF, decodeEqualities, heq, hne, hne']

/-- A deterministic error certificate recovers every equality in the CF triple.
The strict coordinate error permits equality in the two margin conditions. -/
theorem cf_gap_stability (p observed : ConcordanceFactors)
    (margin error threshold : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < error)
    (hlow : 2 * error ≤ threshold) (hhigh : threshold + 2 * error ≤ margin)
    (i j : Fin 3) :
    (|observed i - observed j| ≤ threshold) ↔ p i = p j := by
  have hi := abs_lt.mp (herr i)
  have hj := abs_lt.mp (herr j)
  constructor
  · intro hclose
    by_contra hne
    have hs := hsep i j hne
    have hc := abs_le.mp hclose
    have habs : |p i - p j| < threshold + 2 * error := by
      apply abs_lt.mpr
      constructor <;> linarith
    linarith
  · intro heq
    apply abs_le.mpr
    constructor <;> linarith

/-- Threshold classification is identical to the exact strict-cut oracle. -/
theorem thresholdCF_stable (p observed : ConcordanceFactors)
    (margin error threshold : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < error)
    (hlow : 2 * error ≤ threshold) (hhigh : threshold + 2 * error ≤ margin) :
    thresholdCF threshold observed = exactCF p := by
  unfold thresholdCF exactCF
  simp only [cf_gap_stability p observed margin error threshold hsep herr hlow hhigh 0 1,
    cf_gap_stability p observed margin error threshold hsep herr hlow hhigh 0 2,
    cf_gap_stability p observed margin error threshold hsep herr hlow hhigh 1 2]

/-- An error below one quarter of the nonzero CF gap is sufficient. -/
theorem thresholdCF_quarter_margin (p observed : ConcordanceFactors)
    (margin : ℝ) (hsep : CFSeparated margin p)
    (herr : ∀ i, |observed i - p i| < margin / 4) :
    thresholdCF (margin / 2) observed = exactCF p := by
  apply thresholdCF_stable p observed margin (margin / 4) (margin / 2) hsep herr
  all_goals linarith

/-- Only CF errors on the fixed exact execution's requests need be controlled.
Adaptive requests and reuse of the same gene-tree data cause no extra condition. -/
theorem cf_program_replay {κ α : Type} (program : OracleProgram κ α)
    (trueCF observedCF : κ → ConcordanceFactors) (margin : ℝ)
    (hsep : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      CFSeparated margin (trueCF q))
    (herr : ∀ q ∈ (evalOracle (fun q => exactCF (trueCF q)) program).queries,
      ∀ i, |observedCF q i - trueCF q i| < margin / 4) :
    evalOracle (fun q => thresholdCF (margin / 2) (observedCF q)) program =
      evalOracle (fun q => exactCF (trueCF q)) program := by
  apply evalOracle_replay
  intro q hq
  exact thresholdCF_quarter_margin (trueCF q) (observedCF q) margin
    (hsep q hq) (herr q hq)

end BlobQueries
