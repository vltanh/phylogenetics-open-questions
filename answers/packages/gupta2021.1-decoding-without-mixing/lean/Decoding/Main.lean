module

public import Decoding.Model

@[expose] public section

namespace Decoding

/-- Theorem 1. Bounds for residue discrepancies and both pair-error counts. -/
theorem traceCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (decoded : IsDecoder rows samples A)
    (γ : ℝ) (positive : 0 < γ) (small : γ ≤ 1/2) :
    (mismatch A B : ℝ) ≤
      min (3 * risk samples B) ((unsupported samples B γ : ℝ) + modalGap samples A / (2*γ)) ∧
    (SupportedPath rows samples B → (mismatch A B : ℝ) ≤ 2 * risk samples B) ∧
    missingPairs A B ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 ∧
    missingPairs B A ≤ ((n - 1 : ℕ) : ℝ) * (mismatch A B : ℝ) / 2 := by
  sorry

/-- Theorem 2. Correct weighted decoding from either initial mode. -/
theorem decoderSuccess (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  sorry

/-- Theorem 2. Integrated stationary autocorrelation time and asymptotic effective sample size. -/
theorem stationaryScalarESS (m : ℕ) (δ : ℝ) (positive : 0 < δ) (small : δ < 1/2) :
    act δ = (1-δ)/δ ∧ ess m δ = (m : ℝ)*δ/(1-δ) := by
  sorry

/-- Theorem 2. A lower bound for total variation of the nonstationary alignment marginal. -/
theorem alignmentTV (b m : ℕ) (δ : ℝ) (blocks : 1 ≤ b)
    (positive : 0 < δ) (small : δ < 1/2) :
    (1-2*δ)^m/2 * (1 - 2 * Real.exp (-9*(b : ℝ)/200)) ≤
      tv (nonstationaryAlignment b m δ) (stationaryAlignment b) := by
  sorry

end Decoding
