module
public import Decoding.Modal
public import Decoding.Incidence
public import Decoding.Matched
public import Decoding.Majority

@[expose] public noncomputable section

namespace Decoding

/-- The gain over the average score reduces the allowable error. The
inequality holds even for an output outside the emitted graph. -/
theorem scoreCertificate {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (candidate : WellFormed rows A) :
    (mismatch A B : ℝ) ≤ 2 * (risk samples B +
      ((samples.map (score samples)).sum / samples.length) - score samples A) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => squareBound good candidate reference x)
  rw [Finset.sum_boole, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← riskAt nonempty good reference, ← traceAverage good, ← scoreAt candidate] at h
  exact h

/-- The universal trace bound uses only the feasibility of the samples. -/
theorem sharpTrace {X : Type} [DecidableEq X] [Fintype X] {n : ℕ}
    (rows : Rows X n) (samples : List (Alignment X)) (A B : Alignment X)
    (nonempty : samples ≠ []) (good : ∀ s ∈ samples, WellFormed rows s)
    (reference : WellFormed rows B) (decoded : IsDecoder rows samples A) :
    (mismatch A B : ℝ) ≤ 2 * risk samples B := by
  have h : average samples (score samples) ≤ score samples A := by
    refine (avgMono (l := samples) (f := score samples)
      (g := fun _ => score samples A) ?_).trans (avgConst samples nonempty _).le
    intro s hs
    refine decoded.2 s ⟨good s hs, ?_⟩
    intro pre post c e
    exact ⟨s,hs,pre,post,e,rfl⟩
  unfold average at h
  linarith [scoreCertificate rows samples A B nonempty good reference decoded.1.1]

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
  have h := sharpTrace rows samples A B nonempty good reference decoded
  have hp : 0 ≤ (mismatch A B : ℝ) := by positivity
  have hγ : 0 < γ ∧ γ ≤ 1/2 := ⟨positive, small⟩
  refine ⟨le_min (by linarith) (modalCertificate good decoded.1.1 reference γ hγ.1),
    fun _ => h, (pairIncidences A reference).2, ?_⟩
  rw [mismatchSymm]
  exact (pairIncidences B decoded.1.1).2

theorem decoderGeometric (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * (49/50 : ℝ)^m ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  exact majorityMass b m δ start blocks sites positive small _ (matchedPath blocks)

theorem decoderSuccess (b m : ℕ) (δ : ℝ) (start : Bool)
    (blocks : 1 ≤ b) (sites : 1 ≤ m) (positive : 0 < δ) (small : δ < 1/2) :
    1 - (b : ℝ) * Real.exp (-(m : ℝ)/50) ≤ mass (traceLaw b δ m start) (fun bits =>
      let trace := bits.map asAlignment
      let B := asAlignment (fun _ : Fin b => true)
      IsDecoder (blockRows b) trace B ∧
      ∀ A, IsDecoder (blockRows b) trace A → mismatch A B = 0) := by
  exact majorityExp b m δ start blocks sites positive small _ (matchedPath blocks)

end Decoding
