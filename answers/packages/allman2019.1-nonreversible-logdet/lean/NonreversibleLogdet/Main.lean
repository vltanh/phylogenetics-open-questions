import NonreversibleLogdet.Mixture
import NonreversibleLogdet.Determinant
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open Matrix MeasureTheory

noncomputable section

namespace NonreversibleLogdet

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- The scaled log-det score; in a common-marginal model `g` is the product
of the tip marginal probabilities and `d` is the alphabet size. -/
def logdetScore (d g : ℝ) (F : Matrix n n ℝ) : ℝ :=
  (Real.log g - Real.log F.det) / d

/-- Main continuous-mixture theorem. The input laws are transported through K;
stationarity and reversibility are not assumed. -/
theorem mixture_determinant_order
    (μ : Measure Ω) (hμ : μ Set.univ ≠ 0)
    (ρ π : Ω → n → ℝ) (P K : Ω → Matrix n n ℝ)
    (hρ : ∀ ω i, 0 < ρ ω i)
    (hK : ∀ ω, MarkovTransport (ρ ω) (π ω) (K ω))
    (hProw : ∀ ω i, ∑ j, P ω i j = 1)
    (hPinj : ∀ ω, Function.Injective (P ω).mulVec)
    (hFarInj : ∀ ω, Function.Injective (K ω * P ω).mulVec)
    (hNearInt : EntriesIntegrable μ (fun ω => gram (π ω) (P ω)))
    (hFarInt : EntriesIntegrable μ (fun ω => gram (ρ ω) (K ω * P ω)))
    (x : n → ℝ) (hx : Nonconstant x)
    (S : Set Ω) (hS : 0 < μ S)
    (hKpos : ∀ ω ∈ S, ∀ i j, 0 < K ω i j) :
    (expected μ (fun ω => gram (π ω) (P ω)) -
      expected μ (fun ω => gram (ρ ω) (K ω * P ω))).PosSemidef ∧
    0 < (expected μ (fun ω => gram (ρ ω) (K ω * P ω))).det ∧
    (expected μ (fun ω => gram (ρ ω) (K ω * P ω))).det <
      (expected μ (fun ω => gram (π ω) (P ω))).det := by
  let F : Ω → Matrix n n ℝ := fun ω => gram (π ω) (P ω)
  let G : Ω → Matrix n n ℝ := fun ω => gram (ρ ω) (K ω * P ω)
  have hG : (expected μ G).PosDef := expected_posDef μ G hμ hFarInt
    (fun ω => gram_posDef (ρ ω) (hρ ω) (K ω * P ω) (hFarInj ω))
  have horder : ∀ ω, (F ω - G ω).PosSemidef := fun ω =>
    gram_contracts (ρ ω) (π ω) (fun i => (hρ ω i).le) (K ω) (P ω) (hK ω)
  have hdiff : (expected μ F - expected μ G).PosSemidef := by
    rw [← expected_sub μ F G hNearInt hFarInt]
    exact expected_posSemidef μ _ (entriesIntegrable_sub μ F G hNearInt hFarInt) horder
  have hne : expected μ F ≠ expected μ G :=
    expected_ne_of_strict_contrast μ F G hNearInt hFarInt horder x S hS
      (fun ω hω => gram_strict_contrast (ρ ω) (π ω) (hρ ω)
        (K ω) (P ω) (hK ω) (hKpos ω hω) (hProw ω) (hPinj ω) x hx)
  exact ⟨hdiff, hG.det_pos, det_lt_of_posDef_sub_posSemidef hG hdiff hne⟩

/-- Determinant ordering is exactly the log-det distance ordering when the
normalization and alphabet size agree. -/
theorem logdetScore_lt_of_det_lt (d g : ℝ) (hd : 0 < d)
    (A B : Matrix n n ℝ) (hA : 0 < A.det) (hAB : A.det < B.det) :
    logdetScore d g B < logdetScore d g A := by
  have hlog : Real.log A.det < Real.log B.det := Real.log_lt_log hA hAB
  unfold logdetScore
  exact div_lt_div_of_pos_right (sub_lt_sub_left hlog _) hd

end NonreversibleLogdet
