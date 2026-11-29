import PairwiseInformation.Main
import PairwiseInformation.Conditional
import PairwiseInformation.Size
import PairwiseInformation.Boundary
import PairwiseInformation.Concrete
import PairwiseInformation.Information
import PairwiseInformation.Fisher

namespace PairwiseInformationChallenge
open PairwiseInformation

theorem same_summary_iff (x y : Counts) : summary x = summary y ↔
    x.a + x.b = y.a + y.b ∧ x.a + x.c = y.a + y.c ∧
    x.a + x.d = y.a + y.d ∧ x.e + 2 * y.a = y.e + 2 * x.a := by
  exact PairwiseInformation.same_summary_iff x y

theorem reconstruct_summary (x : Counts) : reconstruct (summary x) x.a = x := by
  exact PairwiseInformation.reconstruct_summary x

theorem sufficient_iff_constant_odds {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, Positive (p θ)) (n : ℕ) (hn : 3 ≤ n) :
    RatioSufficientAt p n ↔ ∀ θ η, odds (p θ) = odds (p η) := by
  exact PairwiseInformation.sufficient_iff_constant_odds p hp n hn

theorem all_lengths_sufficient_iff_cubic {Θ : Type*} (p : Θ → Weights) :
    (∀ n, RatioSufficientAt p n) ↔ ∀ θ η, CubicCompatible (p θ) (p η) := by
  exact PairwiseInformation.all_lengths_sufficient_iff_cubic p

theorem sufficient_iff_cubic {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, (p θ).a ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    RatioSufficientAt p n ↔ ∀ θ η, CubicCompatible (p θ) (p η) := by
  exact PairwiseInformation.sufficient_iff_cubic p hp n hn

theorem conditional_tilt {p : Weights} (hp : Positive p) (s : Summary)
    (anchor x : Counts) (ha : summary anchor = s) (hx : summary x = s) :
    conditional p s x =
      tiltWeight p anchor x / ∑ y ∈ fibre s, tiltWeight p anchor y := by
  exact PairwiseInformation.conditional_tilt hp s anchor x ha hx

theorem fibre_card_le (s : Summary) : (fibre s).card ≤ s.n / 3 + 1 := by
  exact PairwiseInformation.fibre_card_le s

theorem maximum_fibre_size (n : ℕ) :
    ∃ s : Summary, s.n = n ∧ (fibre s).card = n / 3 + 1 := by
  exact PairwiseInformation.maximum_fibre_size n

theorem symmetricStar_odds_differ {k : ℝ} (hk : 3 ≤ k) :
    odds (symmetricStar k (1 / 2)) < odds (symmetricStar k (1 / 3)) := by
  exact PairwiseInformation.symmetricStar_odds_differ hk

theorem information_loss_rank_one (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (p dp dq : Weights) :
    fullInformation Ω w p dp dq - compressedInformation Ω w p dp dq =
      missingCountVariance Ω w * scoreContrast p dp * scoreContrast p dq := by
  exact PairwiseInformation.information_loss_rank_one Ω w hw p dp dq

theorem dna_local_information_preserved (Ω : Finset Counts) (w : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (dq : Weights) :
    fullInformation Ω w (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
      (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) dq =
    compressedInformation Ω w (symmetricTripod 4 (1 / 3) (1 / 3) (1 / 3))
      (tripodDerivativeFirst 4 (1 / 3) (1 / 3)) dq := by
  exact PairwiseInformation.dna_local_information_preserved Ω w hw dq

end PairwiseInformationChallenge
