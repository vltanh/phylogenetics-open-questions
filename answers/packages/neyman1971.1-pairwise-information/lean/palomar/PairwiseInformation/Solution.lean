import PairwiseInformation.Main
import PairwiseInformation.Conditional
import PairwiseInformation.ConditionalBoundary
import PairwiseInformation.FibreExact
import PairwiseInformation.RelativeEntropy
import PairwiseInformation.Size
import PairwiseInformation.Boundary
import PairwiseInformation.BoundaryFixed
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

theorem fibre_eq_interval (x : Counts) :
    fibre (summary x) =
      (Finset.Icc (x.a - min x.a (x.e / 2))
        (x.a + min x.b (min x.c x.d))).image (reconstruct (summary x)) := by
  exact PairwiseInformation.fibre_eq_interval x

theorem fibre_card_exact (x : Counts) :
    (fibre (summary x)).card =
      min x.b (min x.c x.d) + min x.a (x.e / 2) + 1 := by
  exact PairwiseInformation.fibre_card_exact x

theorem fibre_card_eq_one_iff (x : Counts) :
    (fibre (summary x)).card = 1 ↔
      (x.b = 0 ∨ x.c = 0 ∨ x.d = 0) ∧ (x.a = 0 ∨ x.e < 2) := by
  exact PairwiseInformation.fibre_card_eq_one_iff x

theorem fibre_eq_summary_interval (s : Summary) (hs : ∃ x, summary x = s) :
    fibre s =
      (Finset.Icc (s.n - (s.d12 + s.d13 + s.d23) / 2)
        (s.n - max s.d12 (max s.d13 s.d23))).image (reconstruct s) := by
  exact PairwiseInformation.fibre_eq_summary_interval s hs

theorem summary_feasible_iff (s : Summary) :
    (∃ x, summary x = s) ↔
      max s.d12 (max s.d13 s.d23) ≤ s.n ∧
        s.n - (s.d12 + s.d13 + s.d23) / 2 ≤
          s.n - max s.d12 (max s.d13 s.d23) := by
  exact PairwiseInformation.summary_feasible_iff s

theorem fibre_card_summary (s : Summary) (hs : ∃ x, summary x = s) :
    (fibre s).card =
      (s.n - max s.d12 (max s.d13 s.d23)) + 1 -
        (s.n - (s.d12 + s.d13 + s.d23) / 2) := by
  exact PairwiseInformation.fibre_card_summary s hs

theorem directFibre_eq_fibre (s : Summary) : directFibre s = fibre s := by
  exact PairwiseInformation.directFibre_eq_fibre s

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

theorem sufficient_iff_cubic_or_disjoint {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, Nonnegative (p θ)) (n : ℕ) (hn : 3 ≤ n) :
    RatioSufficientAt p n ↔ ∀ θ η,
      CubicCompatible (p θ) (p η) ∨ (¬ 3 ∣ n ∧ DisjointSupport (p θ) (p η)) := by
  exact PairwiseInformation.sufficient_iff_cubic_or_disjoint p hp n hn

theorem sufficient_all_supports {Θ : Type*} (p : Θ → Weights)
    (hp : ∀ θ, Nonnegative (p θ)) (n : ℕ) :
    RatioSufficientAt p n ↔ n < 3 ∨ ∀ θ η,
      CubicCompatible (p θ) (p η) ∨ (¬ 3 ∣ n ∧ DisjointSupport (p θ) (p η)) := by
  exact PairwiseInformation.sufficient_all_supports p hp n

theorem disjoint_boundary_periodicity (n : ℕ) (hn : 3 ≤ n) :
    CrossCompatibleAt ⟨0, 1 / 3, 1 / 3, 1 / 3, 0⟩
      ⟨1 / 2, 0, 0, 0, 1 / 2⟩ n ↔ ¬ 3 ∣ n := by
  exact PairwiseInformation.disjoint_boundary_periodicity n hn

theorem cross_compatible_iff_conditional {p q : Weights}
    (hp : Nonnegative p) (hq : Nonnegative q) (n : ℕ) :
    CrossCompatibleAt p q n ↔
      ∀ s, s.n = n → ∀ x ∈ fibre s,
        0 < (∑ y ∈ fibre s, mass p y) →
        0 < (∑ y ∈ fibre s, mass q y) →
        conditional p s x = conditional q s x := by
  exact PairwiseInformation.cross_compatible_iff_conditional hp hq n

theorem conditional_tilt {p : Weights} (hp : Positive p) (s : Summary)
    (anchor x : Counts) (ha : summary anchor = s) (hx : summary x = s) :
    conditional p s x =
      tiltWeight p anchor x / ∑ y ∈ fibre s, tiltWeight p anchor y := by
  exact PairwiseInformation.conditional_tilt hp s anchor x ha hx

theorem conditional_kl {p q : Weights} (hp : Positive p) (hq : Positive q)
    (s : Summary) (anchor : Counts) (ha : summary anchor = s) :
    (∑ x ∈ fibre s, conditional p s x *
      Real.log (conditional p s x / conditional q s x)) =
      (contrast p - contrast q) *
        (∑ x ∈ fibre s, conditional p s x * ((x.a : ℝ) - anchor.a)) +
      Real.log (∑ x ∈ fibre s, tiltWeight q anchor x) -
      Real.log (∑ x ∈ fibre s, tiltWeight p anchor x) := by
  exact PairwiseInformation.conditional_kl hp hq s anchor ha

theorem kl_chain_rule (Ω : Finset Counts) (w v : Counts → ℝ)
    (hw : ∀ x ∈ Ω, 0 < w x) (hv : ∀ x ∈ Ω, 0 < v x) :
    (∑ x ∈ Ω, w x * Real.log (w x / v x)) =
      ∑ s ∈ Ω.image summary,
        let F := Ω.filter (fun x => summary x = s)
        let W := ∑ x ∈ F, w x
        let V := ∑ x ∈ F, v x
        W * Real.log (W / V) +
          ∑ x ∈ F, w x * Real.log ((w x / W) / (v x / V)) := by
  exact PairwiseInformation.kl_chain_rule Ω w v hw hv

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
