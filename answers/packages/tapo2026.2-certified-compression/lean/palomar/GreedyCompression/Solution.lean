module

public import GreedyCompression.Defs

set_option autoImplicit false

@[expose] public section

namespace GreedyCompressionChallenge

open GreedyCompression

open scoped BigOperators

theorem pauplin_insertion_score (T : Tree) (hT : Binary T)
    (e : Edge) (he : e ∈ T.edges) (x v : Nat) (hx : x ∉ T.vertices)
    (hv : v ∉ T.vertices) (hDistinct : x ≠ v) (D : Dissimilarity)
    (hD : ∀ i j, D i j = D j i) :
    Pauplin (Insert T e x v) D - Pauplin T D = AddScore T e D D x := by
  sorry

theorem cross_law_total_variation (T : Tree) (hT : Binary T)
    (e f : Edge) (he : e ∈ T.edges) (hf : f ∈ T.edges) :
    (∑ p ∈ leafPairs T, |CrossProb T e p.1 p.2 - CrossProb T f p.1 p.2|) / 2 =
      1 - 1 / (2 : ℝ)^(Separation T e f) := by
  sorry

theorem factor_cross_mean (T : Tree) (hT : Binary T) (e : Edge) (he : e ∈ T.edges)
    (r : Nat) (F : SymmetricFactor r) :
    CrossMean T e (Model F) =
      Average T e e.1 F.offsets + Average T e e.2 F.offsets +
      ∑ a, F.coefficients a * Average T e e.1 (fun i => F.values i a) *
        Average T e e.2 (fun i => F.values i a) := by
  sorry

theorem compressed_margin_bound (T : Tree) (hT : Binary T)
    (e f : Edge) (he : e ∈ T.edges) (hf : f ∈ T.edges)
    (D approx : Dissimilarity) (lo hi : ℝ) (hResidual : ResidualIn T D approx lo hi)
    (x : Nat) :
    |(AddScore T e D approx x - AddScore T f D approx x) -
      (AddScore T e D D x - AddScore T f D D x)| ≤ Bound T e f lo hi := by
  sorry

theorem compressed_winner_certified (T : Tree) (hT : Binary T)
    (e : Edge) (he : e ∈ T.edges) (D approx : Dissimilarity) (lo hi : ℝ)
    (hResidual : ResidualIn T D approx lo hi) (x : Nat)
    (hGap : ∀ f ∈ T.edges, f ≠ e →
      Bound T e f lo hi < AddScore T f D approx x - AddScore T e D approx x) :
    ∀ f ∈ T.edges, f ≠ e → AddScore T e D D x < AddScore T f D D x := by
  sorry

theorem omitted_contrast_reverses_near_tie (eta s : ℝ)
    (hs : 0 < s) (hEta : s < eta / 2) :
    -s / 2 < 0 ∧ 0 < -s / 2 + eta / 4 := by
  sorry

end GreedyCompressionChallenge
