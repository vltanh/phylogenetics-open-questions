module

public import QuartetExponent.Main

@[expose] public section

namespace QuartetExponentChallenge

open QuartetExponent

/-- Lemma 3: the near-diameter count for unordered pairs. -/
theorem long_pair_count {n : ℕ} (hn : 4 ≤ n) (T : Tree n) (j : ℕ) :
    (longPairs T j).card ≤ 9 * (j + 1)^2 := by
  exact QuartetExponent.long_pair_count hn T j

/-- Theorem 1: homogeneous maximum-diameter models and the local lower bound. -/
theorem local_sample_lower {n : ℕ} (hn : 5 ≤ n) (g : ℝ) (hg : 0 < g) :
    ∃ (T₀ T₁ : JCTree n) (S : Quartet n),
      Homogeneous T₀ g ∧ Homogeneous T₁ g ∧
      diameter T₀.toTree = n - 1 ∧ diameter T₁.toTree = n - 1 ∧
      trueCall T₀ S = some 1 ∧ trueCall T₁ S = some 2 ∧
      directedKL (localMass T₀ S) (localMass T₁ S) ≤
        8 * (theta n g)^2 / (1 - theta n g) ∧
      (6 ≤ n → ∃ z : Fin n,
        (∀ i, z ≠ S.taxa i) ∧
        metric T₀ z (S.taxa 2) = 3 * g ∧ metric T₁ z (S.taxa 2) = 5 * g) ∧
      ∀ (k : ℕ) (delta : ℝ) (rule : LocalRule k),
        0 < delta → delta < 1 / 2 →
        1 - delta ≤ correctProbability T₀ S rule →
        1 - delta ≤ correctProbability T₁ S rule →
        lowerSites n g delta ≤ (k : ℝ) := by
  exact QuartetExponent.local_sample_lower hn g hg

/-- Proposition 2: midpoint classification using a nearby auxiliary taxon.
The witness with these two distances is included in Theorem 1. -/
theorem nearby_pair_confidence {n k : ℕ} (T₀ T₁ : JCTree n)
    (x y : Fin n) (g delta : ℝ) (hg : 0 < g)
    (hd : 0 < delta) (hd' : delta < 1)
    (h₀ : metric T₀ x y = 3 * g) (h₁ : metric T₁ x y = 5 * g)
    (hk : 2 * Real.log (1 / delta) / (nearbyGap g)^2 ≤ (k : ℝ)) :
    1 - delta ≤ pairSuccess (k := k) T₀ x y g false ∧
    1 - delta ≤ pairSuccess (k := k) T₁ x y g true := by
  exact QuartetExponent.nearby_pair_confidence T₀ T₁ x y g delta hg hd hd' h₀ h₁ hk

/-- Theorem 4: simultaneous correct calls with arbitrary local completion. -/
theorem corrected_four_point_upper {n k : ℕ} (hn : 4 ≤ n)
    (f g delta : ℝ) (hf : 0 < f) (hfg : f ≤ g)
    (hd : 0 < delta) (hd' : delta < 1)
    (T : JCTree n) (hT : Within T f g)
    (complete : Quartet n → LocalAlignment k → Option Split)
    (hk : upperSites n f g delta ≤ (k : ℝ)) :
    1 - delta ≤ fullSuccess T complete := by
  exact QuartetExponent.corrected_four_point_upper hn f g delta hf hfg hd hd' T hT complete hk

end QuartetExponentChallenge
