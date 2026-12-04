import NCMAIC.Defs

open scoped BigOperators ENNReal

namespace NCMAICChallenge

open NCMAIC

theorem native_constant_mle {V Leaf : Type} [Fintype V] [DecidableEq V]
    [Fintype Leaf] [Nonempty Leaf] (T : Tree V Leaf) {r : ℕ} (hr : 2 ≤ r)
    (a : Fin r) (x : V → ℝ)
    (hfit : IsFit (patternProbability T r) LegalFidelity (fun _ => a) x) :
    ∀ v ≠ T.root, x v = 1 := by
  sorry

theorem native_risk_infinite {V Leaf : Type} [Fintype V] [DecidableEq V]
    [Fintype Leaf] (T : Tree V Leaf) (hLeaves : 2 ≤ Fintype.card Leaf)
    {r : ℕ} (hr : 2 ≤ r) (trueLengths : V → ℝ)
    (htrue : ∀ v ≠ T.root, 0 < trueLengths v)
    (fit : Pattern Leaf r → V → ℝ)
    (hfit : ∀ p, IsFit (patternProbability T r) LegalFidelity p (fit p)) :
    (∀ p, 0 < patternProbability T r (fit p) p) ∧
      extendedRisk (patternProbability T r (fidelity trueLengths))
        (fun p => patternProbability T r (fit p)) = ⊤ := by
  sorry

theorem compact_constant_mle {V Leaf : Type} [Fintype V] [DecidableEq V]
    [Fintype Leaf] [Nonempty Leaf] (T : Tree V Leaf) {r : ℕ} (hr : 2 ≤ r)
    (a : Fin r) (eta L : ℝ) (heta : 0 < eta) (hL : eta ≤ L) (lengths : V → ℝ)
    (hfit : IsFit (fun t => patternProbability T r (fidelity t))
      (LegalLength eta L) (fun _ => a) lengths) :
    ∀ v ≠ T.root, lengths v = eta := by
  sorry

theorem compact_risk_lower {V Leaf : Type} [Fintype V] [DecidableEq V]
    [Fintype Leaf] [DecidableEq Leaf] (T : Tree V Leaf) (hLeaves : 2 ≤ Fintype.card Leaf)
    {r : ℕ} (hr : 2 ≤ r) (a : Fin r)
    (eta L : ℝ) (heta : 0 < eta) (hL : eta ≤ L)
    (hh : ((Fintype.card V - 1 : ℕ) : ℝ) * eta < 1)
    (trueLengths : V → ℝ) (htrue : LegalLength eta L trueLengths)
    (fit : Pattern Leaf r → V → ℝ)
    (hfit : ∀ p, IsFit (fun t => patternProbability T r (fidelity t))
      (LegalLength eta L) p (fit p)) :
    let p := patternProbability T r (fidelity trueLengths)
    let d : ℝ := (Fintype.card V - 1 : ℕ)
    let c := p (fun _ => a) * (∑ y : Pattern Leaf r,
      if (∃ i j : Leaf, y i ≠ y j) then p y else 0)
    0 < c ∧ ENNReal.ofReal (c * (-Real.log (d * eta))) ≤
      extendedRisk p (fun x => patternProbability T r (fidelity (fit x))) := by
  sorry

theorem optimism_quadratic {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0) :
    0 < slopePlus b * slopeLog a b lo hi ∧
      ∃ u v : ℝ, ∀ t ∈ Set.Icc lo hi,
        replicateRisk (affine a b t) (affineFit a b lo hi) -
          training (affine a b t) (affineFit a b lo hi) =
        u + v*t - (slopePlus b * slopeLog a b lo hi)*t^2 := by
  sorry

theorem training_only_lower {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ W : (Fin n → α) → ℝ,
      ∃ theta : Fin n → ℝ, (∀ i, theta i ∈ Set.Ioo lo hi) ∧
        c ≤ expectedAbsoluteError a b lo hi theta W := by
  sorry

theorem paired_cross_score {α : Type} (q : α → α → ℝ) (x y : α) :
    pairedTraining q x y + pairedCorrection q x y =
      -(Real.log (q x y) + Real.log (q y x))/2 := by
  unfold pairedTraining pairedCorrection
  ring

theorem paired_unbiased {α : Type} [Fintype α] (p : α → ℝ) (q : α → α → ℝ)
    (hp : IsProbability p) (hq : ∀ x y, 0 < q x y) :
    (∑ x : α, ∑ y : α, p x * p y * pairedCorrection q x y) =
      replicateRisk p q - training p q := by
  sorry

theorem binomial_correction (m : ℕ) (hm : 0 < m) (lo hi p : ℝ)
    (ha : 0 < lo) (hb : lo < hi) (hc : hi < 1 / 2) (hp : p ∈ Set.Icc lo hi) :
    binomialOptimism m lo hi p =
      m*p*(1-p)*(∑ k ∈ Finset.range m,
        binomialWeight (m-1) k p *
          (clippedLogOdds m lo hi (k+1) - clippedLogOdds m lo hi k)) := by
  sorry

theorem replicated_aic (lo hi a b : ℝ)
    (ha : 0 < lo) (hlo : lo < a) (hab : a ≤ b) (hhi : b < hi) (hb : hi < 1/2) :
    ∀ eps > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ p ∈ Set.Icc a b,
      |binomialOptimism m lo hi p - 1| < eps := by
  sorry

end NCMAICChallenge
