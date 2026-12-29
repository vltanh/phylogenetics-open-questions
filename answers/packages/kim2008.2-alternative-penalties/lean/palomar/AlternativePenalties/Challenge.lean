import AlternativePenalties.Defs

open scoped BigOperators
open MeasureTheory

namespace AlternativePenalties

theorem homogeneous_raw_entropy_differs :
    entropy (![1, 0] : Vec 2) = 0 ∧
      entropy (![1/2, 1/2] : Vec 2) = Real.log 2 := by
  sorry

theorem entropy_center_identity {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (c : Vec k) (ha : posSimplex a) (hp : ∀ i, simplex (p i))
    (_hc : simplex c) (hs : ∀ j, 0 < average a p j → 0 < c j) :
    (∑ i, a i * kl (p i) c) = jensenShannon a p + kl (average a p) c := by
  sorry

theorem centered_entropy_zero {n k : ℕ} (a : Vec n) (p : Fin n → Vec k)
    (ha : posSimplex a) (hp : ∀ i, simplex (p i)) :
    0 ≤ jensenShannon a p ∧ (jensenShannon a p = 0 ↔ ∀ i j, p i = p j) := by
  sorry

theorem marginal_entropy_gap {K : ℕ} (π l q : Vec K)
    (hπ : posSimplex π) (hl : ∀ k, 0 < l k) (hq : simplex q) :
    Real.log (siteMix π l) - ((∑ k, q k * Real.log (l k)) - kl q π) =
      kl q (ratePosterior π l) := by
  sorry

theorem hard_marginal_disagreement :
    let c₁ := jcPair (1/2) true
    let c₂ := jcPair (1/4) true
    let d₁ := jcPair (1/2) false
    let d₂ := jcPair (1/4) false
    c₁ * c₂ < ((c₁ + c₂) / 2)^2 ∧
      (c₁ + c₂) / 2 * ((d₁ + d₂) / 2) < c₁ * d₂ ∧
      c₂ * d₁ < c₁ * d₂ := by
  sorry

theorem olsen_profile {n b : ℕ} (a : Vec n) (B : Fin n → Vec b)
    (ha : posSimplex a) (hB : ∀ i e, 0 ≤ B i e)
    (hW : 0 < profileDenom a B) (v : Vec b) :
    simplex (olsenCenter a B) ∧
      olsenScore a B v = olsenPenalty a B +
        profileDenom a B * normSq (v - olsenCenter a B) := by
  sorry

theorem olsen_zero_iff_proportional {n b : ℕ} [NeZero b] (a : Vec n) (B : Fin n → Vec b)
    (ha : posSimplex a) (hB : ∀ i e, 0 ≤ B i e) :
    olsenPenalty a B = 0 ↔
      ∃ v : Vec b, simplex v ∧ ∀ i e, B i e = totals B i * v e := by
  sorry

theorem enough_moments {K q : ℕ} (r p w : Vec K)
    (hr : Function.Injective r) (hq : K ≤ q + 1)
    (hp : simplex p) (hw : simplex w)
    (hm : rateMoments (q := q) r p = rateMoments r w) : p = w := by
  sorry

theorem too_few_moments {K q : ℕ} (r π : Vec K)
    (hπ : posSimplex π) (hq : q + 1 < K) :
    ∃ w : Vec K, posSimplex w ∧ w ≠ π ∧
      rateMoments (q := q) r w = rateMoments r π := by
  sorry

theorem conditional_gradient_certificate {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π w v : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hw : simplex w) (hv : simplex v)
    (strength : ℝ) (hstrength : 0 ≤ strength) (M : ℝ)
    (hM : ∀ k, penalizedGrad (q := q) f p r π strength w k ≤ M) :
    penalizedMix (q := q) f p r π strength v - penalizedMix (q := q) f p r π strength w ≤
      M - inner (penalizedGrad (q := q) f p r π strength w) w := by
  sorry

theorem marginal_mixture_optimizer {n K q : ℕ}
    (f : Vec n) (p : Fin n → Vec K) (r π : Vec K)
    (hf : simplex f) (hp : ∀ i k, 0 < p i k) (hπ : simplex π)
    (strength σ : ℝ) (hstrength : 0 < strength) (hσ : 0 < σ)
    (hcoer : ∀ z : Vec K, (∑ k, z k) = 0 →
      σ^2 * normSq z ≤ normSq (rateMoments (q := q) r z)) :
    ∃! w : Vec K, simplex w ∧
      (∀ v, simplex v → penalizedMix (q := q) f p r π strength v ≤ penalizedMix (q := q) f p r π strength w) ∧
      norm2 (w - π) ≤ norm2 (center (llGradient f p π)) / (strength * σ^2) := by
  sorry

theorem quantized_rate_law_bound {Ω : Type} [Fintype Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (p : ℝ → Ω → ℝ)
    (quant : ℝ → ℝ) (hquant : Measurable quant)
    (hm : ∀ x, Measurable (fun r => p r x)) (hp : ∀ r, atomLaw (p r))
    (R h C : ℝ) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (hbin : ∀ r, r ≤ R → |quant r - r| ≤ h)
    (hker : ∀ r s, totalVariation (p r) (p s) ≤ C * |r - s|) :
    totalVariation (rateMixture ν p) (rateMixture ν (p ∘ quant)) ≤
      C * h + (ν (Set.Ioi R)).toReal := by
  sorry

end AlternativePenalties
