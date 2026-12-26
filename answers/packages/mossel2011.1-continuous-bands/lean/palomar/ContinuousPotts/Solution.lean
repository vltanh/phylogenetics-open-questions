import ContinuousPotts.Defs

open scoped BigOperators
open ContinuousPotts

noncomputable section

namespace ContinuousPottsChallenge

theorem potts_product {q : ℕ} (hq : 2 ≤ q) (a c : ℝ) (i j : Fin q) :
    (∑ x : Fin q, channel q a i x * channel q c x j) = channel q (a*c) i j := by
  sorry

theorem call_transfer_tv {q : ℕ} {Y : Type} [Fintype Y]
    (P Q : Fin q → Y → ℝ) (hP : jointPMF P) (hQ : jointPMF Q)
    (D D' : Y → Fin q → ℝ) (hD : stochastic D) (hD' : stochastic D')
    (hbest : callSuccess Q D ≤ callSuccess Q D') :
    callSuccess P D - 2*jointTV P Q ≤ callSuccess P D' := by
  sorry

theorem complete_law_tv_scale (q b : ℕ) (hq : 2 ≤ q) (hb : 2 ≤ b)
    (cMin cMax sMin sMax : ℝ) (hc : 0 < cMin ∧ cMin ≤ cMax) (hs : 0 < sMin ∧ sMin ≤ sMax) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h B : ℕ) (p : Profile h B),
      (∀ d, cMin ≤ p.coeff d ∧ p.coeff d ≤ cMax) →
      ∀ (s u : Fin B → ℝ), (∀ j, sMin ≤ s j ∧ s j ≤ sMax) →
      (∀ j, sMin ≤ u j ∧ u j ≤ sMax) →
      ∀ labels : Equiv.Perm (Leaf b h),
        jointTV (rootLeafJoint (q := q) p s labels) (rootLeafJoint (q := q) p u labels) ≤
          C * Real.sqrt (profileCost b p s u) := by
  sorry

theorem centered_agreement_ratio (q : ℕ) (hq : 2 ≤ q) (eta child parent : ℝ)
    (heta : 0 < eta) :
    centered q (matchMean q eta (2*child+2*parent)) /
      centered q (matchMean q eta (2*child)) = Real.exp (-2*parent) := by
  sorry

theorem agreement_rank_separation (q : ℕ) (hq : 2 ≤ q)
    (eta f g d d' : ℝ) (heta : 0 < eta) (hf : 0 < f)
    (hd : d ≤ 4*g) (hd' : d+2*f ≤ d') :
    ((q : ℝ)-1)/(q : ℝ) * eta^2 * Real.exp (-4*g) * (1-Real.exp (-2*f)) ≤
      matchMean q eta d-matchMean q eta d' := by
  sorry

theorem band_error_edge_sum (b h B : ℕ) (hb : 2 ≤ b) (p : Profile h B)
    (s u : Fin B → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (herr : ∀ j, (s j-u j)^2 ≤ a/((b : ℝ)^(deepestIndex p j))) :
    profileCost b p s u ≤ (B : ℝ)*a*(b : ℝ)^2/((b : ℝ)-1) := by
  sorry

theorem complete_band_reconstruction (q b : ℕ) (hq : 2 ≤ q) (hb : 2 ≤ b)
    (cMin cMax sMin sMax : ℝ) (hc : 0 < cMin ∧ cMin ≤ cMax) (hs : 0 < sMin ∧ sMin ≤ sMax)
    (rho : ℝ) (hrho : 0 < rho)
    (hASR : ∀ h, 1/(q : ℝ)+rho ≤ homogeneousSuccess b h q (cMax*sMax)) :
    ∃ learn : (h B k : ℕ) → Profile h B →
      (Fin (B+1) → Fin k → Pattern b h q) →
      ((Leaf b h → Leaf b h → ℕ) × (Fin B → ℝ)),
    ∃ C : ℝ, 0 < C ∧ ∀ (h B k : ℕ) (p : Profile h B),
      1 ≤ h → 1 ≤ B → (∀ d, cMin ≤ p.coeff d ∧ p.coeff d ≤ cMax) →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      C*(Real.log (((b : ℝ)^h)*(B : ℝ)/δ) +
        (B : ℝ)*Real.log (((B : ℝ)+1)/δ)) ≤ (k : ℝ) →
      ∀ s : Fin B → ℝ, (∀ j, sMin ≤ s j ∧ s j ≤ sMax) →
      ∀ labels : Equiv.Perm (Leaf b h),
      1-δ ≤ ∑ batch : Fin (B+1) → Fin k → Pattern b h q,
        if (learn h B k p batch).1 = unitLeafMetric labels ∧
          (∀ j, |(learn h B k p batch).2 j - s j| ≤
            C * Real.sqrt (Real.log (((B : ℝ)+1)/δ) /
              ((k : ℝ)*(b : ℝ)^(deepestIndex p j)))) then
          ∏ r, ∏ i, patternLaw p s labels (batch r i)
        else 0 := by
  sorry

end ContinuousPottsChallenge
