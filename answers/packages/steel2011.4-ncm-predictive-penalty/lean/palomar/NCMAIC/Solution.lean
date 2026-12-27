module

public import NCMAIC.Main

public section

namespace NCMAICChallenge

open NCMAIC
open scoped BigOperators ENNReal

theorem paired_cross_score {α : Type} (q : α → α → ℝ) (x y : α) :
    pairedTraining q x y + pairedCorrection q x y =
      -(Real.log (q x y) + Real.log (q y x))/2 :=
  NCMAIC.paired_cross_score q x y

theorem paired_unbiased {α : Type} [Fintype α] (p : α → ℝ) (q : α → α → ℝ)
    (hp : IsProbability p) (_hq : ∀ x y, 0 < q x y) :
    (∑ x : α, ∑ y : α, p x * p y * pairedCorrection q x y) =
      replicateRisk p q - training p q :=
  NCMAIC.paired_unbiased p q hp _hq

theorem risk_infinite_of_zero {α : Type} [Fintype α] (p : α → ℝ) (fit : α → α → ℝ)
    (x y : α) (hx : 0 < p x) (hy : 0 < p y) (hzero : fit x y = 0) :
    extendedRisk p fit = ⊤ :=
  NCMAIC.risk_infinite_of_zero p fit x y hx hy hzero

theorem optimism_quadratic {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0) :
    0 < slopePlus b * slopeLog a b lo hi ∧
      ∃ u v : ℝ, ∀ t ∈ Set.Icc lo hi,
        replicateRisk (affine a b t) (affineFit a b lo hi) -
          training (affine a b t) (affineFit a b lo hi) =
        u + v*t - (slopePlus b * slopeLog a b lo hi)*t^2 :=
  NCMAIC.optimism_quadratic a b lo hi hb hprob hpos hnonzero

theorem independent_symmetric_prior_training {α : Type} {n : ℕ}
    (a b : α → ℝ) (mid width : ℝ) (data : Fin n → α) :
    (∑ choice : Fin n → Bool, ∏ i,
        (1 / 2 : ℝ) * affine a b (if choice i then mid + width else mid - width) (data i)) =
      ∏ i, affine a b mid (data i) :=
  NCMAIC.independent_symmetric_prior_training a b mid width data

theorem midpoint_predictive_risk_gap {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0)
    (mid width : ℝ) (hwidth : 0 < width)
    (hmid : mid ∈ Set.Icc lo hi) (hleft : mid - width ∈ Set.Icc lo hi)
    (hright : mid + width ∈ Set.Icc lo hi) :
    let R := fun t => replicateRisk (affine a b t) (affineFit a b lo hi)
    R mid - (R (mid - width) + R (mid + width)) / 2 =
      (slopePlus b * slopeLog a b lo hi) * width^2 ∧
    0 < (slopePlus b * slopeLog a b lo hi) * width^2 :=
  NCMAIC.midpoint_predictive_risk_gap a b lo hi hb hprob hpos hnonzero mid width hwidth hmid hleft hright

theorem affine_endpoint_fit {α : Type} (a b : α → ℝ) (lo hi : ℝ) (hle : lo ≤ hi)
    (x : α) : IsFit (affine a b) (fun t => t ∈ Set.Icc lo hi) x
      (if 0 < b x then hi else lo) :=
  NCMAIC.affine_endpoint_fit a b lo hi hle x

theorem constant_fidelity_eq_one_of_pair_bounds {r : ℕ} (hr : 2 ≤ r) (a : Fin r)
    (mass x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hmax : 1 / (r : ℝ) ≤ mass)
    (hbound : mass ≤ (1 / (r : ℝ)) * transition r (x*y) a a) : x = 1 :=
  NCMAIC.constant_fidelity_eq_one_of_pair_bounds hr a mass x y hx hy hmax hbound

theorem transition_comp {r : ℕ} (hr : 0 < r) (x y : ℝ) (a b : Fin r) :
    (∑ c : Fin r, transition r x a c * transition r y c b) = transition r (x*y) a b :=
  NCMAIC.transition_comp hr x y a b

theorem paired_correction_nonnegative {α : Type} (q : α → α → ℝ) (x y : α)
    (hxy : 0 < q x y) (hyx : 0 < q y x)
    (hx : q y x ≤ q x x) (hy : q x y ≤ q y y) :
    0 ≤ pairedCorrection q x y :=
  NCMAIC.paired_correction_nonnegative q x y hxy hyx hx hy

theorem absolute_risk_two_priors {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (w a : α → ℝ) (v b : β → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (heq : (∑ x, p x * w x) = ∑ y, q y * v y) :
    |(∑ x, p x * a x) - ∑ y, q y * b y| ≤
      (∑ x, p x * |w x - a x|) + ∑ y, q y * |v y - b y| :=
  NCMAIC.absolute_risk_two_priors p q w a v b hp hq heq

end NCMAICChallenge
