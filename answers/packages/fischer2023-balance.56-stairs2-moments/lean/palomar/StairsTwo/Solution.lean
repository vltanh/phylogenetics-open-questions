module
public import StairsTwo.Main
public noncomputable section

namespace StairsTwoChallenge
open StairsTwo Filter Topology
open scoped BigOperators

theorem finiteFirst (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (Tree.raw w) = G M w n / tcoeff M n :=
  StairsTwo.finiteFirst w symm M n hn

theorem finiteSecond (w : Toll) (symm : ∀ i j, w i j=w j i) (M : Model) (n : ℕ) (hn : 1≤n) : average M n (fun t => (t.raw w)^2) = H M w n / tcoeff M n :=
  StairsTwo.finiteSecond w symm M n hn

theorem triangleIdentity {r : ℕ} (a b : Fin r → Coeff) (X Y : Coeff) (n : ℕ) : bilinear (factors a b) X Y n = ∑ k, triangle (a k) (b k) X Y n :=
  StairsTwo.triangleIdentity a b X Y n

theorem stairsMoments (M : Model) (n : ℕ) (hn : 1≤n) : mean M n = (G M ratio n / tcoeff M n)/(n-1 : ℕ) ∧ variance M n = (H M ratio n / tcoeff M n-(G M ratio n / tcoeff M n)^2)/((n-1 : ℕ) : ℝ)^2 :=
  StairsTwo.stairsMoments M n hn

theorem finiteLowerBound (n : ℕ) (hn : 4≤n) : (49/1620 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .yule n ∧ (49/2880 : ℝ)*n ≤ ((n-1 : ℕ) : ℝ)^2*variance .uniform n :=
  StairsTwo.finiteLowerBound n hn

theorem centerOrder : alpha .uniform < 1/2 ∧ (1/2 : ℝ) < alpha .yule :=
  StairsTwo.centerOrder

theorem mean_scale (M : Model) (n : ℕ) : mean M n = additiveMean M ratio n / (n-1 : ℕ) :=
  StairsTwo.mean_scale M n

theorem variance_scale (M : Model) (n : ℕ) :
    variance M n = additiveVariance M ratio n / ((n-1 : ℕ) : ℝ)^2 :=
  StairsTwo.variance_scale M n

theorem limitVarianceLower (M : Model) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    (if M = .yule then (49/1620 : ℝ) else 49/2880) ≤ v :=
  StairsTwo.limitVarianceLower M v hv

theorem error_le_variance (M : Model) (n : ℕ) (gap : ℝ) (hg : 0 < gap)
    (hgap : if M = .yule then 1/2 + gap ≤ mean M n else mean M n + gap ≤ 1/2) :
    error M n ≤ variance M n / gap^2 :=
  StairsTwo.error_le_variance M n gap hg hgap

theorem risk_of_limits (M : Model) (v : ℝ)
    (hm : Tendsto (mean M) atTop (𝓝 (alpha M)))
    (hv : Tendsto (fun n : ℕ => (n : ℝ) * variance M n) atTop (𝓝 v)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, error M n ≤ C/n :=
  StairsTwo.risk_of_limits M v hm hv

end StairsTwoChallenge
