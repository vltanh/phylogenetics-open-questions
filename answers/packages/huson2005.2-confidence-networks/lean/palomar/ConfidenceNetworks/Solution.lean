module

public import ConfidenceNetworks

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
open ConfidenceNetworks

namespace ConfidenceNetworksChallenge

variable {Ω : Type*} [MeasurableSpace Ω] {n p m r t : ℕ}
variable {A : Type*} [Fintype A]

theorem weighted_gaussian_contrasts (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    PrecisionGaussian μ (fun ω => gaussianRows (W ω) θ w) (fun _ => 0) «Σ» (fun _ => 1) := by
  exact ConfidenceNetworks.weighted_gaussian_contrasts μ W θ «Σ» w size law

theorem exact_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (positiveScales : ∀ j ∈ S, 0 < a j) :
    probability μ α n (fun ω k => ∀ j ∈ S, covers (W ω) θ w a S k j) = 1 - α := by
  exact ConfidenceNetworks.exact_rectangle μ W θ a «Σ» w S α size nonempty level law nonnegative positiveScales

theorem marginal_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (j : Fin p) (size : 2 ≤ n) (hj : j ∈ S)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : 0 ≤ θ j) (positiveScales : ∀ k ∈ S, 0 < a k) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k j) =
      marginalAverage μ W w a S α (ratio «Σ» a j) := by
  exact ConfidenceNetworks.marginal_formula μ W θ a «Σ» w S α j size hj level law nonnegative positiveScales

theorem balance_criterion (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (i j : Fin p) (size : 2 ≤ n)
    (hi : i ∈ S) (hj : j ∈ S) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ k ∈ S, 0 ≤ θ k)
    (positiveScales : ∀ k ∈ S, 0 < a k)
    (interiorMass : 0 < probability μ α n
      (fun ω k => ∃ q > 0, threshold (W ω) w a S k = some q)) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k i) =
      probability μ α n (fun ω k => covers (W ω) θ w a S k j) ↔
        ratio «Σ» a i = ratio «Σ» a j := by
  exact ConfidenceNetworks.balance_criterion μ W θ a «Σ» w S α i j size hi hj level law nonnegative positiveScales interiorMass

theorem circular_column_inverse {t : ℕ} (i j a b : Fin t) (size : 3 ≤ t)
    (ij : i < j) (ab : a < b) :
    circularCoefficient (splitColumn a b) i j = if i = a ∧ j = b then 1 else 0 := by
  exact ConfidenceNetworks.circular_column_inverse i j a b size ij ab

theorem same_data_projection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (choose : Ω → Fin (n+1) → Finset (Fin p))
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j) (subset : ∀ ω k, choose ω k ⊆ S) :
    1 - α ≤ probability μ α n (fun ω k => ∀ j ∈ choose ω k, covers (W ω) θ w a S k j) := by
  exact ConfidenceNetworks.same_data_projection μ W θ a «Σ» w S α choose size nonempty level law nonnegative positiveScales subset

theorem independent_selection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (pilot : Set Ω)
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j)
    (independent : ∀ U : Set (Readings n p), MeasurableSet U →
      μ (pilot ∩ W ⁻¹' U) = μ pilot * μ (W ⁻¹' U)) :
    probability μ α n (fun ω k => ω ∈ pilot ∧ ∀ j ∈ S, covers (W ω) θ w a S k j) =
      (μ pilot).toReal * (1 - α) := by
  exact ConfidenceNetworks.independent_selection μ W θ a «Σ» w S α pilot size nonempty level law nonnegative positiveScales independent

theorem transformed_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    iIndepFun (fun i ω => gaussianRows (W ω) θ w i) μ ∧
    (∀ i d, (μ.map fun ω => gaussianRows (W ω) θ w i) =
      (μ.map fun ω => gaussianRows (W ω) θ w d)) ∧
    ∀ i j, (μ.map fun ω => gaussianRows (W ω) θ w i j / Real.sqrt («Σ» j j)) =
      gaussianReal 0 1 := by
  exact ConfidenceNetworks.transformed_sample μ W θ «Σ» w size law

theorem rank_coin (α : ℝ) (hn : 0 < n) (ha : 0 < α ∧ α < 1) :
    (∑ k : Fin (n+1), rankMass α k) = 1 ∧
    (∑ k : Fin (n+1), rankMass α k * (k.val : ℝ)) = n * (1 - α) := by
  exact ConfidenceNetworks.rank_coin α hn ha

theorem uniform_rank (P : Measure Ω) [IsProbabilityMeasure P] (x : Ω → Fin n → ℝ)
    (m : Measurable x) (ind : iIndepFun (fun i ω => x ω i) P)
    (same : ∀ i d, (P.map fun ω => x ω i) = (P.map fun ω => x ω d))
    (positive : 0 < n) (ha : ∀ i t, P {ω | x ω i = t} = 0)
    (nonneg : ∀ ω i, 0 ≤ x ω i) (α : ℝ) (level : 0 < α ∧ α < 1) :
    probability P α n (fun ω k => n ≤ k.val ∨ x ω (base positive) ≤ cut (x ω) k.val) = 1 - α := by
  exact ConfidenceNetworks.uniform_rank P x m ind same positive ha nonneg α level

theorem circular_linear_inverse (size : 3 ≤ t) (i j : Fin t) (ij : i < j)
    (r : Fin t → Fin t → ℝ) :
    circularCoefficient (fun u v => ∑ a, ∑ b, if a < b then r a b * splitColumn a b u v else 0)
      i j = r i j := by
  exact ConfidenceNetworks.circular_linear_inverse size i j ij r

theorem grouped_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (hm : 0 < m) (hr : 0 < r)
    (e : Fin m × Fin (r+1) ↪ Fin n) (anchor : (e (base hm, 0)).val = 0) :
    probability μ α m (fun ω k => ∀ j ∈ S, groupedCovers hm e (W ω) θ w S k j) = 1 - α := by
  exact ConfidenceNetworks.grouped_rectangle μ W θ «Σ» w S α size nonempty level law nonnegative hm hr e anchor

theorem grouped_balance (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (i j : Fin p) (size : 2 ≤ n) (hi : i ∈ S) (hj : j ∈ S)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ b ∈ S, 0 ≤ θ b) (hm : 0 < m)
    (e : Fin m × Fin (r+1) ↪ Fin n) (anchor : (e (base hm, 0)).val = 0) :
    probability μ α m (fun ω k => groupedCovers hm e (W ω) θ w S k i) =
      probability μ α m (fun ω k => groupedCovers hm e (W ω) θ w S k j) := by
  exact ConfidenceNetworks.grouped_balance μ W θ «Σ» w S α i j size hi hj law nonnegative hm e anchor

theorem site_interval {A : Type*} (f : A → ℝ → ℝ) (hf : ∀ x, Monotone (f x))
    (x : Fin n → A) (v : Fin n → ℝ) (u L H : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (siteInterval f x v u L H).OrdConnected := by
  exact ConfidenceNetworks.site_interval f hf x v u L H hu

theorem fair_coverage (n : ℕ) {L H : ℝ} (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H) :
    ∑ b : Fin n → Bool, (1/2 : ℝ)^n * tieChance n (heads b) L H = H - L := by
  exact ConfidenceNetworks.fair_coverage n hl hh hle

omit [Fintype A] in
theorem site_randomization (f : A → ℝ → ℝ) (x : Fin n → A)
    (θ L H : ℝ) (ht : 0 ≤ θ) (hb : ∀ a, 0 ≤ f a θ ∧ f a θ ≤ 1) :
    acceptsSite f x θ L H = conditionalSite f x θ L H := by
  exact ConfidenceNetworks.site_randomization f x θ L H ht hb

theorem site_marginal (π : A → ℝ) (hn : ∀ a, 0 ≤ π a) (hp : ∑ a, π a = 1)
    (f : A → ℝ → ℝ) (θ L H : ℝ) (h : SiteModel π f θ)
    (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H) (n : ℕ) :
    siteProbability π f θ L H n = H - L := by
  exact ConfidenceNetworks.site_marginal π hn hp f θ L H h hl hh hle n

theorem site_network (π : A → ℝ) (hn : ∀ a, 0 ≤ π a) (hp : ∑ a, π a = 1)
    (f : Fin p → A → ℝ → ℝ) (θ : Fin p → ℝ) (L H α : ℝ) (m : Fin p → ℕ)
    (h : ∀ j, SiteModel π (f j) (θ j)) (hl : 0 ≤ L) (hh : H ≤ 1) (hle : L ≤ H)
    (level : (H-L)^p = 1 - α) :
    allSiteProbability π f θ L H m = 1 - α ∧
      ∀ j, siteProbability π (f j) (θ j) L H (m j) = H - L := by
  exact ConfidenceNetworks.site_network π hn hp f θ L H α m h hl hh hle level

theorem bounded_mean (π Y : A → ℝ) (hp : ∑ a, π a = 1)
    (hY : ∀ a, 0 ≤ Y a ∧ Y a ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (he : ∑ a, π a * Y a = θ) : SiteModel π (fun a => meanScore (Y a)) θ := by
  exact ConfidenceNetworks.bounded_mean π Y hp hY θ hθ he

theorem signed_mean (π Y : A → ℝ) (hp : ∑ a, π a = 1)
    (hY : ∀ a, -1 ≤ Y a ∧ Y a ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (he : ∑ a, π a * Y a = θ) :
    SiteModel π (fun a z => meanScore ((Y a + 1)/2) ((z + 1)/2)) θ := by
  exact ConfidenceNetworks.signed_mean π Y hp hY θ hθ he

theorem log_ratio (π a b : A → ℝ) (hp : ∑ x, π x = 1)
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (θ c : ℝ) (hθ : 0 ≤ θ) (hc : 0 < c)
    (he : ∑ x, π x * a x = Real.exp (-θ / c) * ∑ x, π x * b x) :
    SiteModel π (fun x => logRatioScore (a x) (b x) c) θ := by
  exact ConfidenceNetworks.log_ratio π a b hp ha hb θ c hθ hc he

theorem circular_site (π : A → ℝ) (hp : ∑ a, π a = 1)
    (Y : Fin t → Fin t → A → ℝ) (D : Fin t → Fin t → ℝ) (c : ℝ) (hc : 0 < c)
    (hY : ∀ i j x, 0 ≤ Y i j x ∧ Y i j x ≤ 1)
    (he : ∀ i j, (∑ a, π a * Y i j a) = Real.exp (-D i j / c))
    (i j : Fin t) (hθ : 0 ≤ circularCoefficient D i j) :
    SiteModel (fun x : A × A => π x.1 * π x.2)
      (fun x => logRatioScore (Y i j x.1 * Y (previous i) (previous j) x.2)
        (Y i (previous j) x.1 * Y (previous i) j x.2) (c/2))
      (circularCoefficient D i j) := by
  exact ConfidenceNetworks.circular_site π hp Y D c hc hY he i j hθ

theorem affinity_lt {q : ℝ} (hn : 0 ≤ q) (hl : q < 1/2) :
    Real.sqrt (q/2) + Real.sqrt ((1-q)/2) < 1 := by
  exact ConfidenceNetworks.affinity_lt hn hl

theorem site_power {A : Type*} [Fintype A] (π : A → ℝ) (hn : ∀ a, 0 ≤ π a)
    (hp : ∑ a, π a = 1) (f : A → ℝ → ℝ) (z L H q : ℝ) (hz : 0 ≤ z)
    (hb : ∀ a, 0 ≤ f a z ∧ f a z ≤ 1) (hl : 0 < L) (he : ∑ x, π x * f x z = q)
    (hq : 0 ≤ q ∧ q < 1/2) (n : ℕ) :
    siteProbability π f z L H n ≤
      (Real.sqrt (q/2) + Real.sqrt ((1-q)/2))^n / Real.sqrt L := by
  exact ConfidenceNetworks.site_power π hn hp f z L H q hz hb hl he hq n

end ConfidenceNetworksChallenge
