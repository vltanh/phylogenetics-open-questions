import Mathlib

open MeasureTheory Finset
open scoped BigOperators

namespace ConfidenceNetworksChallenge

noncomputable section

abbrev Readings (n p : ℕ) := Fin n → Fin p → ℝ
abbrev Covariance (p : ℕ) := Fin p → Fin p → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

def covarianceForm («Σ» : Covariance p) (v : Fin p → ℝ) : ℝ :=
  ∑ j, ∑ k, v j * «Σ» j k * v k

/-- The joint Gaussian characteristic function, with covariance Σ / wᵢ on row i.
    The law allows positive semidefinite, singular «Σ». -/
def PrecisionGaussian
    (μ : Measure Ω) (W : Ω → Readings n p) (θ : Fin p → ℝ)
    («Σ» : Covariance p) (w : Fin n → ℝ) : Prop :=
  Measurable W ∧ (∀ i, 0 < w i) ∧
  (∀ j k, «Σ» j k = «Σ» k j) ∧ (∀ v, 0 ≤ covarianceForm «Σ» v) ∧
  (∀ j, 0 < «Σ» j j) ∧
  ∀ h : Readings n p,
    (∫ ω, Complex.exp (Complex.I *
      ((∑ i, ∑ j, h i j * (W ω i j - θ j) : ℝ) : ℂ)) ∂μ) =
      Complex.exp ((-(∑ i, covarianceForm «Σ» (h i) / w i) / 2 : ℝ) : ℂ)

def precision (w : Fin n → ℝ) (b : ℕ) : ℝ :=
  ∑ i, if i.val < b then w i else 0

def weightedMean (W : Readings n p) (w : Fin n → ℝ) (b : ℕ) (j : Fin p) : ℝ :=
  (∑ i, if i.val < b then w i * W i j else 0) / precision w b

def gaussianRows (W : Readings n p) (θ : Fin p → ℝ) (w : Fin n → ℝ) : Readings n p :=
  fun b j => if b.val = 0 then
    Real.sqrt (precision w n) * (weightedMean W w n j - θ j)
  else
    Real.sqrt (precision w b.val * w b / precision w (b.val + 1)) *
      (weightedMean W w b.val j - W b j)

def calibrationMax
    (W : Readings n p) (w : Fin n → ℝ) (a : Fin p → ℝ)
    (S : Finset (Fin p)) (b : Fin n) : ℝ :=
  sSup ((fun j => |gaussianRows W (fun _ => 0) w b j| / a j) '' (↑S : Set (Fin p)))

/-- An absent value denotes positive infinity. Zero is the lower endpoint rule. -/
def threshold (W : Readings n p) (w : Fin n → ℝ) (a : Fin p → ℝ)
    (S : Finset (Fin p)) (k : Fin (n+1)) : Option ℝ :=
  if n ≤ k.val then none
  else if k.val = 0 then some 0
  else some (sInf {q : ℝ | k.val ≤
    (univ.filter fun b : Fin n => b.val ≠ 0 ∧ calibrationMax W w a S b ≤ q).card})

def rankMass (α : ℝ) (k : Fin (n+1)) : ℝ :=
  max 0 (1 - |(k.val : ℝ) - n * (1 - α)|)

def covers (W : Readings n p) (θ : Fin p → ℝ) (w : Fin n → ℝ)
    (a : Fin p → ℝ) (S : Finset (Fin p)) (k : Fin (n+1)) (j : Fin p) : Prop :=
  0 ≤ θ j ∧ match threshold W w a S k with
    | none => True
    | some q =>
      weightedMean W w n j - a j * q / Real.sqrt (precision w n) ≤ θ j ∧
      θ j ≤ weightedMean W w n j + a j * q / Real.sqrt (precision w n)

/-- Integrating the independent rank coin as a finite mixture. -/
def probability (μ : Measure Ω) (α : ℝ) (n : ℕ) (E : Ω → Fin (n+1) → Prop) : ℝ :=
  ∑ k : Fin (n+1), rankMass α k * (μ {ω | E ω k}).toReal

def standardCdf (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, Real.exp (-(t^2) / 2) / Real.sqrt (2 * Real.pi)

def marginalResponse (ratio : ℝ) : Option ℝ → ℝ
  | none => 1
  | some q => 2 * standardCdf (q / ratio) - 1

def marginalAverage (μ : Measure Ω) (W : Ω → Readings n p)
    (w : Fin n → ℝ) (a : Fin p → ℝ) (S : Finset (Fin p)) (α ratio : ℝ) : ℝ :=
  ∑ k : Fin (n+1), rankMass α k *
    (∫ ω, marginalResponse ratio (threshold (W ω) w a S k) ∂μ)

def ratio («Σ» : Covariance p) (a : Fin p → ℝ) (j : Fin p) : ℝ :=
  Real.sqrt («Σ» j j) / a j

def previous {t : ℕ} (i : Fin t) : Fin t :=
  ⟨(i.val + t - 1) % t, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def circularCoefficient {t : ℕ} (D : Fin t → Fin t → ℝ) (i j : Fin t) : ℝ :=
  (D i j + D (previous i) (previous j) - D i (previous j) - D (previous i) j) / 2

def splitColumn {t : ℕ} (i j : Fin t) (a b : Fin t) : ℝ :=
  if (i ≤ a ∧ a < j) ↔ (i ≤ b ∧ b < j) then 0 else 1

end

end ConfidenceNetworksChallenge

namespace ConfidenceNetworksChallenge

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem weighted_gaussian_contrasts (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    PrecisionGaussian μ (fun ω => gaussianRows (W ω) θ w) (fun _ => 0) «Σ» (fun _ => 1) := by
  sorry

theorem exact_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (size : 2 ≤ n) (nonempty : S.Nonempty)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : ∀ j ∈ S, 0 ≤ θ j) (positiveScales : ∀ j ∈ S, 0 < a j) :
    probability μ α n (fun ω k => ∀ j ∈ S, covers (W ω) θ w a S k j) = 1 - α := by
  sorry

theorem marginal_formula (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (j : Fin p) (size : 2 ≤ n) (hj : j ∈ S)
    (level : 0 < α ∧ α < 1) (law : PrecisionGaussian μ W θ «Σ» w)
    (nonnegative : 0 ≤ θ j) (positiveScales : ∀ k ∈ S, 0 < a k) :
    probability μ α n (fun ω k => covers (W ω) θ w a S k j) =
      marginalAverage μ W w a S α (ratio «Σ» a j) := by
  sorry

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
  sorry

theorem circular_column_inverse {t : ℕ} (i j a b : Fin t) (size : 3 ≤ t)
    (ij : i < j) (ab : a < b) :
    circularCoefficient (splitColumn a b) i j = if i = a ∧ j = b then 1 else 0 := by
  sorry

theorem same_data_projection (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ a : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (α : ℝ) (choose : Ω → Fin (n+1) → Finset (Fin p))
    (size : 2 ≤ n) (nonempty : S.Nonempty) (level : 0 < α ∧ α < 1)
    (law : PrecisionGaussian μ W θ «Σ» w) (nonnegative : ∀ j ∈ S, 0 ≤ θ j)
    (positiveScales : ∀ j ∈ S, 0 < a j) (subset : ∀ ω k, choose ω k ⊆ S) :
    1 - α ≤ probability μ α n (fun ω k => ∀ j ∈ choose ω k, covers (W ω) θ w a S k j) := by
  sorry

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
  sorry


end ConfidenceNetworksChallenge
