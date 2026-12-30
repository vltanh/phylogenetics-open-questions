module

public import Mathlib

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace ReversibleTimesChallenge

def pairMode (decay θ t : ℝ) : ℝ := Real.exp (-2 * decay * t) / (1 + θ * decay)

def coalescentRate (θ : ℝ) : ℝ := 2 / θ

/-- An exponential waiting-time density integrated against a decay mode. -/
def tailTransform (c k : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, c * Real.exp (-c * x) * Real.exp (-k * x)

def finiteTransform (c k d : ℝ) : ℝ :=
  ∫ x : ℝ in 0..d, c * Real.exp (-c * x) * Real.exp (-k * x)

/-- Exact pair history, with its exponential coalescent delay retained. -/
def pairHistory (decay θ t : ℝ) : ℝ :=
  Real.exp (-2 * decay * t) * tailTransform (coalescentRate θ) (2 * decay)

/-- The sister pair coalesces before entering the root population. -/
def earlyHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-decay * (t₁ + 2 * t₂)) *
    finiteTransform (coalescentRate θ) decay (t₂ - t₁) *
    tailTransform (coalescentRate θ) (2 * decay)

/-- No earlier coalescence; all three equally likely root histories have the same contrast. -/
def lateHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * decay * t₂) *
    tailTransform (3 * coalescentRate θ) (3 * decay) *
    tailTransform (coalescentRate θ) (2 * decay)

def tripleHistory (decay θ t₁ t₂ : ℝ) : ℝ :=
  earlyHistory decay θ t₁ t₂ + lateHistory decay θ t₁ t₂

def tripleMode (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-decay * (t₁ + 2 * t₂)) / ((1 + θ * decay / 2) * (1 + θ * decay))

def spectralContrast (a b θ : ℝ) : ℝ :=
  (b / a) * Real.log (1 + a * θ) - Real.log (1 + b * θ)

def recoverTime (decay θ d : ℝ) : ℝ :=
  -(Real.log d + Real.log (1 + θ * decay)) / (2 * decay)

def populationOffset (decay θ : ℝ) : ℝ := Real.log (1 + θ * decay) / (2 * decay)

def f81Ratio (z : ℝ) : ℝ := (2 + z)^2 / (4 * (1 + z))

def recoverScaledPopulation (R : ℝ) : ℝ :=
  2 * (R - 1 + Real.sqrt (R * (R - 1)))

def tripleRatio (x y m : ℝ) : ℝ := x * y^2 / m^2

def mean {κ : Type*} [Fintype κ] (π f : κ → ℝ) : ℝ := ∑ i, π i * f i

def f81Transition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (decay t : ℝ) (i j : κ) : ℝ :=
  π j + Real.exp (-decay * t) * ((if i = j then 1 else 0) - π j)

def transport {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (decay t : ℝ) (f : κ → ℝ) (i : κ) : ℝ :=
  ∑ j, f81Transition π decay t i j * f j

/-- The ordinary pruning expectation of one centered contrast at three gene-tree tips. -/
def geneTriple {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay T₁ T₂ : ℝ) : ℝ :=
  mean π (fun r =>
    transport π decay (T₂ - T₁) (fun s => (transport π decay T₁ f s)^2) r *
    transport π decay T₂ f r)

def pairObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0,
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      mean π (fun r => (transport π decay (t + x) f r)^2)

/-- The early and late finite-coalescent-history expectations of actual pruning values. -/
def earlyObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  ∫ x : ℝ in 0..(t₂ - t₁),
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₁ + x) (t₂ + y))

def lateObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) *
    (∫ x : ℝ in Ioi 0,
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        (∫ y : ℝ in Ioi 0,
          coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            geneTriple π f decay (t₂ + x) (t₂ + x + y)))

def tripleObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (decay θ t₁ t₂ : ℝ) : ℝ :=
  earlyObservation π f decay θ t₁ t₂ + lateObservation π f decay θ t₁ t₂

def indicatorContrast {κ : Type*} [DecidableEq κ] (π : κ → ℝ) (i j : κ) : ℝ :=
  (if j = i then 1 else 0) - π i

def pairOperator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (θ t : ℝ) : Matrix κ κ ℝ :=
  cfc (fun z : ℝ => Real.exp (2 * t * z) / (1 - θ * z)) S

/-- Integrate each reversible spectral mode over its actual coalescent waiting time. -/
def integratedPair {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (θ t : ℝ) : Matrix κ κ ℝ :=
  cfc (fun z : ℝ => pairHistory (-z) θ t) S

def genePair {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (K : Matrix κ κ ℝ) (i j : κ) : ℝ :=
  ∑ r, π r * K r i * K r j

/-- Joint site-pattern probabilities, before whitening, integrated over the MSC delay. -/
def observedPair {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ) (θ t : ℝ) (i j : κ) : ℝ :=
  ∫ x : ℝ in Ioi 0,
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      genePair π (K (t + x)) i j

def whiten {κ : Type*} (π : κ → ℝ) (F : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => F i j / (Real.sqrt (π i) * Real.sqrt (π j))

def symmetrize {κ : Type*} (π : κ → ℝ) (Q : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => Real.sqrt (π i) * Q i j / Real.sqrt (π j)

def unsymmetrize {κ : Type*} (π : κ → ℝ) (S : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  fun i j => S i j * Real.sqrt (π j) / Real.sqrt (π i)

def weightedRate {κ : Type*} [Fintype κ]
    (π : κ → ℝ) (S : Matrix κ κ ℝ) : ℝ := -(∑ i, π i * S i i)

/-- Basis-independent reconstruction from two observed whitened pair matrices. -/
def recoverGenerator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (A B : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (weightedRate π (CFC.log B - CFC.log A))⁻¹ • (CFC.log B - CFC.log A)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem exponential_tail {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Ioi 0, Real.exp (-r * x)) = 1 / r := by
  sorry

theorem exponential_finite {r : ℝ} (hr : 0 < r) (d : ℝ) :
    (∫ x : ℝ in 0..d, Real.exp (-r * x)) = (1 - Real.exp (-r * d)) / r := by
  sorry

theorem tail_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    tailTransform c k = c / (c + k) := by
  sorry

theorem finite_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (d : ℝ) :
    finiteTransform c k d = c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  sorry

theorem pair_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairHistory decay θ t = pairMode decay θ t := by
  sorry

theorem triple_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ)
    (t₁ t₂ : ℝ) : tripleHistory decay θ t₁ t₂ = tripleMode decay θ t₁ t₂ := by
  sorry

theorem pair_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    0 < pairMode decay θ t := by
  sorry

theorem log_pair_mode {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode decay θ t) = -2 * decay * t - Real.log (1 + θ * decay) := by
  sorry

theorem recover_time {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t : ℝ) :
    recoverTime decay θ (pairMode decay θ t) = t := by
  sorry

theorem population_bracket {decay θ t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (ht : 0 ≤ t) :
    θ ≤ (1 / pairMode decay θ t - 1) / decay := by
  sorry

theorem contrast_from_modes {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode b θ t) - (b / a) * Real.log (pairMode a θ t) =
      spectralContrast a b θ := by
  sorry

theorem contrast_hasDeriv {a b θ : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) :
    HasDerivAt (spectralContrast a b)
      (b * (b - a) * θ / ((1 + a * θ) * (1 + b * θ))) θ := by
  sorry

theorem contrast_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (spectralContrast a b) (Ioi 0) := by
  sorry

theorem two_modes_identify {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) (hη : 0 < η)
    (hA : pairMode a θ t = pairMode a η s)
    (hB : pairMode b θ t = pairMode b η s) : θ = η ∧ t = s := by
  sorry

theorem one_mode_fibre {decay θ η t s : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay θ t = pairMode decay η s ↔
      t + populationOffset decay θ = s + populationOffset decay η := by
  sorry

theorem one_mode_shift {decay θ η t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay η (t + populationOffset decay θ - populationOffset decay η) =
      pairMode decay θ t := by
  sorry

theorem one_mode_age_differences {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂) : t₁ - t₂ = s₁ - s₂ := by
  sorry

theorem positive_shift_iff (decay θ η t : ℝ) :
    0 < t + populationOffset decay θ - populationOffset decay η ↔
      populationOffset decay η < t + populationOffset decay θ := by
  sorry

theorem rate_scale_invariance {decay θ t c : ℝ} (hc : c ≠ 0) :
    pairMode (c * decay) (θ / c) (t / c) = pairMode decay θ t := by
  sorry

theorem integrated_pair_exact (S : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    integratedPair S θ t = pairOperator S θ t := by
  sorry

theorem log_pair_operator (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    CFC.log (pairOperator S θ t) =
      cfc (fun z : ℝ => 2 * t * z - Real.log (1 - θ * z)) S := by
  sorry

theorem log_pair_difference (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t s : ℝ) :
    CFC.log (pairOperator S θ s) - CFC.log (pairOperator S θ t) =
      (2 * (s - t)) • S := by
  sorry

omit [DecidableEq κ] in
theorem weighted_rate_smul (π : κ → ℝ) (S : Matrix κ κ ℝ) (c : ℝ) :
    weightedRate π (c • S) = c * weightedRate π S := by
  sorry

theorem recover_generator_exact (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) :
    recoverGenerator π (pairOperator S θ t) (pairOperator S θ s) = S := by
  sorry

theorem unequal_age_operators (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) : pairOperator S θ t ≠ pairOperator S θ s := by
  sorry

theorem unknown_generator_identified (π : κ → ℝ) (S R : Matrix κ κ ℝ)
    (hS : S.IsHermitian) (hR : R.IsHermitian) {θ η t s v w : ℝ}
    (hθ : 0 < θ) (hη : 0 < η)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hr : ∀ z ∈ spectrum ℝ R, z ≤ 0)
    (hnS : weightedRate π S = 1) (hnR : weightedRate π R = 1) (hts : t ≠ s)
    (h₁ : pairOperator S θ t = pairOperator R η v)
    (h₂ : pairOperator S θ s = pairOperator R η w) : S = R := by
  sorry

theorem operator_modes_equal (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ η t s decay : ℝ} (hdecay : -decay ∈ spectrum ℝ S)
    (he : pairOperator S θ t = pairOperator S η s) :
    pairMode decay θ t = pairMode decay η s := by
  sorry

theorem one_rate_operators_iff (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {decay θ η t s : ℝ} (hdecayS : -decay ∈ spectrum ℝ S)
    (hspec : ∀ z ∈ spectrum ℝ S, z = 0 ∨ z = -decay) :
    pairOperator S θ t = pairOperator S η s ↔ pairMode decay θ t = pairMode decay η s := by
  sorry

theorem known_generator_parameters_identified (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (haS : -a ∈ spectrum ℝ S) (hbS : -b ∈ spectrum ℝ S)
    (hθ : 0 < θ) (hη : 0 < η) (he : pairOperator S θ t = pairOperator S η s) :
    θ = η ∧ t = s := by
  sorry

theorem unknown_parameters_identified (π : κ → ℝ) (S R : Matrix κ κ ℝ)
    (hS : S.IsHermitian) (hR : R.IsHermitian) {a b θ η t s v w : ℝ}
    (ha : 0 < a) (hab : a < b)
    (haS : -a ∈ spectrum ℝ S) (hbS : -b ∈ spectrum ℝ S)
    (hθ : 0 < θ) (hη : 0 < η)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hr : ∀ z ∈ spectrum ℝ R, z ≤ 0)
    (hnS : weightedRate π S = 1) (hnR : weightedRate π R = 1) (hts : t ≠ s)
    (h₁ : pairOperator S θ t = pairOperator R η v)
    (h₂ : pairOperator S θ s = pairOperator R η w) :
    S = R ∧ θ = η ∧ t = v ∧ s = w := by
  sorry

omit [DecidableEq κ] in
theorem gene_pair_semigroup (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (t : ℝ) (i j : κ) : genePair π (K t) i j = π i * K (2 * t) i j := by
  sorry

omit [DecidableEq κ] in
theorem gene_pair_marginal (π : κ → ℝ) (K : Matrix κ κ ℝ)
    (hrow : ∀ i, ∑ j, K i j = 1)
    (hstat : ∀ j, ∑ i, π i * K i j = π j) (i : κ) :
    ∑ j, genePair π K i j = π i := by
  sorry

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_inverse (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : unsymmetrize π (symmetrize π Q) = Q := by
  sorry

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_diagonal (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) (i : κ) : symmetrize π Q i i = Q i i := by
  sorry

omit [DecidableEq κ] in
theorem normalized_rate_preserved (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : weightedRate π (symmetrize π Q) = weightedRate π Q := by
  sorry

theorem cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ) (i j : κ) :
    (cfc f S) i j = ∑ k,
      (hS.eigenvectorUnitary : Matrix κ κ ℝ) i k * f (hS.eigenvalues k) *
        (hS.eigenvectorUnitary : Matrix κ κ ℝ) j k := by
  sorry

theorem integrate_cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ k, IntegrableOn (fun x => f x (hS.eigenvalues k)) (Ioi 0))
    (i j : κ) :
    (∫ x : ℝ in Ioi 0, (cfc (f x) S) i j) =
      (cfc (fun z => ∫ x : ℝ in Ioi 0, f x z) S) i j := by
  sorry

theorem pair_density_integrable {c z : ℝ} (hc : 0 < c) (hz : z ≤ 0) (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (2 * (t + x) * z)) (Ioi 0) := by
  sorry

theorem pair_density_integral (z θ t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) = pairHistory (-z) θ t := by
  sorry

theorem integrated_matrix_entry_integrable (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) (Ioi 0) := by
  sorry

theorem integrated_matrix_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) =
      integratedPair S θ t i j := by
  sorry

theorem observed_pair_exact (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (K : ℝ → Matrix κ κ ℝ) (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (hspectral : ∀ u i j, π i * K u i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (cfc (fun z : ℝ => Real.exp (u * z)) S) i j)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    whiten π (observedPair π K θ t) = pairOperator S θ t := by
  sorry

omit [DecidableEq κ] in
theorem observed_pair_marginal (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrow : ∀ u i, ∑ j, K u i j = 1)
    (hstat : ∀ u j, ∑ i, π i * K u i j = π j)
    {θ : ℝ} (hθ : 0 < θ) (t : ℝ) (i : κ)
    (hint : ∀ j, IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j) (Ioi 0)) :
    ∑ j, observedPair π K θ t i j = π i := by
  sorry

theorem reversible_pair_marginal (π : κ → ℝ)
    (K : ℝ → Matrix κ κ ℝ) (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (hrow : ∀ u i, ∑ j, K u i j = 1)
    (hstat : ∀ u j, ∑ i, π i * K u i j = π j)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (hspectral : ∀ u i j, π i * K u i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (cfc (fun z : ℝ => Real.exp (u * z)) S) i j)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) (i : κ) :
    ∑ j, observedPair π K θ t i j = π i := by
  sorry

omit [DecidableEq κ] in
theorem mean_add (π f g : κ → ℝ) :
    mean π (fun i => f i + g i) = mean π f + mean π g := by
  sorry

omit [DecidableEq κ] in
theorem mean_const_mul (π f : κ → ℝ) (a : ℝ) :
    mean π (fun i => a * f i) = a * mean π f := by
  sorry

theorem transport_formula (π f : κ → ℝ) (decay t : ℝ) (i : κ) :
    transport π decay t f i =
      mean π f + Real.exp (-decay * t) * (f i - mean π f) := by
  sorry

theorem transport_centered (π f : κ → ℝ) (hf : mean π f = 0)
    (decay t : ℝ) (i : κ) : transport π decay t f i = Real.exp (-decay * t) * f i := by
  sorry

theorem transport_const_mul (π f : κ → ℝ) (decay t a : ℝ) (i : κ) :
    transport π decay t (fun j => a * f j) i = a * transport π decay t f i := by
  sorry

theorem gene_triple_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay T₁ T₂ : ℝ) :
    geneTriple π f decay T₁ T₂ =
      Real.exp (-decay * (T₁ + 2 * T₂)) * mean π (fun i => (f i)^3) := by
  sorry

theorem early_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    earlyObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * earlyHistory decay θ t₁ t₂ := by
  sorry

theorem late_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    lateObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * lateHistory decay θ t₁ t₂ := by
  sorry

theorem triple_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * tripleMode decay θ t₁ t₂ := by
  sorry

theorem indicator_mean (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (indicatorContrast π i) = 0 := by
  sorry

theorem indicator_second (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^2) = π i * (1 - π i) := by
  sorry

theorem indicator_third (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^3) =
      π i * (1 - π i) * (1 - 2 * π i) := by
  sorry

theorem exists_third_contrast (π : κ → ℝ) (hπ : ∑ i, π i = 1)
    (hpos : ∀ i, 0 < π i) (hcard : 3 ≤ Fintype.card κ) :
    ∃ i, mean π (indicatorContrast π i) = 0 ∧
      0 < mean π (fun j => (indicatorContrast π i j)^2) ∧
      0 < mean π (fun j => (indicatorContrast π i j)^3) := by
  sorry

theorem binary_symmetric_third_zero (f : Fin 2 → ℝ)
    (hf : mean (fun _ : Fin 2 => (1 / 2 : ℝ)) f = 0) :
    mean (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i => (f i)^3) = 0 := by
  sorry

theorem pair_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t =
      mean π (fun i => (f i)^2) * pairMode decay θ t := by
  sorry

theorem normalized_pair_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^2) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t / mean π (fun i => (f i)^2) = pairMode decay θ t := by
  sorry

theorem normalized_triple_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ / mean π (fun i => (f i)^3) =
      tripleMode decay θ t₁ t₂ := by
  sorry

theorem triple_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    0 < tripleMode decay θ t₁ t₂ := by
  sorry

theorem f81_observable_ratio {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂) =
      f81Ratio (θ * decay) := by
  sorry

theorem f81_ratio_excess {z : ℝ} (hz : 0 ≤ z) :
    f81Ratio z - 1 = z^2 / (4 * (1 + z)) := by
  sorry

theorem f81_ratio_gt_one {z : ℝ} (hz : 0 < z) : 1 < f81Ratio z := by
  sorry

theorem f81_population_inverse {z : ℝ} (hz : 0 ≤ z) :
    recoverScaledPopulation (f81Ratio z) = z := by
  sorry

theorem f81_recover_population {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    recoverScaledPopulation
      (tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂)) / decay = θ := by
  sorry

theorem f81_parameters_identified {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂)
    (h₃ : tripleMode decay θ t₁ t₂ = tripleMode decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  sorry

theorem f81_data_identified (π f : κ → ℝ) (hf : mean π f = 0)
    (hm₂ : mean π (fun i => (f i)^2) ≠ 0)
    (hm₃ : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ η t₁ t₂ s₁ s₂ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairObservation π f decay θ t₁ = pairObservation π f decay η s₁)
    (h₂ : pairObservation π f decay θ t₂ = pairObservation π f decay η s₂)
    (h₃ : tripleObservation π f decay θ t₁ t₂ = tripleObservation π f decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  sorry

theorem one_rate_spectral_sum (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (i j : κ) :
    (∑ k, U i k * (if k = k₀ then 0 else -decay) * U j k) =
      decay * (U i k₀ * U j k₀ - (if i = j then 1 else 0)) := by
  sorry

theorem one_rate_generator (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (hzero : ∀ i, U i k₀ = Real.sqrt (π i)) (i j : κ) :
    unsymmetrize π
      (fun a b => ∑ k, U a k * (if k = k₀ then 0 else -decay) * U b k) i j =
      decay * (π j - if i = j then 1 else 0) := by
  sorry

theorem normalized_f81_rate (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ) :
    weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) =
      decay * (1 - ∑ i, (π i)^2) := by
  sorry

theorem f81_rate_from_normalization (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ)
    (hn : weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) = 1) :
    decay = 1 / (1 - ∑ i, (π i)^2) := by
  sorry

/-- Probability that at least two of three lineages survive a branch. -/
def threeSurvival (c s : ℝ) : ℝ :=
  Real.exp (-(3 * c) * s) +
    ∫ x : ℝ in 0..s, 3 * c * Real.exp (-(3 * c) * x) * Real.exp (-c * (s - x))

/-- Unfinished ingroup at the outgroup split, with internal durations b and s. -/
def unfinished (c b s : ℝ) : ℝ :=
  (1 - Real.exp (-c * b)) * Real.exp (-c * s) +
  Real.exp (-c * b) * threeSurvival c s

theorem three_survival_exact {c : ℝ} (hc : 0 < c) (s : ℝ) :
    threeSurvival c s = (3 * Real.exp (-c * s) - Real.exp (-c * s) ^ 3) / 2 := by
  sorry

theorem unfinished_exact {c : ℝ} (hc : 0 < c) (b s : ℝ) :
    unfinished c b s = Real.exp (-c * s) +
      Real.exp (-c * b) * Real.exp (-c * s) * (1 - Real.exp (-c * s) ^ 2) / 2 := by
  sorry

theorem unfinished_bounds {c b s : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hs : 0 < s) :
    0 < Real.exp (-c * s) ∧ Real.exp (-c * s) ≤ unfinished c b s ∧
    unfinished c b s ≤ 3 * Real.exp (-c * s) / 2 ∧ unfinished c b s < 1 := by
  sorry

theorem unfinished_error {δ r r' : ℝ} (hδ : 0 ≤ δ) (p : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) :
    |(1 - δ) * p + δ * r - ((1 - δ) * p + δ * r')| ≤ δ := by
  sorry

theorem separated_after_truncation {x y x' y' δ ε : ℝ} (hx : |x - x'| ≤ δ)
    (hy : |y - y'| ≤ ε) (hgap : δ + ε < |x - y|) : x' ≠ y' := by
  sorry

end ReversibleTimesChallenge
