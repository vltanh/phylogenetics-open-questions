import Mathlib

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace ReversibleTimesChallenge

def pairMode (λ θ t : ℝ) : ℝ := Real.exp (-2 * λ * t) / (1 + θ * λ)

def coalescentRate (θ : ℝ) : ℝ := 2 / θ

/-- An exponential waiting-time density integrated against a decay mode. -/
def tailTransform (c k : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, c * Real.exp (-c * x) * Real.exp (-k * x)

def finiteTransform (c k d : ℝ) : ℝ :=
  ∫ x : ℝ in 0..d, c * Real.exp (-c * x) * Real.exp (-k * x)

/-- Exact pair history, with its exponential coalescent delay retained. -/
def pairHistory (λ θ t : ℝ) : ℝ :=
  Real.exp (-2 * λ * t) * tailTransform (coalescentRate θ) (2 * λ)

/-- The sister pair coalesces before entering the root population. -/
def earlyHistory (λ θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-λ * (t₁ + 2 * t₂)) *
    finiteTransform (coalescentRate θ) λ (t₂ - t₁) *
    tailTransform (coalescentRate θ) (2 * λ)

/-- No earlier coalescence; all three equally likely root histories have the same contrast. -/
def lateHistory (λ θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * λ * t₂) *
    tailTransform (3 * coalescentRate θ) (3 * λ) *
    tailTransform (coalescentRate θ) (2 * λ)

def tripleHistory (λ θ t₁ t₂ : ℝ) : ℝ :=
  earlyHistory λ θ t₁ t₂ + lateHistory λ θ t₁ t₂

def tripleMode (λ θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-λ * (t₁ + 2 * t₂)) / ((1 + θ * λ / 2) * (1 + θ * λ))

def spectralContrast (a b θ : ℝ) : ℝ :=
  (b / a) * Real.log (1 + a * θ) - Real.log (1 + b * θ)

def recoverTime (λ θ d : ℝ) : ℝ :=
  -(Real.log d + Real.log (1 + θ * λ)) / (2 * λ)

def populationOffset (λ θ : ℝ) : ℝ := Real.log (1 + θ * λ) / (2 * λ)

def f81Ratio (z : ℝ) : ℝ := (2 + z)^2 / (4 * (1 + z))

def recoverScaledPopulation (R : ℝ) : ℝ :=
  2 * (R - 1 + Real.sqrt (R * (R - 1)))

def tripleRatio (x y m : ℝ) : ℝ := x * y^2 / m^2

def mean {κ : Type*} [Fintype κ] (π f : κ → ℝ) : ℝ := ∑ i, π i * f i

def f81Transition {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (λ t : ℝ) (i j : κ) : ℝ :=
  π j + Real.exp (-λ * t) * ((if i = j then 1 else 0) - π j)

def transport {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : κ → ℝ) (λ t : ℝ) (f : κ → ℝ) (i : κ) : ℝ :=
  ∑ j, f81Transition π λ t i j * f j

/-- The ordinary pruning expectation of one centered contrast at three gene-tree tips. -/
def geneTriple {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (λ T₁ T₂ : ℝ) : ℝ :=
  mean π (fun r =>
    transport π λ (T₂ - T₁) (fun s => (transport π λ T₁ f s)^2) r *
    transport π λ T₂ f r)

def pairObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (λ θ t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0,
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      mean π (fun r => (transport π λ (t + x) f r)^2)

/-- The early and late finite-coalescent-history expectations of actual pruning values. -/
def earlyObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (λ θ t₁ t₂ : ℝ) : ℝ :=
  ∫ x : ℝ in 0..(t₂ - t₁),
    coalescentRate θ * Real.exp (-coalescentRate θ * x) *
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f λ (t₁ + x) (t₂ + y))

def lateObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (λ θ t₁ t₂ : ℝ) : ℝ :=
  Real.exp (-coalescentRate θ * (t₂ - t₁)) *
    (∫ x : ℝ in Ioi 0,
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        (∫ y : ℝ in Ioi 0,
          coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            geneTriple π f λ (t₂ + x) (t₂ + x + y)))

def tripleObservation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π f : κ → ℝ) (λ θ t₁ t₂ : ℝ) : ℝ :=
  earlyObservation π f λ θ t₁ t₂ + lateObservation π f λ θ t₁ t₂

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
  simpa using integral_exp_mul_Ioi (by linarith : -r < 0) 0

theorem exponential_finite {r : ℝ} (hr : 0 < r) (d : ℝ) :
    (∫ x : ℝ in 0..d, Real.exp (-r * x)) = (1 - Real.exp (-r * d)) / r := by
  have h := intervalIntegral.integral_comp_mul_right
    (a := (0 : ℝ)) (b := d) Real.exp (c := -r) (by linarith : -r ≠ 0)
  simp only [zero_mul, smul_eq_mul, integral_exp, Real.exp_zero] at h
  calc
    _ = (-r)⁻¹ * (Real.exp (d * -r) - 1) := by
      simpa only [mul_comm] using h
    _ = _ := by
      rw [show d * -r = -r * d by ring]
      field_simp [hr.ne']
      ring

theorem tail_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) :
    tailTransform c k = c / (c + k) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (-k * x)) =
      (fun x => c * Real.exp (-(c + k) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [tailTransform, he, integral_const_mul, exponential_tail (by linarith)]
  ring

theorem finite_transform {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (d : ℝ) :
    finiteTransform c k d = c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (-k * x)) =
      (fun x => c * Real.exp (-(c + k) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [finiteTransform, he, intervalIntegral.integral_const_mul,
    exponential_finite (by linarith)]
  ring

theorem pair_history_exact {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    pairHistory λ θ t = pairMode λ θ t := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  rw [pairHistory, tail_transform hc (by positivity)]
  dsimp [coalescentRate, pairMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * λ by positivity)]
  ring

/-- Exact cancellation of the early and all late three-lineage histories. -/
theorem triple_history_exact {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ)
    (t₁ t₂ : ℝ) : tripleHistory λ θ t₁ t₂ = tripleMode λ θ t₁ t₂ := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  have he : Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * λ * t₂) =
      Real.exp (-λ * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + λ) * (t₂ - t₁)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [tripleHistory, earlyHistory, lateHistory,
    finite_transform hc hλ, tail_transform hc (by positivity),
    tail_transform (by positivity : 0 < 3 * coalescentRate θ) (by positivity), he]
  have hratio : (3 * coalescentRate θ) / (3 * coalescentRate θ + 3 * λ) =
      coalescentRate θ / (coalescentRate θ + λ) := by
    field_simp [ne_of_gt (show 0 < coalescentRate θ + λ by linarith)]
    ring
  rw [hratio]
  have hcancel : Real.exp (-λ * (t₁ + 2 * t₂)) *
      (coalescentRate θ / (coalescentRate θ + λ) *
        (1 - Real.exp (-(coalescentRate θ + λ) * (t₂ - t₁)))) *
      (coalescentRate θ / (coalescentRate θ + 2 * λ)) +
      Real.exp (-λ * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + λ) * (t₂ - t₁)) *
      (coalescentRate θ / (coalescentRate θ + λ)) *
      (coalescentRate θ / (coalescentRate θ + 2 * λ)) =
      Real.exp (-λ * (t₁ + 2 * t₂)) *
        (coalescentRate θ / (coalescentRate θ + λ)) *
        (coalescentRate θ / (coalescentRate θ + 2 * λ)) := by ring
  rw [hcancel]
  dsimp [coalescentRate, tripleMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * λ by positivity),
    ne_of_gt (show 0 < 1 + θ * λ / 2 by positivity)]
  ring

theorem pair_mode_pos {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    0 < pairMode λ θ t := by
  exact div_pos (Real.exp_pos _) (by dsimp; positivity)

theorem log_pair_mode {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode λ θ t) = -2 * λ * t - Real.log (1 + θ * λ) := by
  rw [pairMode, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem recover_time {λ θ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (t : ℝ) :
    recoverTime λ θ (pairMode λ θ t) = t := by
  rw [recoverTime, log_pair_mode hλ.le hθ]
  field_simp [hλ.ne']
  ring

theorem population_bracket {λ θ t : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (ht : 0 ≤ t) :
    θ ≤ (1 / pairMode λ θ t - 1) / λ := by
  have hd : 0 < pairMode λ θ t := pair_mode_pos hλ.le hθ t
  have hden : 1 + θ * λ ≠ 0 := by positivity
  have he : pairMode λ θ t * (1 + θ * λ) ≤ 1 := by
    rw [pairMode, div_mul_cancel₀ _ hden]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  apply (le_div_iff₀ hλ).2
  apply (mul_le_mul_right hd).1
  rw [sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
  nlinarith

theorem contrast_from_modes {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode b θ t) - (b / a) * Real.log (pairMode a θ t) =
      spectralContrast a b θ := by
  rw [log_pair_mode hb.le hθ, log_pair_mode ha.le hθ]
  dsimp [spectralContrast]
  rw [mul_comm θ a, mul_comm θ b]
  field_simp [ha.ne']
  ring

theorem contrast_hasDeriv {a b θ : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) :
    HasDerivAt (spectralContrast a b)
      (b * (b - a) * θ / ((1 + a * θ) * (1 + b * θ))) θ := by
  have hb : 0 < b := ha.trans hab
  have h₁ : 1 + a * θ ≠ 0 := by positivity
  have h₂ : 1 + b * θ ≠ 0 := by positivity
  have hA := (((hasDerivAt_id θ).const_mul a).const_add 1).log h₁
  have hB := (((hasDerivAt_id θ).const_mul b).const_add 1).log h₂
  unfold spectralContrast
  convert (hA.const_mul (b / a)).sub hB using 1 <;>
    field_simp [ha.ne', h₁, h₂] <;> ring

theorem contrast_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (spectralContrast a b) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro θ hθ
    exact (contrast_hasDeriv ha hab hθ).continuousAt.continuousWithinAt
  · intro θ hθ
    have ht : 0 < θ := by simpa using hθ
    rw [(contrast_hasDeriv ha hab ht).deriv]
    have hb : 0 < b := ha.trans hab
    exact div_pos (mul_pos (mul_pos hb (sub_pos.mpr hab)) ht) (by positivity)

/-- Two distinct nonzero reversible modes identify both population and time. -/
theorem two_modes_identify {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (hθ : 0 < θ) (hη : 0 < η)
    (hA : pairMode a θ t = pairMode a η s)
    (hB : pairMode b θ t = pairMode b η s) : θ = η ∧ t = s := by
  have hb : 0 < b := ha.trans hab
  have hcontrast : spectralContrast a b θ = spectralContrast a b η := by
    rw [← contrast_from_modes ha hb hθ t, ← contrast_from_modes ha hb hη s, hA, hB]
  have he := (contrast_strictMono ha hab).injOn hθ hη hcontrast
  refine ⟨he, ?_⟩
  subst η
  have ht := congrArg (recoverTime a θ) hA
  simpa only [recover_time ha hθ] using ht

/-- The complete one-mode ambiguity is a common additive shift of all node ages. -/
theorem one_mode_fibre {λ θ η t s : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode λ θ t = pairMode λ η s ↔
      t + populationOffset λ θ = s + populationOffset λ η := by
  constructor
  · intro h
    have hh := congrArg Real.log h
    rw [log_pair_mode hλ.le hθ, log_pair_mode hλ.le hη] at hh
    dsimp [populationOffset]
    field_simp [hλ.ne']
    nlinarith
  · intro h
    apply Real.log_injOn_pos (pair_mode_pos hλ.le hθ t) (pair_mode_pos hλ.le hη s)
    rw [log_pair_mode hλ.le hθ, log_pair_mode hλ.le hη]
    dsimp [populationOffset] at h
    field_simp [hλ.ne'] at h
    nlinarith

theorem one_mode_shift {λ θ η t : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode λ η (t + populationOffset λ θ - populationOffset λ η) =
      pairMode λ θ t := by
  apply (one_mode_fibre hλ hη hθ).2
  ring

theorem one_mode_age_differences {λ θ η t₁ t₂ s₁ s₂ : ℝ}
    (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode λ θ t₁ = pairMode λ η s₁)
    (h₂ : pairMode λ θ t₂ = pairMode λ η s₂) : t₁ - t₂ = s₁ - s₂ := by
  have he₁ := (one_mode_fibre hλ hθ hη).1 h₁
  have he₂ := (one_mode_fibre hλ hθ hη).1 h₂
  linarith

theorem positive_shift_iff (λ θ η t : ℝ) :
    0 < t + populationOffset λ θ - populationOffset λ η ↔
      populationOffset λ η < t + populationOffset λ θ := by
  constructor <;> intro h <;> linarith

/-- Without a rate normalization, reciprocal time/rate scaling is invisible. -/
theorem rate_scale_invariance {λ θ t c : ℝ} (hc : c ≠ 0) :
    pairMode (c * λ) (θ / c) (t / c) = pairMode λ θ t := by
  unfold pairMode
  have h₁ : -2 * (c * λ) * (t / c) = -2 * λ * t := by field_simp [hc]; ring
  have h₂ : 1 + θ / c * (c * λ) = 1 + θ * λ := by field_simp [hc]; ring
  rw [h₁, h₂]

theorem integrated_pair_exact (S : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    integratedPair S θ t = pairOperator S θ t := by
  apply cfc_congr
  intro z hz
  rw [pair_history_exact (by linarith [hs z hz]) hθ]
  dsimp [pairMode]
  congr 1 <;> ring

theorem log_pair_operator (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    CFC.log (pairOperator S θ t) =
      cfc (fun z : ℝ => 2 * t * z - Real.log (1 - θ * z)) S := by
  let f : ℝ → ℝ := fun z => Real.exp (2 * t * z) / (1 - θ * z)
  have hf : ContinuousOn f (spectrum ℝ S) := S.finite_real_spectrum.continuousOn f
  have hl : ContinuousOn Real.log (f '' spectrum ℝ S) :=
    (S.finite_real_spectrum.image f).continuousOn Real.log
  change cfc Real.log (cfc f S) = _
  rw [← cfc_comp' Real.log f S hl hf hS]
  apply cfc_congr
  intro z hz
  have hproduct : θ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le (hs z hz)
  have hd : 0 < 1 - θ * z := by linarith
  dsimp [f]
  rw [Real.log_div (Real.exp_ne_zero _) hd.ne', Real.log_exp]

/-- Matrix logs are observable functions; no common eigenbasis is assumed between models. -/
theorem log_pair_difference (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t s : ℝ) :
    CFC.log (pairOperator S θ s) - CFC.log (pairOperator S θ t) =
      (2 * (s - t)) • S := by
  rw [log_pair_operator S hS hθ hs, log_pair_operator S hS hθ hs,
    ← cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _)
      (S.finite_real_spectrum.continuousOn _)]
  calc
    _ = cfc (fun z : ℝ => (2 * (s - t)) * z) S := by
      apply cfc_congr
      intro z hz
      ring
    _ = _ := cfc_const_mul_id _ S hS

theorem weighted_rate_smul (π : κ → ℝ) (S : Matrix κ κ ℝ) (c : ℝ) :
    weightedRate π (c • S) = c * weightedRate π S := by
  unfold weightedRate
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc
    -(∑ i, π i * (c * S i i)) = -(c * ∑ i, π i * S i i) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by ring

/-- Normalized substitution generator recovered from any two unequal pair ages. -/
theorem recover_generator_exact (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) :
    recoverGenerator π (pairOperator S θ t) (pairOperator S θ s) = S := by
  have hk : 2 * (s - t) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hts))
  rw [recoverGenerator, log_pair_difference S hS hθ hs, weighted_rate_smul, hn, mul_one,
    smul_smul, inv_mul_cancel₀ hk, one_smul]

theorem unequal_age_operators (π : κ → ℝ) (S : Matrix κ κ ℝ)
    (hS : S.IsHermitian) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hn : weightedRate π S = 1)
    {t s : ℝ} (hts : t ≠ s) : pairOperator S θ t ≠ pairOperator S θ s := by
  intro he
  have hd := log_pair_difference S hS hθ hs t s
  rw [he, sub_self] at hd
  have hh := congrArg (weightedRate π) hd
  rw [weighted_rate_smul, hn] at hh
  simp [weightedRate] at hh
  exact hts (by linarith)

/-- The unknown-generator theorem compares competing models through observed matrices only. -/
theorem unknown_generator_identified (π : κ → ℝ) (S R : Matrix κ κ ℝ)
    (hS : S.IsHermitian) (hR : R.IsHermitian) {θ η t s v w : ℝ}
    (hθ : 0 < θ) (hη : 0 < η)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (hr : ∀ z ∈ spectrum ℝ R, z ≤ 0)
    (hnS : weightedRate π S = 1) (hnR : weightedRate π R = 1) (hts : t ≠ s)
    (h₁ : pairOperator S θ t = pairOperator R η v)
    (h₂ : pairOperator S θ s = pairOperator R η w) : S = R := by
  have hvw : v ≠ w := by
    intro hv
    have he : pairOperator S θ t = pairOperator S θ s := by rw [h₁, h₂, hv]
    exact unequal_age_operators π S hS hθ hs hnS hts he
  calc
    S = recoverGenerator π (pairOperator S θ t) (pairOperator S θ s) :=
      (recover_generator_exact π S hS hθ hs hnS hts).symm
    _ = recoverGenerator π (pairOperator R η v) (pairOperator R η w) := by rw [h₁, h₂]
    _ = R := recover_generator_exact π R hR hη hr hnR hvw

/-- Equality of observed matrices gives equality of each mode at the recovered generator. -/
theorem operator_modes_equal (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ η t s λ : ℝ} (hλ : -λ ∈ spectrum ℝ S)
    (he : pairOperator S θ t = pairOperator S η s) :
    pairMode λ θ t = pairMode λ η s := by
  have heq := eqOn_of_cfc_eq_cfc he
    (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _) hS
  have h := heq hλ
  simpa [pairMode, mul_neg, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using h

theorem one_rate_operators_iff (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {λ θ η t s : ℝ} (hλS : -λ ∈ spectrum ℝ S)
    (hspec : ∀ z ∈ spectrum ℝ S, z = 0 ∨ z = -λ) :
    pairOperator S θ t = pairOperator S η s ↔ pairMode λ θ t = pairMode λ η s := by
  constructor
  · exact operator_modes_equal S hS hλS
  · intro h
    apply cfc_congr
    intro z hz
    rcases hspec z hz with hz | hz
    · subst z
      simp
    · subst z
      simpa [pairMode, mul_neg, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using h

theorem known_generator_parameters_identified (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {a b θ η t s : ℝ} (ha : 0 < a) (hab : a < b)
    (haS : -a ∈ spectrum ℝ S) (hbS : -b ∈ spectrum ℝ S)
    (hθ : 0 < θ) (hη : 0 < η) (he : pairOperator S θ t = pairOperator S η s) :
    θ = η ∧ t = s := by
  exact two_modes_identify ha hab hθ hη
    (operator_modes_equal S hS haS he) (operator_modes_equal S hS hbS he)

/-- The complete two-pair inverse in the distinct-rate case, with no shared spectral basis. -/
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
  have hSR := unknown_generator_identified π S R hS hR hθ hη hs hr hnS hnR hts h₁ h₂
  subst R
  obtain ⟨hθη, htv⟩ := known_generator_parameters_identified S hS ha hab haS hbS hθ hη h₁
  obtain ⟨_, hsw⟩ := known_generator_parameters_identified S hS ha hab haS hbS hθ hη h₂
  exact ⟨rfl, hθη, htv, hsw⟩

/-- Detailed balance and the ordinary Markov semigroup reduce two-tip pruning. -/
theorem gene_pair_semigroup (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (t : ℝ) (i j : κ) : genePair π (K t) i j = π i * K (2 * t) i j := by
  unfold genePair
  have he : ∀ r, π r * K t r i * K t r j = π i * (K t i r * K t r j) := by
    intro r
    rw [hrev t r i]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, hsemi, show t + t = 2 * t by ring]

theorem gene_pair_marginal (π : κ → ℝ) (K : Matrix κ κ ℝ)
    (hrow : ∀ i, ∑ j, K i j = 1)
    (hstat : ∀ j, ∑ i, π i * K i j = π j) (i : κ) :
    ∑ j, genePair π K i j = π i := by
  unfold genePair
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact hstat i

theorem symmetrize_inverse (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : unsymmetrize π (symmetrize π Q) = Q := by
  ext i j
  dsimp [unsymmetrize, symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne', (Real.sqrt_pos.2 (hπ j)).ne'] <;> ring

theorem symmetrize_diagonal (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) (i : κ) : symmetrize π Q i i = Q i i := by
  dsimp [symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne']

theorem normalized_rate_preserved (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : weightedRate π (symmetrize π Q) = weightedRate π Q := by
  unfold weightedRate
  simp_rw [symmetrize_diagonal π hπ]

/-- The standard finite-dimensional spectral theorem is used here, with no simple-spectrum rule. -/
theorem cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ) (i j : κ) :
    (cfc f S) i j = ∑ k,
      (hS.eigenvectorUnitary : Matrix κ κ ℝ) i k * f (hS.eigenvalues k) *
        (hS.eigenvectorUnitary : Matrix κ κ ℝ) j k := by
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp [Matrix.mul_apply, Matrix.mul_diagonal, Function.comp_def, Matrix.star_apply]

theorem integrate_cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ k, IntegrableOn (fun x => f x (hS.eigenvalues k)) (Ioi 0))
    (i j : κ) :
    (∫ x : ℝ in Ioi 0, (cfc (f x) S) i j) =
      (cfc (fun z => ∫ x : ℝ in Ioi 0, f x z) S) i j := by
  simp_rw [cfc_entry S hS]
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const, integral_const_mul]
  · intro k hk
    exact ((hf k).const_mul _).mul_const _

theorem pair_density_integrable {c z : ℝ} (hc : 0 < c) (hz : z ≤ 0) (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (2 * (t + x) * z)) (Ioi 0) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (2 * (t + x) * z)) =
      (fun x => (c * Real.exp (2 * t * z)) * Real.exp ((-c + 2 * z) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact (integrableOn_exp_mul_Ioi (by linarith : -c + 2 * z < 0) 0).const_mul _

theorem pair_density_integral (z θ t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) = pairHistory (-z) θ t := by
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) =
      (fun x => Real.exp (-2 * -z * t) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * -z) * x))) := by
    funext x
    rw [show 2 * (t + x) * z = -2 * -z * t + -(2 * -z) * x by ring,
      Real.exp_add]
    ring
  rw [he, integral_const_mul]
  rfl

theorem integrated_matrix_entry_integrable (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) (Ioi 0) := by
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) =
      (fun x => ∑ k,
        (hS.eigenvectorUnitary : Matrix κ κ ℝ) i k *
          (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
            Real.exp (2 * (t + x) * hS.eigenvalues k)) *
          (hS.eigenvectorUnitary : Matrix κ κ ℝ) j k) := by
    funext x
    rw [cfc_entry S hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  apply integrable_finsetSum Finset.univ
  intro k hk
  exact ((pair_density_integrable (div_pos (by norm_num) hθ)
    (hs _ (hS.eigenvalues_mem_spectrum_real k)) t).const_mul _).mul_const _

theorem integrated_matrix_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) =
      integratedPair S θ t i j := by
  have he : ∀ x : ℝ,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j =
      (cfc (fun z : ℝ => coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) S) i j := by
    intro x
    rw [cfc_const_mul _ _ S (S.finite_real_spectrum.continuousOn _)]
    rfl
  simp_rw [he]
  rw [integrate_cfc_entry S hS _ (fun k =>
    pair_density_integrable (div_pos (by norm_num) hθ)
      (hs _ (hS.eigenvalues_mem_spectrum_real k)) t)]
  simp_rw [pair_density_integral]
  rfl

/-- The spectral relation is the ordinary reversible transition-semigroup identity.
The conclusion integrates actual two-tip pruning probabilities, not expected branch lengths. -/
theorem observed_pair_exact (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (K : ℝ → Matrix κ κ ℝ) (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (hspectral : ∀ u i j, π i * K u i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (cfc (fun z : ℝ => Real.exp (u * z)) S) i j)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    whiten π (observedPair π K θ t) = pairOperator S θ t := by
  ext i j
  have hi : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
  have hj : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.2 (hπ j)).ne'
  have he : ∀ x : ℝ,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) := by
    intro x
    rw [gene_pair_semigroup π K hrev hsemi, hspectral]
    ring
  dsimp [whiten, observedPair]
  simp_rw [he]
  rw [integral_const_mul, integrated_matrix_entry S hS hθ hs,
    integrated_pair_exact S hθ hs]
  field_simp [hi, hj]

/-- The one-tip frequencies are the marginals of the observed pair distribution.
Integrability is obtained, for reversible finite-state kernels, by the preceding finite spectral
sum and `pair_density_integrable`; the statement also applies to any integrable stationary kernel. -/
theorem observed_pair_marginal (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrow : ∀ u i, ∑ j, K u i j = 1)
    (hstat : ∀ u j, ∑ i, π i * K u i j = π j)
    {θ : ℝ} (hθ : 0 < θ) (t : ℝ) (i : κ)
    (hint : ∀ j, IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j) (Ioi 0)) :
    ∑ j, observedPair π K θ t i j = π i := by
  unfold observedPair
  rw [← integral_finsetSum Finset.univ (fun j hj => hint j)]
  simp_rw [← Finset.mul_sum, gene_pair_marginal π _ (hrow _) (hstat _)]
  rw [integral_mul_const, integral_const_mul,
    exponential_tail (div_pos (by norm_num) hθ)]
  have hc : coalescentRate θ ≠ 0 := ne_of_gt (div_pos (by norm_num) hθ)
  field_simp [hc]

/-- The finite reversible spectral expansion discharges the marginal's integrability premise. -/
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
  apply observed_pair_marginal π K hrow hstat hθ t i
  intro j
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j) =
      (fun x => (Real.sqrt (π i) * Real.sqrt (π j)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j)) := by
    funext x
    rw [gene_pair_semigroup π K hrev hsemi, hspectral]
    ring
  rw [he]
  exact (integrated_matrix_entry_integrable S hS hθ hs t i j).const_mul _

theorem mean_add (π f g : κ → ℝ) :
    mean π (fun i => f i + g i) = mean π f + mean π g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

theorem mean_const_mul (π f : κ → ℝ) (a : ℝ) :
    mean π (fun i => a * f i) = a * mean π f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem transport_formula (π f : κ → ℝ) (λ t : ℝ) (i : κ) :
    transport π λ t f i =
      mean π f + Real.exp (-λ * t) * (f i - mean π f) := by
  have he : ∀ j, f81Transition π λ t i j * f j =
      π j * f j + Real.exp (-λ * t) * (if j = i then f j else 0) -
        Real.exp (-λ * t) * (π j * f j) := by
    intro j
    by_cases h : i = j
    · subst j
      simp [f81Transition]
      ring
    · simp [f81Transition, h, Ne.symm h]
      ring
  unfold transport
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [mean]
  ring

theorem transport_centered (π f : κ → ℝ) (hf : mean π f = 0)
    (λ t : ℝ) (i : κ) : transport π λ t f i = Real.exp (-λ * t) * f i := by
  rw [transport_formula, hf]
  ring

theorem transport_const_mul (π f : κ → ℝ) (λ t a : ℝ) (i : κ) :
    transport π λ t (fun j => a * f j) i = a * transport π λ t f i := by
  rw [transport_formula, transport_formula, mean_const_mul]
  ring

/-- Literal F81 pruning on a three-tip gene tree; no coalescent moment is assumed. -/
theorem gene_triple_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (λ T₁ T₂ : ℝ) :
    geneTriple π f λ T₁ T₂ =
      Real.exp (-λ * (T₁ + 2 * T₂)) * mean π (fun i => (f i)^3) := by
  have hsquare : (fun s => (transport π λ T₁ f s)^2) =
      (fun s => (Real.exp (-λ * T₁))^2 * (f s)^2) := by
    funext s
    rw [transport_centered π f hf]
    ring
  have houter : ∀ r,
      transport π λ (T₂ - T₁) (fun s => (transport π λ T₁ f s)^2) r *
        transport π λ T₂ f r =
      ((Real.exp (-λ * T₁))^2 * Real.exp (-λ * T₂)) *
        ((mean π (fun s => (f s)^2) * (1 - Real.exp (-λ * (T₂ - T₁)))) * f r +
          Real.exp (-λ * (T₂ - T₁)) * (f r)^3) := by
    intro r
    rw [hsquare, transport_const_mul, transport_formula, transport_centered π f hf]
    ring
  unfold geneTriple
  simp_rw [houter]
  rw [mean_const_mul, mean_add, mean_const_mul, mean_const_mul, hf]
  have he : (Real.exp (-λ * T₁))^2 * Real.exp (-λ * T₂) *
      Real.exp (-λ * (T₂ - T₁)) = Real.exp (-λ * (T₁ + 2 * T₂)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((Real.exp (-λ * T₁))^2 * Real.exp (-λ * T₂) *
        Real.exp (-λ * (T₂ - T₁))) * mean π (fun s => (f s)^3) := by ring
    _ = _ := by rw [he]

theorem early_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (λ θ t₁ t₂ : ℝ) :
    earlyObservation π f λ θ t₁ t₂ =
      mean π (fun i => (f i)^3) * earlyHistory λ θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f λ (t₁ + x) (t₂ + y) =
      (m * Real.exp (-λ * (t₁ + 2 * t₂)) * Real.exp (-λ * x)) *
        Real.exp (-(2 * λ) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -λ * (t₁ + x + 2 * (t₂ + y)) =
        -λ * (t₁ + 2 * t₂) + -λ * x + -(2 * λ) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f λ (t₁ + x) (t₂ + y)) =
      (m * Real.exp (-λ * (t₁ + 2 * t₂)) * Real.exp (-λ * x)) *
        tailTransform (coalescentRate θ) (2 * λ) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-λ * (t₁ + 2 * t₂)) * Real.exp (-λ * x)) *
            Real.exp (-(2 * λ) * y))) =
        (fun y => (m * Real.exp (-λ * (t₁ + 2 * t₂)) * Real.exp (-λ * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * λ) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold earlyObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((m * Real.exp (-λ * (t₁ + 2 * t₂)) * Real.exp (-λ * x)) *
          tailTransform (coalescentRate θ) (2 * λ))) =
      (fun x => (m * Real.exp (-λ * (t₁ + 2 * t₂)) *
        tailTransform (coalescentRate θ) (2 * λ)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) * Real.exp (-λ * x))) := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul]
  dsimp [m, earlyHistory, finiteTransform]
  ring

theorem late_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (λ θ t₁ t₂ : ℝ) :
    lateObservation π f λ θ t₁ t₂ =
      mean π (fun i => (f i)^3) * lateHistory λ θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f λ (t₂ + x) (t₂ + x + y) =
      (m * Real.exp (-3 * λ * t₂) * Real.exp (-(3 * λ) * x)) *
        Real.exp (-(2 * λ) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -λ * (t₂ + x + 2 * (t₂ + x + y)) =
        -3 * λ * t₂ + -(3 * λ) * x + -(2 * λ) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f λ (t₂ + x) (t₂ + x + y)) =
      (m * Real.exp (-3 * λ * t₂) * Real.exp (-(3 * λ) * x)) *
        tailTransform (coalescentRate θ) (2 * λ) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-3 * λ * t₂) * Real.exp (-(3 * λ) * x)) *
            Real.exp (-(2 * λ) * y))) =
        (fun y => (m * Real.exp (-3 * λ * t₂) * Real.exp (-(3 * λ) * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * λ) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold lateObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        ((m * Real.exp (-3 * λ * t₂) * Real.exp (-(3 * λ) * x)) *
          tailTransform (coalescentRate θ) (2 * λ))) =
      (fun x => (m * Real.exp (-3 * λ * t₂) *
        tailTransform (coalescentRate θ) (2 * λ)) *
        ((3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
          Real.exp (-(3 * λ) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  dsimp [m, lateHistory, tailTransform]
  ring

/-- The exact population triple moment is proved from the two nested history integrals. -/
theorem triple_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f λ θ t₁ t₂ =
      mean π (fun i => (f i)^3) * tripleMode λ θ t₁ t₂ := by
  rw [tripleObservation, early_observation_exact π f hf, late_observation_exact π f hf,
    ← mul_add, ← tripleHistory, triple_history_exact hλ hθ]

theorem indicator_mean (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (indicatorContrast π i) = 0 := by
  unfold mean indicatorContrast
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← Finset.sum_mul, hπ, one_mul, sub_self]

theorem indicator_second (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^2) = π i * (1 - π i) := by
  have he : ∀ j, π j * (indicatorContrast π i j)^2 =
      (if j = i then π j * (1 - 2 * π i) else 0) + π j * (π i)^2 := by
    intro j
    by_cases hj : j = i <;> simp [indicatorContrast, hj] <;> ring
  unfold mean
  simp_rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hπ, one_mul]
  ring

theorem indicator_third (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^3) =
      π i * (1 - π i) * (1 - 2 * π i) := by
  have he : ∀ j, π j * (indicatorContrast π i j)^3 =
      (if j = i then π j * (1 - 3 * π i + 3 * (π i)^2) else 0) - π j * (π i)^3 := by
    intro j
    by_cases hj : j = i <;> simp [indicatorContrast, hj] <;> ring
  unfold mean
  simp_rw [he, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hπ, one_mul]
  ring

/-- At least three positive-frequency states guarantee a nonzero third contrast. -/
theorem exists_third_contrast (π : κ → ℝ) (hπ : ∑ i, π i = 1)
    (hpos : ∀ i, 0 < π i) (hcard : 3 ≤ Fintype.card κ) :
    ∃ i, mean π (indicatorContrast π i) = 0 ∧
      0 < mean π (fun j => (indicatorContrast π i j)^2) ∧
      0 < mean π (fun j => (indicatorContrast π i j)^3) := by
  have hex : ∃ i, π i < 1 / 2 := by
    by_contra hn
    push_neg at hn
    have hs : (Fintype.card κ : ℝ) * (1 / 2) ≤ ∑ i, π i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i hi => hn i)
    have hc : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hcard
    rw [hπ] at hs
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, indicator_mean π hπ i, ?_, ?_⟩
  · rw [indicator_second π hπ]
    exact mul_pos (hpos i) (by linarith)
  · rw [indicator_third π hπ]
    exact mul_pos (mul_pos (hpos i) (by linarith)) (by linarith)

/-- This explains the excluded binary-symmetric case; no stronger nonidentifiability is claimed. -/
theorem binary_symmetric_third_zero (f : Fin 2 → ℝ)
    (hf : mean (fun _ : Fin 2 => (1 / 2 : ℝ)) f = 0) :
    mean (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i => (f i)^3) = 0 := by
  have hs : f 1 = -f 0 := by
    simp [mean, Fin.sum_univ_two] at hf
    linarith
  simp [mean, Fin.sum_univ_two, hs]

theorem pair_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f λ θ t =
      mean π (fun i => (f i)^2) * pairMode λ θ t := by
  have hg : ∀ x : ℝ, mean π (fun r => (transport π λ (t + x) f r)^2) =
      (Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
        Real.exp (-(2 * λ) * x) := by
    intro x
    simp_rw [transport_centered π f hf, mul_pow]
    rw [mean_const_mul, pow_two, ← Real.exp_add,
      show -λ * (t + x) + -λ * (t + x) = -2 * λ * t + -(2 * λ) * x by ring,
      Real.exp_add]
    ring
  unfold pairObservation
  simp_rw [hg]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
          Real.exp (-(2 * λ) * x))) =
      (fun x => (Real.exp (-2 * λ * t) * mean π (fun i => (f i)^2)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * λ) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  calc
    _ = mean π (fun i => (f i)^2) * pairHistory λ θ t := by
      dsimp [pairHistory, tailTransform]
      ring
    _ = _ := by rw [pair_history_exact hλ hθ]

theorem normalized_pair_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^2) ≠ 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f λ θ t / mean π (fun i => (f i)^2) = pairMode λ θ t := by
  rw [pair_observation_exact π f hf hλ hθ]
  field_simp [hm]

theorem normalized_triple_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^3) ≠ 0)
    {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f λ θ t₁ t₂ / mean π (fun i => (f i)^3) =
      tripleMode λ θ t₁ t₂ := by
  rw [triple_observation_exact π f hf hλ hθ]
  field_simp [hm]

theorem triple_mode_pos {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    0 < tripleMode λ θ t₁ t₂ := by
  exact div_pos (Real.exp_pos _) (by dsimp; positivity)

theorem f81_observable_ratio {λ θ : ℝ} (hλ : 0 ≤ λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleRatio (pairMode λ θ t₁) (pairMode λ θ t₂) (tripleMode λ θ t₁ t₂) =
      f81Ratio (θ * λ) := by
  have hd : 1 + θ * λ ≠ 0 := by positivity
  have hh : 1 + θ * λ / 2 ≠ 0 := by positivity
  have he : Real.exp (-2 * λ * t₁) * (Real.exp (-2 * λ * t₂))^2 =
      (Real.exp (-λ * (t₁ + 2 * t₂)))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hfactor (u v w d h : ℝ) (hw : w ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
      ((u / d) * (v / d)^2) / (w / (h * d))^2 =
        (u * v^2 / w^2) * (h^2 / d) := by
    field_simp [hw, hd, hh]
    ring
  unfold tripleRatio pairMode tripleMode f81Ratio
  rw [hfactor _ _ _ _ _ (Real.exp_ne_zero _) hd hh, he,
    div_self (pow_ne_zero 2 (Real.exp_ne_zero _)), one_mul]
  field_simp [hd]
  ring

theorem f81_ratio_excess {z : ℝ} (hz : 0 ≤ z) :
    f81Ratio z - 1 = z^2 / (4 * (1 + z)) := by
  unfold f81Ratio
  field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
  ring

theorem f81_ratio_gt_one {z : ℝ} (hz : 0 < z) : 1 < f81Ratio z := by
  have he := f81_ratio_excess hz.le
  have hp : 0 < z^2 / (4 * (1 + z)) := by positivity
  linarith

/-- The nonnegative branch of the square root gives a closed population-size inverse. -/
theorem f81_population_inverse {z : ℝ} (hz : 0 ≤ z) :
    recoverScaledPopulation (f81Ratio z) = z := by
  let δ := z * (z + 2) / (4 * (1 + z))
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hs : (f81Ratio z) * (f81Ratio z - 1) = δ^2 := by
    rw [f81_ratio_excess hz]
    dsimp [f81Ratio, δ]
    field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
    ring
  rw [recoverScaledPopulation, hs, Real.sqrt_sq hδ]
  dsimp [f81Ratio, δ]
  field_simp [ne_of_gt (show 0 < 1 + z by linarith)]
  ring

theorem f81_recover_population {λ θ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    recoverScaledPopulation
      (tripleRatio (pairMode λ θ t₁) (pairMode λ θ t₂) (tripleMode λ θ t₁ t₂)) / λ = θ := by
  rw [f81_observable_ratio hλ.le hθ, f81_population_inverse (by positivity)]
  field_simp [hλ.ne']

/-- This includes t₁ = t₂, the zero-internal-edge/star boundary. -/
theorem f81_parameters_identified {λ θ η t₁ t₂ s₁ s₂ : ℝ}
    (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode λ θ t₁ = pairMode λ η s₁)
    (h₂ : pairMode λ θ t₂ = pairMode λ η s₂)
    (h₃ : tripleMode λ θ t₁ t₂ = tripleMode λ η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  have hp : θ = η := by
    rw [← f81_recover_population hλ hθ t₁ t₂,
      ← f81_recover_population hλ hη s₁ s₂, h₁, h₂, h₃]
  refine ⟨hp, ?_, ?_⟩
  · subst η
    have he := congrArg (recoverTime λ θ) h₁
    simpa only [recover_time hλ hθ] using he
  · subst η
    have he := congrArg (recoverTime λ θ) h₂
    simpa only [recover_time hλ hθ] using he

theorem f81_data_identified (π f : κ → ℝ) (hf : mean π f = 0)
    (hm₂ : mean π (fun i => (f i)^2) ≠ 0)
    (hm₃ : mean π (fun i => (f i)^3) ≠ 0)
    {λ θ η t₁ t₂ s₁ s₂ : ℝ} (hλ : 0 < λ) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairObservation π f λ θ t₁ = pairObservation π f λ η s₁)
    (h₂ : pairObservation π f λ θ t₂ = pairObservation π f λ η s₂)
    (h₃ : tripleObservation π f λ θ t₁ t₂ = tripleObservation π f λ η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  apply f81_parameters_identified hλ hθ hη
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₁
    simpa only [normalized_pair_observation π f hf hm₂ hλ.le hθ,
      normalized_pair_observation π f hf hm₂ hλ.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₂
    simpa only [normalized_pair_observation π f hf hm₂ hλ.le hθ,
      normalized_pair_observation π f hf hm₂ hλ.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^3)) h₃
    simpa only [normalized_triple_observation π f hf hm₃ hλ.le hθ,
      normalized_triple_observation π f hf hm₃ hλ.le hη] using he

theorem one_rate_spectral_sum (U : Matrix κ κ ℝ) (k₀ : κ) (λ : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (i j : κ) :
    (∑ k, U i k * (if k = k₀ then 0 else -λ) * U j k) =
      λ * (U i k₀ * U j k₀ - (if i = j then 1 else 0)) := by
  have he : ∀ k, U i k * (if k = k₀ then 0 else -λ) * U j k =
      -λ * (U i k * U j k) + (if k = k₀ then λ * U i k * U j k else 0) := by
    intro k
    by_cases hk : k = k₀ <;> simp [hk] <;> ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth]
  simp
  ring

/-- An irreducible reversible generator with only one nonzero rate is exactly F81.
Here the standard spectral theorem supplies its orthogonal eigenbasis and stationary zero mode. -/
theorem one_rate_generator (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (U : Matrix κ κ ℝ) (k₀ : κ) (λ : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (hzero : ∀ i, U i k₀ = Real.sqrt (π i)) (i j : κ) :
    unsymmetrize π
      (fun a b => ∑ k, U a k * (if k = k₀ then 0 else -λ) * U b k) i j =
      λ * (π j - if i = j then 1 else 0) := by
  dsimp [unsymmetrize]
  rw [one_rate_spectral_sum U k₀ λ horth, hzero, hzero]
  have hi := (Real.sqrt_pos.2 (hπ i)).ne'
  by_cases hij : i = j
  · subst j
    simp only [if_true]
    rw [← pow_two, Real.sq_sqrt (hπ i).le]
    field_simp [hi]
  · simp only [hij, if_false, sub_zero]
    calc
      _ = λ * (Real.sqrt (π j))^2 := by field_simp [hi]; ring
      _ = _ := by rw [Real.sq_sqrt (hπ j).le]

theorem normalized_f81_rate (π : κ → ℝ) (hπ : ∑ i, π i = 1) (λ : ℝ) :
    weightedRate π (fun i j => λ * (π j - if i = j then 1 else 0)) =
      λ * (1 - ∑ i, (π i)^2) := by
  unfold weightedRate
  simp only [if_true]
  have he : ∀ i, π i * (λ * (π i - 1)) = λ * (π i)^2 - λ * π i := by
    intro i
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ]
  ring

theorem f81_rate_from_normalization (π : κ → ℝ) (hπ : ∑ i, π i = 1) (λ : ℝ)
    (hn : weightedRate π (fun i j => λ * (π j - if i = j then 1 else 0)) = 1) :
    λ = 1 / (1 - ∑ i, (π i)^2) := by
  rw [normalized_f81_rate π hπ] at hn
  have hd : 1 - ∑ i, (π i)^2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hn; norm_num at hn
  exact (eq_div_iff hd).2 hn

end ReversibleTimesChallenge
