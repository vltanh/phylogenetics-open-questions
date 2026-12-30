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

theorem pair_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairHistory decay θ t = pairMode decay θ t := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  rw [pairHistory, tail_transform hc (by positivity)]
  dsimp [coalescentRate, pairMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * decay by positivity)]

/-- Exact cancellation of the early and all late three-lineage histories. -/
theorem triple_history_exact {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ)
    (t₁ t₂ : ℝ) : tripleHistory decay θ t₁ t₂ = tripleMode decay θ t₁ t₂ := by
  have hc : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  have he : Real.exp (-coalescentRate θ * (t₂ - t₁)) * Real.exp (-3 * decay * t₂) =
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [tripleHistory, earlyHistory, lateHistory,
    finite_transform hc hdecay, tail_transform hc (by positivity),
    tail_transform (by positivity : 0 < 3 * coalescentRate θ) (by positivity), he]
  have hratio : (3 * coalescentRate θ) / (3 * coalescentRate θ + 3 * decay) =
      coalescentRate θ / (coalescentRate θ + decay) := by
    field_simp [ne_of_gt (show 0 < coalescentRate θ + decay by linarith)]
  rw [hratio]
  have hcancel : Real.exp (-decay * (t₁ + 2 * t₂)) *
      (coalescentRate θ / (coalescentRate θ + decay) *
        (1 - Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)))) *
      (coalescentRate θ / (coalescentRate θ + 2 * decay)) +
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        Real.exp (-(coalescentRate θ + decay) * (t₂ - t₁)) *
      (coalescentRate θ / (coalescentRate θ + decay)) *
      (coalescentRate θ / (coalescentRate θ + 2 * decay)) =
      Real.exp (-decay * (t₁ + 2 * t₂)) *
        (coalescentRate θ / (coalescentRate θ + decay)) *
        (coalescentRate θ / (coalescentRate θ + 2 * decay)) := by ring
  rw [hcancel]
  dsimp [coalescentRate, tripleMode]
  field_simp [hθ.ne', ne_of_gt (show 0 < 1 + θ * decay by positivity),
    ne_of_gt (show 0 < 1 + θ * decay / 2 by positivity)]

theorem pair_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    0 < pairMode decay θ t := by
  unfold pairMode
  exact div_pos (Real.exp_pos _) (by positivity)

theorem log_pair_mode {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    Real.log (pairMode decay θ t) = -2 * decay * t - Real.log (1 + θ * decay) := by
  rw [pairMode, Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp]

theorem recover_time {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t : ℝ) :
    recoverTime decay θ (pairMode decay θ t) = t := by
  rw [recoverTime, log_pair_mode hdecay.le hθ]
  field_simp [hdecay.ne']
  ring

theorem population_bracket {decay θ t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (ht : 0 ≤ t) :
    θ ≤ (1 / pairMode decay θ t - 1) / decay := by
  have hd : 0 < pairMode decay θ t := pair_mode_pos hdecay.le hθ t
  have hden : 1 + θ * decay ≠ 0 := by positivity
  have he : pairMode decay θ t * (1 + θ * decay) ≤ 1 := by
    rw [pairMode, div_mul_cancel₀ _ hden]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  apply (le_div_iff₀ hdecay).2
  apply le_of_mul_le_mul_right _ hd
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
  simp only [id_eq, mul_one] at hA hB
  unfold spectralContrast
  convert (hA.const_mul (b / a)).sub hB using 1
  · field_simp [ha.ne', h₁, h₂]
    ring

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
theorem one_mode_fibre {decay θ η t s : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay θ t = pairMode decay η s ↔
      t + populationOffset decay θ = s + populationOffset decay η := by
  have hden : 2*decay ≠ 0 := by positivity
  have heq (v r : ℝ) (hv : 0 < v) :
      Real.log (pairMode decay v r) = -(2*decay) * (r + populationOffset decay v) := by
    rw [log_pair_mode hdecay.le hv, populationOffset]
    field_simp [hden, hdecay.ne']
    ring
  constructor
  · intro h
    have hh := congrArg Real.log h
    rw [heq θ t hθ, heq η s hη] at hh
    exact mul_left_cancel₀ (neg_ne_zero.mpr hden) hh
  · intro h
    have hf : Real.log (pairMode decay θ t) = Real.log (pairMode decay η s) := by
      rw [heq θ t hθ, heq η s hη, h]
    exact Real.log_injOn_pos (pair_mode_pos hdecay.le hθ t) (pair_mode_pos hdecay.le hη s) hf

theorem one_mode_shift {decay θ η t : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η) :
    pairMode decay η (t + populationOffset decay θ - populationOffset decay η) =
      pairMode decay θ t := by
  apply (one_mode_fibre hdecay hη hθ).2
  ring

theorem one_mode_age_differences {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂) : t₁ - t₂ = s₁ - s₂ := by
  have he₁ := (one_mode_fibre hdecay hθ hη).1 h₁
  have he₂ := (one_mode_fibre hdecay hθ hη).1 h₂
  linarith

theorem positive_shift_iff (decay θ η t : ℝ) :
    0 < t + populationOffset decay θ - populationOffset decay η ↔
      populationOffset decay η < t + populationOffset decay θ := by
  constructor <;> intro h <;> linarith

/-- Without a rate normalization, reciprocal time/rate scaling is invisible. -/
theorem rate_scale_invariance {decay θ t c : ℝ} (hc : c ≠ 0) :
    pairMode (c * decay) (θ / c) (t / c) = pairMode decay θ t := by
  unfold pairMode
  have h₁ : -2 * (c * decay) * (t / c) = -2 * decay * t := by field_simp [hc]
  have h₂ : 1 + θ / c * (c * decay) = 1 + θ * decay := by field_simp [hc]
  rw [h₁, h₂]

theorem integrated_pair_exact (S : Matrix κ κ ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    integratedPair S θ t = pairOperator S θ t := by
  apply cfc_congr
  intro z hz
  change pairHistory (-z) θ t = Real.exp (2 * t * z) / (1 - θ * z)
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
  calc
    CFC.log (pairOperator S θ t) = cfc (fun z => Real.log (f z)) S :=
      (cfc_comp' (p := IsSelfAdjoint) Real.log f S hl hf hS).symm
    _ = _ := by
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

omit [DecidableEq κ] in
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
    {θ η t s decay : ℝ} (hdecay : -decay ∈ spectrum ℝ S)
    (he : pairOperator S θ t = pairOperator S η s) :
    pairMode decay θ t = pairMode decay η s := by
  have heq := eqOn_of_cfc_eq_cfc he
    (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _) hS
  have h := heq hdecay
  simpa [pairMode, mul_neg, sub_neg_eq_add, mul_comm, mul_left_comm, mul_assoc] using h

theorem one_rate_operators_iff (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {decay θ η t s : ℝ} (hdecayS : -decay ∈ spectrum ℝ S)
    (hspec : ∀ z ∈ spectrum ℝ S, z = 0 ∨ z = -decay) :
    pairOperator S θ t = pairOperator S η s ↔ pairMode decay θ t = pairMode decay η s := by
  constructor
  · exact operator_modes_equal S hS hdecayS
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

omit [DecidableEq κ] in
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

omit [DecidableEq κ] in
theorem gene_pair_marginal (π : κ → ℝ) (K : Matrix κ κ ℝ)
    (hrow : ∀ i, ∑ j, K i j = 1)
    (hstat : ∀ j, ∑ i, π i * K i j = π j) (i : κ) :
    ∑ j, genePair π K i j = π i := by
  unfold genePair
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact hstat i

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_inverse (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : unsymmetrize π (symmetrize π Q) = Q := by
  ext i j
  dsimp [unsymmetrize, symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne', (Real.sqrt_pos.2 (hπ j)).ne']

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_diagonal (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) (i : κ) : symmetrize π Q i i = Q i i := by
  dsimp [symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne']

omit [DecidableEq κ] in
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
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  simp [Function.comp_def, Matrix.star_apply]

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
    rw [mul_assoc, ← Real.exp_add]
    rw [show -c*x + 2*(t+x)*z = 2*t*z + (-c+2*z)*x by ring, Real.exp_add, ← mul_assoc]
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

omit [DecidableEq κ] in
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
  have hcpos : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  rw [integral_mul_const, integral_const_mul, exponential_tail hcpos]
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

omit [DecidableEq κ] in
theorem mean_add (π f g : κ → ℝ) :
    mean π (fun i => f i + g i) = mean π f + mean π g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

omit [DecidableEq κ] in
theorem mean_const_mul (π f : κ → ℝ) (a : ℝ) :
    mean π (fun i => a * f i) = a * mean π f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem transport_formula (π f : κ → ℝ) (decay t : ℝ) (i : κ) :
    transport π decay t f i =
      mean π f + Real.exp (-decay * t) * (f i - mean π f) := by
  have he : ∀ j, f81Transition π decay t i j * f j =
      π j * f j + Real.exp (-decay * t) * (if j = i then f j else 0) -
        Real.exp (-decay * t) * (π j * f j) := by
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
    (decay t : ℝ) (i : κ) : transport π decay t f i = Real.exp (-decay * t) * f i := by
  rw [transport_formula, hf]
  ring

theorem transport_const_mul (π f : κ → ℝ) (decay t a : ℝ) (i : κ) :
    transport π decay t (fun j => a * f j) i = a * transport π decay t f i := by
  rw [transport_formula, transport_formula, mean_const_mul]
  ring

/-- Literal F81 pruning on a three-tip gene tree; no coalescent moment is assumed. -/
theorem gene_triple_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay T₁ T₂ : ℝ) :
    geneTriple π f decay T₁ T₂ =
      Real.exp (-decay * (T₁ + 2 * T₂)) * mean π (fun i => (f i)^3) := by
  have hsquare : (fun s => (transport π decay T₁ f s)^2) =
      (fun s => (Real.exp (-decay * T₁))^2 * (f s)^2) := by
    funext s
    rw [transport_centered π f hf]
    ring
  have houter : ∀ r,
      transport π decay (T₂ - T₁) (fun s => (transport π decay T₁ f s)^2) r *
        transport π decay T₂ f r =
      ((Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂)) *
        ((mean π (fun s => (f s)^2) * (1 - Real.exp (-decay * (T₂ - T₁)))) * f r +
          Real.exp (-decay * (T₂ - T₁)) * (f r)^3) := by
    intro r
    rw [hsquare, transport_const_mul, transport_formula, transport_centered π f hf]
    ring
  unfold geneTriple
  simp_rw [houter]
  rw [mean_const_mul, mean_add, mean_const_mul, mean_const_mul, hf]
  have he : (Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂) *
      Real.exp (-decay * (T₂ - T₁)) = Real.exp (-decay * (T₁ + 2 * T₂)) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((Real.exp (-decay * T₁))^2 * Real.exp (-decay * T₂) *
        Real.exp (-decay * (T₂ - T₁))) * mean π (fun s => (f s)^3) := by ring
    _ = _ := by rw [he]

theorem early_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    earlyObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * earlyHistory decay θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f decay (t₁ + x) (t₂ + y) =
      (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
        Real.exp (-(2 * decay) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -decay * (t₁ + x + 2 * (t₂ + y)) =
        -decay * (t₁ + 2 * t₂) + -decay * x + -(2 * decay) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₁ + x) (t₂ + y)) =
      (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
        tailTransform (coalescentRate θ) (2 * decay) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
            Real.exp (-(2 * decay) * y))) =
        (fun y => (m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * decay) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold earlyObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((m * Real.exp (-decay * (t₁ + 2 * t₂)) * Real.exp (-decay * x)) *
          tailTransform (coalescentRate θ) (2 * decay))) =
      (fun x => (m * Real.exp (-decay * (t₁ + 2 * t₂)) *
        tailTransform (coalescentRate θ) (2 * decay)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) * Real.exp (-decay * x))) := by
    funext x
    ring
  rw [he, intervalIntegral.integral_const_mul]
  dsimp [m, earlyHistory, finiteTransform]
  ring

theorem late_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    (decay θ t₁ t₂ : ℝ) :
    lateObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * lateHistory decay θ t₁ t₂ := by
  let m := mean π (fun i => (f i)^3)
  have hg : ∀ x y : ℝ, geneTriple π f decay (t₂ + x) (t₂ + x + y) =
      (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
        Real.exp (-(2 * decay) * y) := by
    intro x y
    rw [gene_triple_exact π f hf,
      show -decay * (t₂ + x + 2 * (t₂ + x + y)) =
        -3 * decay * t₂ + -(3 * decay) * x + -(2 * decay) * y by ring,
      Real.exp_add, Real.exp_add]
    dsimp [m]
    ring
  have hi : ∀ x : ℝ,
      (∫ y : ℝ in Ioi 0,
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          geneTriple π f decay (t₂ + x) (t₂ + x + y)) =
      (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
        tailTransform (coalescentRate θ) (2 * decay) := by
    intro x
    simp_rw [hg]
    have he : (fun y : ℝ =>
        coalescentRate θ * Real.exp (-coalescentRate θ * y) *
          ((m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
            Real.exp (-(2 * decay) * y))) =
        (fun y => (m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
          (coalescentRate θ * Real.exp (-coalescentRate θ * y) *
            Real.exp (-(2 * decay) * y))) := by funext y; ring
    rw [he, integral_const_mul]
    rfl
  unfold lateObservation
  simp_rw [hi]
  have he : (fun x : ℝ =>
      (3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
        ((m * Real.exp (-3 * decay * t₂) * Real.exp (-(3 * decay) * x)) *
          tailTransform (coalescentRate θ) (2 * decay))) =
      (fun x => (m * Real.exp (-3 * decay * t₂) *
        tailTransform (coalescentRate θ) (2 * decay)) *
        ((3 * coalescentRate θ) * Real.exp (-(3 * coalescentRate θ) * x) *
          Real.exp (-(3 * decay) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  dsimp [m, lateHistory, tailTransform]
  ring

/-- The exact population triple moment is proved from the two nested history integrals. -/
theorem triple_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ =
      mean π (fun i => (f i)^3) * tripleMode decay θ t₁ t₂ := by
  rw [tripleObservation, early_observation_exact π f hf, late_observation_exact π f hf,
    ← mul_add, ← tripleHistory, triple_history_exact hdecay hθ]

theorem indicator_mean (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (indicatorContrast π i) = 0 := by
  unfold mean indicatorContrast
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ← Finset.sum_mul, hπ, one_mul, sub_self]

theorem indicator_second (π : κ → ℝ) (hπ : ∑ i, π i = 1) (i : κ) :
    mean π (fun j => (indicatorContrast π i j)^2) = π i * (1 - π i) := by
  have he : ∀ j, π j * (indicatorContrast π i j)^2 =
      (if j = i then π j * (1 - 2 * π i) else 0) + π j * (π i)^2 := by
    intro j
    by_cases hj : j = i <;> simp [indicatorContrast, hj]
    ring
  unfold mean
  simp_rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hπ, one_mul]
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
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hπ, one_mul]
  ring

/-- At least three positive-frequency states guarantee a nonzero third contrast. -/
theorem exists_third_contrast (π : κ → ℝ) (hπ : ∑ i, π i = 1)
    (hpos : ∀ i, 0 < π i) (hcard : 3 ≤ Fintype.card κ) :
    ∃ i, mean π (indicatorContrast π i) = 0 ∧
      0 < mean π (fun j => (indicatorContrast π i j)^2) ∧
      0 < mean π (fun j => (indicatorContrast π i j)^3) := by
  have hex : ∃ i, π i < 1 / 2 := by
    by_contra hn
    push Not at hn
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
  ring

theorem pair_observation_exact (π f : κ → ℝ) (hf : mean π f = 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t =
      mean π (fun i => (f i)^2) * pairMode decay θ t := by
  have hg : ∀ x : ℝ, mean π (fun r => (transport π decay (t + x) f r)^2) =
      (Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
        Real.exp (-(2 * decay) * x) := by
    intro x
    simp_rw [transport_centered π f hf, mul_pow]
    rw [mean_const_mul, pow_two, ← Real.exp_add,
      show -decay * (t + x) + -decay * (t + x) = -2 * decay * t + -(2 * decay) * x by ring,
      Real.exp_add]
    ring
  unfold pairObservation
  simp_rw [hg]
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        ((Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
          Real.exp (-(2 * decay) * x))) =
      (fun x => (Real.exp (-2 * decay * t) * mean π (fun i => (f i)^2)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * decay) * x))) := by funext x; ring
  rw [he, integral_const_mul]
  calc
    _ = mean π (fun i => (f i)^2) * pairHistory decay θ t := by
      dsimp [pairHistory, tailTransform]
      ring
    _ = _ := by rw [pair_history_exact hdecay hθ]

theorem normalized_pair_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^2) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t : ℝ) :
    pairObservation π f decay θ t / mean π (fun i => (f i)^2) = pairMode decay θ t := by
  rw [pair_observation_exact π f hf hdecay hθ]
  field_simp [hm]

theorem normalized_triple_observation (π f : κ → ℝ) (hf : mean π f = 0)
    (hm : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleObservation π f decay θ t₁ t₂ / mean π (fun i => (f i)^3) =
      tripleMode decay θ t₁ t₂ := by
  rw [triple_observation_exact π f hf hdecay hθ]
  field_simp [hm]

theorem triple_mode_pos {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    0 < tripleMode decay θ t₁ t₂ := by
  unfold tripleMode
  exact div_pos (Real.exp_pos _) (by positivity)

theorem f81_observable_ratio {decay θ : ℝ} (hdecay : 0 ≤ decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂) =
      f81Ratio (θ * decay) := by
  have hd : 1 + θ * decay ≠ 0 := by positivity
  have hh : 1 + θ * decay / 2 ≠ 0 := by positivity
  have he : Real.exp (-2 * decay * t₁) * (Real.exp (-2 * decay * t₂))^2 =
      (Real.exp (-decay * (t₁ + 2 * t₂)))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hfactor (u v w d h : ℝ) (hw : w ≠ 0) (hd : d ≠ 0) (hh : h ≠ 0) :
      ((u / d) * (v / d)^2) / (w / (h * d))^2 =
        (u * v^2 / w^2) * (h^2 / d) := by
    field_simp [hw, hd, hh]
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

theorem f81_recover_population {decay θ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (t₁ t₂ : ℝ) :
    recoverScaledPopulation
      (tripleRatio (pairMode decay θ t₁) (pairMode decay θ t₂) (tripleMode decay θ t₁ t₂)) / decay = θ := by
  rw [f81_observable_ratio hdecay.le hθ, f81_population_inverse (by positivity)]
  field_simp [hdecay.ne']

/-- This includes t₁ = t₂, the zero-internal-edge/star boundary. -/
theorem f81_parameters_identified {decay θ η t₁ t₂ s₁ s₂ : ℝ}
    (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairMode decay θ t₁ = pairMode decay η s₁)
    (h₂ : pairMode decay θ t₂ = pairMode decay η s₂)
    (h₃ : tripleMode decay θ t₁ t₂ = tripleMode decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  have hp : θ = η := by
    rw [← f81_recover_population hdecay hθ t₁ t₂,
      ← f81_recover_population hdecay hη s₁ s₂, h₁, h₂, h₃]
  refine ⟨hp, ?_, ?_⟩
  · subst η
    have he := congrArg (recoverTime decay θ) h₁
    simpa only [recover_time hdecay hθ] using he
  · subst η
    have he := congrArg (recoverTime decay θ) h₂
    simpa only [recover_time hdecay hθ] using he

theorem f81_data_identified (π f : κ → ℝ) (hf : mean π f = 0)
    (hm₂ : mean π (fun i => (f i)^2) ≠ 0)
    (hm₃ : mean π (fun i => (f i)^3) ≠ 0)
    {decay θ η t₁ t₂ s₁ s₂ : ℝ} (hdecay : 0 < decay) (hθ : 0 < θ) (hη : 0 < η)
    (h₁ : pairObservation π f decay θ t₁ = pairObservation π f decay η s₁)
    (h₂ : pairObservation π f decay θ t₂ = pairObservation π f decay η s₂)
    (h₃ : tripleObservation π f decay θ t₁ t₂ = tripleObservation π f decay η s₁ s₂) :
    θ = η ∧ t₁ = s₁ ∧ t₂ = s₂ := by
  apply f81_parameters_identified hdecay hθ hη
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₁
    simpa only [normalized_pair_observation π f hf hm₂ hdecay.le hθ,
      normalized_pair_observation π f hf hm₂ hdecay.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^2)) h₂
    simpa only [normalized_pair_observation π f hf hm₂ hdecay.le hθ,
      normalized_pair_observation π f hf hm₂ hdecay.le hη] using he
  · have he := congrArg (fun x : ℝ => x / mean π (fun i => (f i)^3)) h₃
    simpa only [normalized_triple_observation π f hf hm₃ hdecay.le hθ,
      normalized_triple_observation π f hf hm₃ hdecay.le hη] using he

theorem one_rate_spectral_sum (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (i j : κ) :
    (∑ k, U i k * (if k = k₀ then 0 else -decay) * U j k) =
      decay * (U i k₀ * U j k₀ - (if i = j then 1 else 0)) := by
  have he : ∀ k, U i k * (if k = k₀ then 0 else -decay) * U j k =
      -decay * (U i k * U j k) + (if k = k₀ then decay * U i k * U j k else 0) := by
    intro k
    by_cases hk : k = k₀ <;> simp [hk] <;> ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [horth]
  by_cases hij : i=j <;> simp [hij] <;> ring

/-- An irreducible reversible generator with only one nonzero rate is exactly F81.
Here the standard spectral theorem supplies its orthogonal eigenbasis and stationary zero mode. -/
theorem one_rate_generator (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (U : Matrix κ κ ℝ) (k₀ : κ) (decay : ℝ)
    (horth : ∀ i j, ∑ k, U i k * U j k = if i = j then 1 else 0)
    (hzero : ∀ i, U i k₀ = Real.sqrt (π i)) (i j : κ) :
    unsymmetrize π
      (fun a b => ∑ k, U a k * (if k = k₀ then 0 else -decay) * U b k) i j =
      decay * (π j - if i = j then 1 else 0) := by
  dsimp [unsymmetrize]
  rw [one_rate_spectral_sum U k₀ decay horth, hzero, hzero]
  have hi := (Real.sqrt_pos.2 (hπ i)).ne'
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [← pow_two, Real.sq_sqrt (hπ i).le]
    field_simp [hi]
  · simp only [hij, ite_false, sub_zero]
    calc
      _ = decay * (Real.sqrt (π j))^2 := by field_simp [hi]
      _ = _ := by rw [Real.sq_sqrt (hπ j).le]

theorem normalized_f81_rate (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ) :
    weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) =
      decay * (1 - ∑ i, (π i)^2) := by
  unfold weightedRate
  simp only [ite_true]
  have he : ∀ i, π i * (decay * (π i - 1)) = decay * (π i)^2 - decay * π i := by
    intro i
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ]
  ring

theorem f81_rate_from_normalization (π : κ → ℝ) (hπ : ∑ i, π i = 1) (decay : ℝ)
    (hn : weightedRate π (fun i j => decay * (π j - if i = j then 1 else 0)) = 1) :
    decay = 1 / (1 - ∑ i, (π i)^2) := by
  rw [normalized_f81_rate π hπ] at hn
  have hd : 1 - ∑ i, (π i)^2 ≠ 0 := by intro hz; rw [hz, mul_zero] at hn; norm_num at hn
  exact (eq_div_iff hd).2 hn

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
  have h : (fun x : ℝ => 3 * c * Real.exp (-(3 * c) * x) * Real.exp (-c * (s - x))) =
      fun x => 3 * c * Real.exp (-c * s) * Real.exp (-(2 * c) * x) := by
    funext x
    rw [mul_assoc, mul_assoc (3 * c) (Real.exp (-c * s)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have he (n : ℕ) : Real.exp (-(n * c) * s) = Real.exp (-c * s) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have h₂ := he 2
  have h₃ := he 3
  norm_num only [Nat.cast_ofNat] at h₂ h₃
  unfold threeSurvival
  rw [h, intervalIntegral.integral_const_mul, exponential_finite (show 0 < 2 * c by positivity),
    h₂, h₃]
  field_simp
  ring

theorem unfinished_exact {c : ℝ} (hc : 0 < c) (b s : ℝ) :
    unfinished c b s = Real.exp (-c * s) +
      Real.exp (-c * b) * Real.exp (-c * s) * (1 - Real.exp (-c * s) ^ 2) / 2 := by
  rw [unfinished, three_survival_exact hc]
  ring

theorem unfinished_bounds {c b s : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hs : 0 < s) :
    0 < Real.exp (-c * s) ∧ Real.exp (-c * s) ≤ unfinished c b s ∧
    unfinished c b s ≤ 3 * Real.exp (-c * s) / 2 ∧ unfinished c b s < 1 := by
  have hu := Real.exp_pos (-c * s)
  have hv : Real.exp (-c * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hz : Real.exp (-c * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [unfinished_exact hc]
  set u := Real.exp (-c * s)
  set z := Real.exp (-c * b)
  have h : 0 ≤ 1 - u ^ 2 := by nlinarith
  have m : z * u * (1 - u ^ 2) ≤ u * (1 - u ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hu.le hz) h
  refine ⟨hu, le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · nlinarith [show 0 ≤ u ^ 3 by positivity]
  · nlinarith [show 0 < (1 - u) ^ 2 * (2 + u) by
      have : 0 < 1 - u := by linarith
      positivity]

theorem unfinished_error {δ r r' : ℝ} (hδ : 0 ≤ δ) (p : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) :
    |(1 - δ) * p + δ * r - ((1 - δ) * p + δ * r')| ≤ δ := by
  rw [show (1 - δ) * p + δ * r - ((1 - δ) * p + δ * r') = δ * (r - r') by ring,
    abs_mul, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ (abs_le.mpr ⟨by linarith [hr.1, hr'.2],
    by linarith [hr.2, hr'.1]⟩)

theorem separated_after_truncation {x y x' y' δ ε : ℝ} (hx : |x - x'| ≤ δ)
    (hy : |y - y'| ≤ ε) (hgap : δ + ε < |x - y|) : x' ≠ y' := by
  intro h
  subst y'
  have := abs_sub_le x x' y
  rw [abs_sub_comm x' y] at this
  linarith

end ReversibleTimesChallenge
