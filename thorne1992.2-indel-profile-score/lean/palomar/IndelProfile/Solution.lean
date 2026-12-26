import Mathlib

noncomputable section

namespace IndelProfileChallenge
open Filter Set
open scoped Topology

/-- The signed diagonal coefficient without the substitution contrast. -/
def diagonal (rho b : ℝ) : ℝ := rho - (rho + 1) * b

/-- Exact finite word recurrence, with an arbitrary fixed contrast matrix. -/
def kernel {α : Type*} (b a c : ℝ) (R : α → α → ℝ) : List α → List α → ℝ
  | [], [] => 1
  | x :: xs, [] => b * kernel b a c R xs []
  | [], y :: ys => b * kernel b a c R [] ys
  | x :: xs, y :: ys =>
      b * kernel b a c R xs (y :: ys) +
      b * kernel b a c R (x :: xs) ys +
      (a + c * R x y) * kernel b a c R xs ys
termination_by xs ys => xs.length + ys.length

/-- Joint likelihood divided by the positive product of observed base frequencies. -/
def likelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * kernel b (diagonal rho b) c R x y

/-- exp(-(mu-lambda)t), expressed in rho=lambda/mu and b=lambda*beta(t). -/
def decay (rho b : ℝ) : ℝ := (rho - b) / (rho * (1 - b))

/-- Survival probability of the original mortal link. -/
def survival (rho b : ℝ) : ℝ :=
  Real.exp (Real.log (decay rho b) / (1 - rho))

/-- The scalar c equals this quantity times the free substitution-mixture parameter. -/
def contrastCap (rho b : ℝ) : ℝ := rho * survival rho b * (1 - b)

def Admissible (rho b c : ℝ) : Prop :=
  0 < rho ∧ rho < 1 ∧ 0 < b ∧ b < rho ∧ 0 < c ∧ c < contrastCap rho b

abbrev Parameter := ℝ × ℝ × ℝ

def feasible : Set Parameter := {v | Admissible v.1 v.2.1 v.2.2}

def pointLikelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (v : Parameter) : ℝ := likelihood R x y v.1 v.2.1 v.2.2

/-- Exact scaling curve; its domain contains a neighborhood of 1 at an interior point. -/
def scaledRho (rho b s : ℝ) : ℝ :=
  (s ^ 2 * diagonal rho b + s * b) / (1 - s * b)

def scalePoint (rho b c s : ℝ) : Parameter :=
  (scaledRho rho b s, s * b, s ^ 2 * c)

/-- Polynomial likelihood on the scaling curve, including its normalization. -/
def scalePolynomial (N : ℕ) (rho b H s : ℝ) : ℝ :=
  H * s ^ N * (1 - 2 * b * s - diagonal rho b * s ^ 2)

/-- The source's TKF91 insertion/deletion-ratio rule for total length N. -/
def calibratedRatio (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 2)

/-- One original residue, k+1 descendant residues; C is the total substitution contrast. -/
def oneRow (k : ℕ) (rho b p C : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b))

/-- Sum over the extinct, surviving, and deleted-nonempty mortal-link cases. -/
def lineageSum (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (1 - rho) * rho *
    ((1 - b) * b ^ (k + 2) / rho +
      (1 - b) ^ 2 * b ^ k *
        (((k : ℝ) + 1) * (1 - p - b / rho) + p * ∑ j, ratios j))

def totalContrast (k : ℕ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (∑ j, ratios j) - ((k : ℝ) + 1)

/-- Direction drho=1, db=v which eliminates all length-only first variation at rho=N/(N+2). -/
def correctionB (rho b : ℝ) : ℝ :=
  b * (1 - b) / (2 * rho - (rho + 1) * b)

/-- Classical logarithmic-mean remainder; negative for 0<u<1. -/
def logRemainder (u : ℝ) : ℝ := Real.log u + 2 * (1 - u) / (1 + u)

/-- Logarithmic derivative of survival along drho=1, db=v. -/
def survivalScore (rho b v : ℝ) : ℝ :=
  Real.log (decay rho b) / (1 - rho) ^ 2 +
    ((1 - v) / (rho - b) - 1 / rho + v / (1 - b)) / (1 - rho)

/-- Literal product-rule first variation of oneRow along (1,v,p*S). -/
def oneRowScore (k : ℕ) (rho b p C v S : ℝ) : ℝ :=
  (-(1 - b) * b ^ k - (1 - rho) * v * b ^ k +
      (1 - rho) * (1 - b) * (k : ℝ) * b ^ k * v / b) *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b)) +
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * (1 - b) - ((k : ℝ) + 1) * rho * v -
      ((k : ℝ) + 1) * v + 2 * ((k : ℝ) + 2) * b * v +
      C * (p * (1 - b) + rho * p * S * (1 - b) - rho * p * v))

/-- Pooled empirical frequency of the one-residue row's letter. -/
def pooledFrequency (m h : ℝ) : ℝ := (h + 1) / (m + 1)

def empiricalContrast (m h e : ℝ) : ℝ :=
  e * (h / pooledFrequency m h - m)

/-- The physical two-coordinate indel domain when substitution is held fixed. -/
def indelDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < z.1}

def conditionalLikelihood (k : ℕ) (C : ℝ) (z : ℝ × ℝ) : ℝ :=
  oneRow k z.1 z.2 (survival z.1 z.2) C

def conditionalCurve (rho b z : ℝ) : ℝ × ℝ :=
  (rho + z, b + correctionB rho b * z)

open Filter Set
open scoped Topology

/-- The recurrence has weighted degree |x|+|y|: gaps have degree one, pairs degree two. -/
theorem kernel_homogeneous {α : Type*} (R : α → α → ℝ) (x y : List α)
    (b a c s : ℝ) :
    kernel (s * b) (s ^ 2 * a) (s ^ 2 * c) R x y =
      s ^ (x.length + y.length) * kernel b a c R x y := by
  induction x generalizing y with
  | nil =>
      induction y with
      | nil => simp [kernel]
      | cons y ys ih =>
          simp only [kernel, List.length_nil, List.length_cons, zero_add] at *
          rw [ih, pow_succ]
          ring
  | cons x xs ihx =>
      induction y with
      | nil =>
          simp only [kernel, List.length_nil, List.length_cons, add_zero]
          rw [ihx [], pow_succ]
          ring
      | cons y ys ihy =>
          simp only [kernel, List.length_cons]
          rw [ihx (y :: ys), ihy, ihx ys]
          simp only [List.length_cons]
          rw [show xs.length + (ys.length + 1) = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + ys.length = xs.length + ys.length + 1 by omega,
            show xs.length + 1 + (ys.length + 1) = xs.length + ys.length + 2 by omega]
          simp only [pow_succ]
          ring

theorem scaled_diagonal (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    diagonal (scaledRho rho b s) (s * b) = s ^ 2 * diagonal rho b := by
  dsimp [diagonal, scaledRho]
  field_simp
  ring

theorem scaled_normalizer (rho b s : ℝ) (h : 1 - s * b ≠ 0) :
    (1 - scaledRho rho b s) * (1 - s * b) =
      1 - 2 * b * s - diagonal rho b * s ^ 2 := by
  dsimp [scaledRho]
  field_simp
  ring

theorem scalePoint_one (rho b c : ℝ) (h : b ≠ 1) :
    scalePoint rho b c 1 = (rho, b, c) := by
  have hd : 1 - b ≠ 0 := sub_ne_zero.mpr h.symm
  have hr : scaledRho rho b 1 = rho := by
    dsimp [scaledRho, diagonal]
    field_simp
    ring
  simp [scalePoint, hr]

/-- Exact finite change in the joint likelihood along the explicit curve. -/
theorem likelihood_scale {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c s : ℝ) (h : 1 - s * b ≠ 0) :
    pointLikelihood R x y (scalePoint rho b c s) =
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) s := by
  dsimp [pointLikelihood, scalePoint, likelihood]
  rw [scaled_diagonal rho b s h, kernel_homogeneous R x y b (diagonal rho b) c s]
  rw [← mul_assoc, scaled_normalizer rho b s h]
  dsimp [scalePolynomial]
  ring

/-- Derivative of the scaling likelihood, with no inference from numerical optimization. -/
theorem scalePolynomial_derivative (N : ℕ) (rho b H : ℝ) :
    HasDerivAt (scalePolynomial N rho b H)
      (H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho)) 1 := by
  have hs := hasDerivAt_id (1 : ℝ)
  have hp := hs.pow N
  have hq := ((hasDerivAt_const (1 : ℝ) 1).sub
    (hs.const_mul (2 * b))).sub ((hs.pow 2).const_mul (diagonal rho b))
  convert (hp.const_mul H).mul hq using 1 <;>
    simp [scalePolynomial, diagonal] <;> ring

/-- Exact scalar stationarity criterion; H can be any nonzero word likelihood factor. -/
theorem scale_stationary_iff (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0) :
    H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho) = 0 ↔
      rho = calibratedRatio N := by
  have hb' : 1 - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hN : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [mul_eq_zero, mul_eq_zero]
  simp only [hH, hb', or_self, false_or]
  dsimp [calibratedRatio]
  constructor
  · intro h
    apply (eq_div_iff hN).2
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

/-- A local maximum along the feasible scale direction must satisfy the source's ratio rule. -/
theorem scale_local_max_ratio (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0)
    (hm : IsLocalMax (scalePolynomial N rho b H) 1) :
    rho = calibratedRatio N :=
  (scale_stationary_iff N rho b H hb hH).mp
    (hm.hasDerivAt_eq_zero (scalePolynomial_derivative N rho b H))


open Filter Set
open scoped Topology

/-- Every finite positive TKF91 indel-time point corresponds to 0<u<1. -/
theorem decay_bounds {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < decay rho b ∧ decay rho b < 1 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hd : 0 < rho * (1 - b) := mul_pos hr (sub_pos.mpr hb1)
  constructor
  · exact div_pos (sub_pos.mpr hbr) hd
  · apply (div_lt_one hd).2
    nlinarith [mul_pos hb (sub_pos.mpr hr1)]

theorem survival_pos (rho b : ℝ) : 0 < survival rho b := Real.exp_pos _

theorem contrastCap_pos {rho b : ℝ} (hr : 0 < rho) (hb1 : b < 1) :
    0 < contrastCap rho b :=
  mul_pos (mul_pos hr (survival_pos rho b)) (sub_pos.mpr hb1)

/-- Inverse physical indel time: mu*t=-log(u)/(1-rho)>0. -/
theorem physical_time_pos {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < -Real.log (decay rho b) / (1 - rho) := by
  obtain ⟨hu0, hu1⟩ := decay_bounds hr hr1 hb hbr
  exact div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) (sub_pos.mpr hr1)

/-- The scaling point is continuous at the original parameter. -/
theorem scalePoint_continuous {rho b c : ℝ} (hb1 : b < 1) :
    ContinuousAt (scalePoint rho b c) 1 := by
  have hd : 1 - (1 : ℝ) * b ≠ 0 := by linarith
  dsimp [scalePoint, scaledRho]
  fun_prop

/-- Physical interior inequalities persist along the exact scaling curve. -/
theorem scalePoint_eventually_feasible {rho b c : ℝ}
    (h : Admissible rho b c) :
    ∀ᶠ s in 𝓝 (1 : ℝ), scalePoint rho b c s ∈ feasible := by
  rcases h with ⟨hr0, hr1, hb0, hbr, hc0, hcc⟩
  have hb1 : b < 1 := hbr.trans hr1
  have hne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hne
  have ht := scalePoint_continuous (rho := rho) (b := b) (c := c) hb1
  have hr : ContinuousAt (fun s => (scalePoint rho b c s).1) 1 := ht.fst
  have hb : ContinuousAt (fun s => (scalePoint rho b c s).2.1) 1 := ht.snd.fst
  have hc : ContinuousAt (fun s => (scalePoint rho b c s).2.2) 1 := ht.snd.snd
  have hu0 : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hden : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hu : ContinuousAt
      (fun s => decay (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [decay]
    exact (hr.sub hb).div (hr.mul (continuousAt_const.sub hb))
      (by simpa only [hval] using hden)
  have hp : ContinuousAt
      (fun s => survival (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 := by
    dsimp [survival]
    apply ContinuousAt.exp
    exact (hu.log (by simpa only [hval] using ne_of_gt hu0)).div
      (continuousAt_const.sub hr) (by simpa only [hval] using (show 1 - rho ≠ 0 by linarith))
  have hcap : ContinuousAt
      (fun s => contrastCap (scalePoint rho b c s).1 (scalePoint rho b c s).2.1) 1 :=
    (hr.mul hp).mul (continuousAt_const.sub hb)
  have h1 := continuousAt_const.eventually_lt hr (by simpa only [hval] using hr0)
  have h2 := hr.eventually_lt continuousAt_const (by simpa only [hval] using hr1)
  have h3 := continuousAt_const.eventually_lt hb (by simpa only [hval] using hb0)
  have h4 := hb.eventually_lt hr (by simpa only [hval] using hbr)
  have h5 := continuousAt_const.eventually_lt hc (by simpa only [hval] using hc0)
  have h6 := hc.eventually_lt hcap (by simpa only [hval] using hcc)
  filter_upwards [h1, h2, h3, h4, h5, h6] with s h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The all-length interior theorem: the common length rule is forced at every
positive-likelihood local maximum with a free interior substitution contrast. -/
theorem interior_local_max_ratio {α : Type*} (R : α → α → ℝ) (x y : List α)
    {rho b c : ℝ} (h : Admissible rho b c)
    (hL : likelihood R x y rho b c ≠ 0)
    (hm : IsLocalMaxOn (pointLikelihood R x y) feasible (rho, b, c)) :
    rho = calibratedRatio (x.length + y.length) := by
  have hb1 : b < 1 := h.2.2.2.1.trans h.2.1
  have hbne : b ≠ 1 := ne_of_lt hb1
  have hval := scalePoint_one rho b c hbne
  have hH : kernel b (diagonal rho b) c R x y ≠ 0 := by
    intro hz
    apply hL
    simp [likelihood, hz]
  have ht : Tendsto (scalePoint rho b c) (𝓝 (1 : ℝ))
      (𝓝[feasible] (rho, b, c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [hval] using (scalePoint_continuous (rho := rho) (b := b) (c := c) hb1)
    · exact scalePoint_eventually_feasible h
  have hmc : IsLocalMax (fun s => pointLikelihood R x y (scalePoint rho b c s)) 1 := by
    change IsMaxFilter _ (𝓝 (1 : ℝ)) 1
    have hm' : IsMaxFilter (pointLikelihood R x y) (𝓝[feasible] (scalePoint rho b c 1))
        (scalePoint rho b c 1) := by simpa only [hval] using hm
    exact hm'.comp_of_tendsto (by simpa only [hval] using ht)
  have hden : ∀ᶠ s in 𝓝 (1 : ℝ), 1 - s * b ≠ 0 := by
    have ht' : ContinuousAt (fun s : ℝ => 1 - s * b) 1 := by fun_prop
    exact ht'.eventually_ne (by simpa using (show 1 - b ≠ 0 by linarith))
  have heq : (fun s => pointLikelihood R x y (scalePoint rho b c s)) =ᶠ[𝓝 (1 : ℝ)]
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) := by
    filter_upwards [hden] with s hs
    exact likelihood_scale R x y rho b c s hs
  apply scale_local_max_ratio (x.length + y.length) rho b _ hbne hH
  exact heq.isLocalMax_iff.mp hmc


open Filter Set
open scoped Topology

/-- The explicit positive lineage marginal reduces to the closed one-row likelihood. -/
theorem lineageSum_eq_oneRow (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ)
    (hr : rho ≠ 0) :
    lineageSum k rho b p ratios = oneRow k rho b p (totalContrast k ratios) := by
  dsimp [lineageSum, oneRow, totalContrast]
  rw [pow_add]
  field_simp
  ring

/-- The sole transcendental sign in the correction is a classical strict logarithmic inequality. -/
theorem logRemainder_derivative {u : ℝ} (hu : 0 < u) :
    HasDerivAt logRemainder ((1 - u) ^ 2 / (u * (1 + u) ^ 2)) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu1 : 1 + u ≠ 0 := by linarith
  have hi := hasDerivAt_id u
  convert (Real.hasDerivAt_log hu0).add
    (((hi.const_sub 1).const_mul 2).div (hi.const_add 1) hu1) using 1 <;>
    simp [logRemainder] <;> field_simp <;> ring

theorem logRemainder_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logRemainder u < 0 := by
  have hm : StrictMonoOn logRemainder (Icc u 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc u 1)
    · intro x hx
      exact (logRemainder_derivative (hu0.trans_le hx.1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hu0.trans hx.1
      rw [(logRemainder_derivative hx0).deriv]
      exact div_pos (sq_pos_of_ne_zero (by linarith))
        (mul_pos hx0 (sq_pos_of_ne_zero (by linarith)))
  have hh := hm (show u ∈ Icc u 1 from ⟨le_rfl, hu1.le⟩)
    (show (1 : ℝ) ∈ Icc u 1 from ⟨hu1.le, le_rfl⟩) hu1
  simpa [logRemainder] using hh

/-- The exact survival derivative when the indel coordinates change with velocity (1,v). -/
theorem survival_direction_derivative {rho b : ℝ} (hr0 : 0 < rho) (hr1 : rho < 1)
    (hb0 : 0 < b) (hbr : b < rho) (v : ℝ) :
    HasDerivAt (fun z => survival (rho + z) (b + v * z))
      (survival rho b * survivalScore rho b v) 0 := by
  have hb1 : b < 1 := hbr.trans hr1
  have hdn : rho * (1 - b) ≠ 0 := mul_ne_zero (ne_of_gt hr0) (by linarith)
  have hru : rho - b ≠ 0 := by linarith
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : 1 - b ≠ 0 := by linarith
  have hr1n : 1 - rho ≠ 0 := by linarith
  have hu0 : decay rho b ≠ 0 := ne_of_gt (decay_bounds hr0 hr1 hb0 hbr).1
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hU := (hR.sub hB).div (hR.mul (hB.const_sub 1)) (by simpa using hdn)
  have hLog := hU.log (by simpa [decay] using hu0)
  have hQuot := hLog.div (hR.const_sub 1) (by simpa using hr1n)
  convert hQuot.exp using 1 <;>
    simp [survival, survivalScore, decay] <;>
    field_simp <;> ring

/-- A reusable product-rule bridge, with the exact likelihood rather than an abstract score. -/
theorem oneRow_direction_derivative (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) (C v : ℝ) :
    HasDerivAt
      (fun z => oneRow k (rho + z) (b + v * z)
        (survival (rho + z) (b + v * z)) C)
      (oneRowScore k rho b (survival rho b) C v (survivalScore rho b v)) 0 := by
  have hR : HasDerivAt (fun z : ℝ => rho + z) 1 0 := (hasDerivAt_id 0).const_add rho
  have hB : HasDerivAt (fun z : ℝ => b + v * z) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v).const_add b
  have hP := survival_direction_derivative hr0 hr1 hb0 hbr v
  have hPow : HasDerivAt (fun z : ℝ => (b + v * z) ^ k)
      ((k : ℝ) * b ^ k * v / b) 0 := by
    cases k with
    | zero => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | succ k =>
        convert hB.pow (k + 1) using 1 <;> simp [pow_succ] <;>
          field_simp <;> ring
  have hOut := ((hR.const_sub 1).mul (hB.const_sub 1)).mul hPow
  have hIn := (((hR.mul (hB.const_sub 1)).const_mul ((k : ℝ) + 1)).sub
    (hB.const_mul ((k : ℝ) + 1))).add ((hB.pow 2).const_mul ((k : ℝ) + 2))
  have hExtra := (((hR.mul hP).mul (hB.const_sub 1)).const_mul C)
  convert hOut.mul (hIn.add hExtra) using 1 <;>
    simp [oneRow, oneRowScore] <;> ring

/-- Exact correction identity at the historical plug-in ratio. -/
theorem oneRow_score_identity (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (p C : ℝ) :
    oneRowScore k rho b p C (correctionB rho b)
        (survivalScore rho b (correctionB rho b)) =
      C * (rho * p * (1 - b) ^ 2 * b ^ k / (1 - rho)) *
        logRemainder (decay rho b) := by
  have hb1 : b < 1 := hbr.trans hr1
  have hD : 0 < 2 * rho - (rho + 1) * b := by
    nlinarith [mul_pos hr0 (sub_pos.mpr hb1)]
  have hrn : rho ≠ 0 := ne_of_gt hr0
  have hbn : b ≠ 0 := ne_of_gt hb0
  have h1b : 1 - b ≠ 0 := by linarith
  have h1r : 1 - rho ≠ 0 := by linarith
  have hrb : rho - b ≠ 0 := by linarith
  have hDn : 2 * rho - (rho + 1) * b ≠ 0 := ne_of_gt hD
  have hu : 0 < decay rho b := (decay_bounds hr0 hr1 hb0 hbr).1
  have hu1 : 1 + decay rho b ≠ 0 := by linarith
  have hk : (k : ℝ) + 4 ≠ 0 := by positivity
  subst rho
  norm_num only [calibratedRatio, Nat.cast_add, Nat.cast_ofNat] at *
  dsimp [oneRowScore, correctionB, survivalScore, logRemainder, decay]
  field_simp
  ring

/-- For every nonzero substitution contrast, the plug-in point has a nonzero
conditional likelihood score in a feasible indel direction. -/
theorem oneRow_score_ne_zero (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    oneRowScore k rho b (survival rho b) C (correctionB rho b)
      (survivalScore rho b (correctionB rho b)) ≠ 0 := by
  rw [oneRow_score_identity k hr0 hr1 hb0 hbr hcal]
  have hpos : 0 < rho * survival rho b * (1 - b) ^ 2 * b ^ k / (1 - rho) := by
    have hb1 := hbr.trans hr1
    have hp := survival_pos rho b
    positivity
  have hg : logRemainder (decay rho b) < 0 :=
    logRemainder_neg (decay_bounds hr0 hr1 hb0 hbr).1 (decay_bounds hr0 hr1 hb0 hbr).2
  exact mul_ne_zero (mul_ne_zero hC (ne_of_gt hpos)) (ne_of_lt hg)

/-- The full one-row likelihood cannot have a local maximum at a finite plug-in
fit while a nonzero substitution contrast is held fixed. -/
theorem oneRow_not_local_max (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMax
      (fun z => oneRow k (rho + z) (b + correctionB rho b * z)
        (survival (rho + z) (b + correctionB rho b * z)) C) 0 := by
  intro hm
  exact oneRow_score_ne_zero k hr0 hr1 hb0 hbr hcal hC
    (hm.hasDerivAt_eq_zero
      (oneRow_direction_derivative k hr0 hr1 hb0 hbr C (correctionB rho b)))

/-- The conditional correction curve stays in the actual physical indel domain locally. -/
theorem conditionalCurve_eventually_physical {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) :
    ∀ᶠ z in 𝓝 (0 : ℝ), conditionalCurve rho b z ∈ indelDomain := by
  have hR : ContinuousAt (fun z : ℝ => rho + z) 0 := by fun_prop
  have hB : ContinuousAt (fun z : ℝ => b + correctionB rho b * z) 0 := by fun_prop
  have h1 := continuousAt_const.eventually_lt hR (by simpa using hr0)
  have h2 := hR.eventually_lt continuousAt_const (by simpa using hr1)
  have h3 := continuousAt_const.eventually_lt hB (by simpa using hb0)
  have h4 := hB.eventually_lt hR (by simpa using hbr)
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Literal physical conditional-ML obstruction, with no unphysical directions allowed. -/
theorem oneRow_not_local_max_on (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMaxOn (conditionalLikelihood k C) indelDomain (rho, b) := by
  intro hm
  have hval : conditionalCurve rho b 0 = (rho, b) := by simp [conditionalCurve]
  have ht : Tendsto (conditionalCurve rho b) (𝓝 (0 : ℝ))
      (𝓝[indelDomain] (rho, b)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (conditionalCurve rho b) 0 := by
        dsimp [conditionalCurve]
        fun_prop
      simpa only [hval] using hc
    · exact conditionalCurve_eventually_physical hr0 hr1 hb0 hbr
  have hm' : IsMaxFilter (conditionalLikelihood k C)
      (𝓝[indelDomain] (conditionalCurve rho b 0)) (conditionalCurve rho b 0) := by
    simpa only [hval] using hm
  have hc := hm'.comp_of_tendsto (by simpa only [hval] using ht)
  apply oneRow_not_local_max k hr0 hr1 hb0 hbr hcal hC
  simpa [IsLocalMax, conditionalLikelihood, conditionalCurve, Function.comp_def] using hc

/-- Empirical composition does not erase this conditional obstruction. -/
theorem empiricalContrast_formula {m h e : ℝ} (hm : m + 1 ≠ 0) (hh : h + 1 ≠ 0) :
    empiricalContrast m h e = e * (h - m) / (h + 1) := by
  dsimp [empiricalContrast, pooledFrequency]
  field_simp
  ring

theorem empiricalContrast_neg {m h e : ℝ} (hh0 : 0 ≤ h) (hhm : h < m) (he : 0 < e) :
    empiricalContrast m h e < 0 := by
  rw [empiricalContrast_formula (by linarith) (by linarith)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (sub_neg.mpr hhm)) (by linarith)

/-- The witness survival probability is exact, not a decimal approximation. -/
theorem conditional_witness_survival :
    survival (3 / 5) (11 / 35) = (3125 / 7776 : ℝ) := by
  have hu : decay (3 / 5) (11 / 35) = ((5 / 6 : ℝ) ^ 2) := by
    norm_num [decay]
  rw [survival, hu, Real.log_pow]
  rw [show (2 * Real.log (5 / 6 : ℝ)) / (1 - 3 / 5) =
      (5 : ℕ) * Real.log (5 / 6 : ℝ) by norm_num; ring]
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  norm_num

/-- A rational finite-rate witness exceeds the infinite-indel-time endpoint. -/
theorem conditional_witness_gap :
    oneRow 1 (3 / 5) (11 / 35) (3125 / 7776) (-1 / 4) -
      (1 - (3 / 5 : ℝ)) ^ 2 * (3 / 5) ^ 3 = 56311 / 13505625 := by
  norm_num [oneRow]


end IndelProfileChallenge
