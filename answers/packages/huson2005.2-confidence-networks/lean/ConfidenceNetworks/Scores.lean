module

public import ConfidenceNetworks.Helmert
public import ConfidenceNetworks.Gaussian
public import ConfidenceNetworks.Cdf
public import ConfidenceNetworks.Maximum

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

def relative (a z : Fin p → ℝ) (j : Fin p) : ℝ := |z j| / a j

theorem relative_measurable (a : Fin p → ℝ) : Measurable (relative a) :=
  measurable_pi_iff.mpr fun j => (continuous_abs.measurable.comp (measurable_pi_apply (X := fun _ : Fin p => ℝ) j)).div_const (a j)

def scores (W : Readings n p) (θ : Fin p → ℝ) (w : Fin n → ℝ) (a : Fin p → ℝ) :
    Readings n p := fun b => relative a (gaussianRows W θ w b)

theorem scores_measurable {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {W : Ω → Readings n p} (m : Measurable W) (θ a : Fin p → ℝ) :
    Measurable (fun ω => scores (W ω) θ w a) :=
  measurable_pi_iff.mpr fun b => (relative_measurable a).comp
    (measurable_pi_iff.mp (rows_measurable hw m θ) b)

theorem scores_nonneg {a : Fin p → ℝ} {j : Fin p} (ha : 0 < a j) (W : Readings n p)
    (θ : Fin p → ℝ) (w : Fin n → ℝ) (b : Fin n) :
    0 ≤ scores W θ w a b j := div_nonneg (abs_nonneg _) ha.le

theorem threshold_cut (W : Readings n p) (θ a : Fin p → ℝ) (w : Fin n → ℝ)
    (S : Finset (Fin p)) (k : Fin (n+1)) :
    threshold W w a S k = if n ≤ k.val then none else
      some (cut (fun b => peak S (scores W θ w a b)) k.val) := by
  have H (b : Fin n) (hb : b ∈ peers n) :
      calibrationMax W w a S b = peak S (scores W θ w a b) := by
    have h := (mem_filter.mp hb).2
    have he : (fun j => |gaussianRows W (fun _ => 0) w b j| / a j) = scores W θ w a b := by
      funext j
      simp only [scores, relative, gaussianRows, h, ↓reduceIte]
    rw [peak, calibrationMax, he]
  have he := cut_peers _ _ H k.val
  rw [← he]
  unfold threshold cut orderValue peers
  simp only [filter_filter]
  split_ifs <;> rfl

theorem endpoints {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (m θ q : ℝ) :
    m - a * q / d ≤ θ ∧ θ ≤ m + a * q / d ↔ |d * (m - θ)| / a ≤ q := by
  rw [sub_le_comm, le_div_iff₀ hd, ← sub_le_iff_le_add', le_div_iff₀ hd,
    div_le_iff₀ ha, abs_le]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

theorem covers_iff {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 0 < n)
    (W : Readings n p) {θ a : Fin p → ℝ} (S : Finset (Fin p)) (k : Fin (n+1))
    {j : Fin p} (hθ : 0 ≤ θ j) (ha : 0 < a j) :
    covers W θ w a S k j ↔ accepts (fun b => peak S (scores W θ w a b))
      (scores W θ w a (base hn) j) k := by
  have hp := Real.sqrt_pos.mpr (precision_pos hw hn le_rfl)
  unfold covers accepts
  rw [threshold_cut W θ]
  by_cases h : n ≤ k.val
  · simp [hθ, h]
  · simp only [hθ, h, ↓reduceIte, false_or, true_and, endpoints hp ha, scores, relative,
      base, gaussianRows]

theorem contrast_sample {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} {θ : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w) :
    Sample μ (fun ω => gaussianRows (W ω) θ w) := by
  have h1 := weighted_gaussian_contrasts μ W θ s w size h
  exact ⟨h1.1, rows_independent h1, rows_identical h1⟩

theorem score_sample {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} {θ : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w) (a : Fin p → ℝ) :
    Sample μ (fun ω => scores (W ω) θ w a) :=
  (contrast_sample size h).apply (relative_measurable a)

theorem ratio_pos {a : Fin p → ℝ} {s : Covariance p} {j : Fin p}
    (hj : 0 < s j j) (ha : 0 < a j) : 0 < ratio s a j :=
  div_pos (Real.sqrt_pos.mpr hj) ha

theorem rescale_abs {d a : ℝ} (hd : 0 < d) (ha : 0 < a) (x : ℝ) :
    |x| / a = |x / d| * (d / a) := by
  rw [abs_div, abs_of_pos hd]
  field_simp

theorem score_atomless {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} {θ a : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w)
    (b : Fin n) {j : Fin p} (ha : 0 < a j) (t : ℝ) :
    μ {ω | scores (W ω) θ w a b j = t} = 0 := by
  have h1 := weighted_gaussian_contrasts μ W θ s w size h
  have hd := Real.sqrt_pos.mpr (h.2.2.2.2.1 j)
  have hr := div_pos hd ha
  have m := (measurable_pi_iff.mp (measurable_pi_iff.mp h1.1 b) j).div_const (Real.sqrt (s j j))
  simp only [scores, relative, rescale_abs hd ha, ← eq_div_iff hr.ne']
  exact absolute_atomless (normal_atomless m (scalar_normal h1 b j)) _

theorem score_cdf {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → Readings n p} {θ a : Fin p → ℝ} {s : Covariance p} {w : Fin n → ℝ}
    (size : 2 ≤ n) (h : PrecisionGaussian μ W θ s w) (b : Fin n) {j : Fin p}
    (ha : 0 < a j) {q : ℝ} (hq : 0 ≤ q) :
    (μ.map fun ω => scores (W ω) θ w a b j).real (Set.Iic q) =
      marginalResponse (ratio s a j) (some q) := by
  have h1 := weighted_gaussian_contrasts μ W θ s w size h
  have hd := Real.sqrt_pos.mpr (h.2.2.2.2.1 j)
  have hr := div_pos hd ha
  have m := (measurable_pi_iff.mp (measurable_pi_iff.mp h1.1 b) j).div_const (Real.sqrt (s j j))
  have m' := measurable_pi_iff.mp ((score_sample size h a).row b) j
  rw [marginalResponse, ratio, ← abs_normal (div_nonneg hq hr.le), ← scalar_normal h1 b j,
      measureReal_def, measureReal_def, Measure.map_apply m' measurableSet_Iic,
      Measure.map_apply m (measurableSet_le continuous_abs.measurable measurable_const)]
  simp only [Set.preimage, Set.mem_Iic, Set.mem_ofPred_eq, scores, relative, rescale_abs hd ha,
    le_div_iff₀ hr]

end ConfidenceNetworks
