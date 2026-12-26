import UMDCBias.Probability

namespace UMDCBias
open scoped BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter

theorem left_tail_chebyshev {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} {δ V : ℝ}
    (hX : MemLp X 2 μ) (hδ : 0 < δ)
    (mean : δ ≤ ∫ ω, X ω ∂μ) (variance : ProbabilityTheory.variance X μ ≤ V) :
    μ {ω | X ω ≤ 0} ≤ ENNReal.ofReal (V/δ^2) := by
  calc
    μ {ω | X ω ≤ 0} ≤ μ {ω | δ ≤ |X ω - ∫ z, X z ∂μ|} := by
      apply measure_mono
      intro ω hω
      have h := neg_le_abs (X ω - ∫ z, X z ∂μ)
      change X ω ≤ 0 at hω
      change δ ≤ |X ω - ∫ z, X z ∂μ|
      linarith
    _ ≤ ENNReal.ofReal (ProbabilityTheory.variance X μ/δ^2) :=
      ProbabilityTheory.meas_ge_le_variance_div_sq hX hδ
    _ ≤ ENNReal.ofReal (V/δ^2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right variance (sq_nonneg δ))

theorem sample_left_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    {δ V : ℝ} (hδ : 0 < δ)
    (square : ∀ i, MemLp (X i) 2 μ)
    (independent : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (means : ∀ i, δ ≤ ∫ ω, X i ω ∂μ)
    (variances : ∀ i, ProbabilityTheory.variance (X i) μ ≤ V)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | (∑ i ∈ Finset.range m, X i ω) ≤ 0} ≤
      ENNReal.ofReal (V/((m:ℝ)*δ^2)) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsquare : MemLp (fun ω => ∑ i ∈ Finset.range m, X i ω) 2 μ :=
    memLp_finsetSum _ (fun i _ => square i)
  have hmean : (m:ℝ)*δ ≤ ∫ ω, ∑ i ∈ Finset.range m, X i ω ∂μ := by
    rw [integral_finsetSum _ (fun i _ => (square i).integrable (by norm_num))]
    calc
      (m:ℝ)*δ = ∑ i ∈ Finset.range m, δ := by simp
      _ ≤ ∑ i ∈ Finset.range m, ∫ ω, X i ω ∂μ := Finset.sum_le_sum (fun i _ => means i)
  have hvarEq : ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.range m, X i ω) μ =
      ∑ i ∈ Finset.range m, ProbabilityTheory.variance (X i) μ := by
    simpa only [← Finset.sum_apply] using
      (ProbabilityTheory.IndepFun.variance_sum (fun i _ => square i)
        (fun i _ j _ hij => independent hij))
  have hvariance : ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.range m, X i ω) μ ≤
      (m:ℝ)*V := by
    rw [hvarEq]
    calc
      (∑ i ∈ Finset.range m, ProbabilityTheory.variance (X i) μ) ≤
          ∑ i ∈ Finset.range m, V := Finset.sum_le_sum (fun i _ => variances i)
      _ = (m:ℝ)*V := by simp
  have bound := left_tail_chebyshev μ hsquare (mul_pos hmR hδ) hmean hvariance
  have algebra : (m:ℝ)*V / ((m:ℝ)*δ)^2 = V/((m:ℝ)*δ^2) := by
    field_simp [ne_of_gt hmR, ne_of_gt hδ]
    <;> ring
  simpa only [algebra] using bound


/-- A finite-sample upper bound on the event that truth beats or ties the fixed
    wrong root. This also bounds the probability that any minimizer returns truth. -/
theorem sample_umdc_truth_probability_bound {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (kind : CoreKind)
    (S : Fin 5 → Tree α)
    (separated : Pairwise (fun i j => Disjoint (S i).taxa (S j).taxa))
    (hn : 2 ≤ (Tree.graft S fiveC).taxa.card)
    (gene : ℕ → Ω → Tree α) (valid : ∀ i ω, (gene i ω).Valid)
    {γ : ℝ} (hγ : 0 < γ)
    (square : ∀ i, MemLp (fun ω => scoreGap kind S (gene i ω)) 2 μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (means : ∀ i, γ ≤ ∫ ω, scoreGap kind S (gene i ω) ∂μ)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ)) ≤
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)} ≤
      ENNReal.ofReal ((differenceBudget kind (Tree.graft S fiveC).taxa.card)^2 / ((m:ℝ)*γ^2)) := by
  let B := differenceBudget kind (Tree.graft S fiveC).taxa.card
  have variances (i : ℕ) : ProbabilityTheory.variance (fun ω => scoreGap kind S (gene i ω)) μ ≤ B^2 := by
    have bounded : ∀ᵐ ω ∂μ, scoreGap kind S (gene i ω) ∈ Set.Icc (-B) B :=
      Filter.Eventually.of_forall (fun ω => abs_le.mp (score_gap_bound kind separated (gene i ω) (valid i ω) hn))
    have h := ProbabilityTheory.variance_le_sq_of_bounded bounded (square i).aestronglyMeasurable.aemeasurable
    convert h using 1 <;> ring
  have bound := sample_left_tail μ (fun i ω => scoreGap kind S (gene i ω))
    hγ square independent means variances m hm
  have events : {ω | (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ)) ≤
        ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)} =
      {ω | (∑ i ∈ Finset.range m, scoreGap kind S (gene i ω)) ≤ 0} := by
    ext ω
    simp only [Set.mem_setOf_eq, scoreGap, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  rw [events]
  exact bound

/-- The strong law is applied to the actual UMDC score differences. -/
theorem iid_umdc_eventually_wrong {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (μ : Measure Ω) (kind : CoreKind) (S : Fin 5 → Tree α)
    (gene : ℕ → Ω → Tree α)
    (integrable : Integrable (fun ω => scoreGap kind S (gene 0 ω)) μ)
    (independent : Pairwise (fun i j => IndepFun
      (fun ω => scoreGap kind S (gene i ω)) (fun ω => scoreGap kind S (gene j ω)) μ))
    (identical : ∀ i, IdentDistrib (fun ω => scoreGap kind S (gene i ω))
      (fun ω => scoreGap kind S (gene 0 ω)) μ μ)
    (positive : 0 < ∫ ω, scoreGap kind S (gene 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      (∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S fiveP):ℝ)) <
      ∑ i ∈ Finset.range m, (Tree.umdc (gene i ω) (Tree.graft S (trueCore kind)):ℝ) := by
  have law := ProbabilityTheory.strong_law_ae_real
    (fun i ω => scoreGap kind S (gene i ω)) integrable independent identical
  filter_upwards [law] with ω hω
  have averages := Filter.Tendsto.eventually_const_lt positive hω
  filter_upwards [averages, eventually_gt_atTop 0] with m hmean hm
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hsum := (div_pos_iff_of_pos_right hmR).mp hmean
  simp only [scoreGap, Finset.sum_sub_distrib] at hsum
  linarith

theorem strict_witness_excludes_minimizer {ι : Type*} (score : ι → ℝ)
    (truth witness chosen : ι) (hw : score witness < score truth)
    (hm : ∀ r, score chosen ≤ score r) : chosen ≠ truth := by
  intro heq
  have h := hm witness
  rw [heq] at h
  linarith

end UMDCBias
