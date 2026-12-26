module
public import StrideConsistency.Scores
public import StrideConsistency.Bounds

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

namespace StrideConsistency

theorem count_constant_pos {n : ℝ} (hn : 0 < n) : 0 < countConstant n := by
  unfold countConstant
  positivity

theorem second_moment_pos {n Λ H : ℝ} (hn : 0 < n)
    (hΛ : 0 ≤ Λ) (hH : 0 ≤ H) : 0 < secondMomentBound n Λ H := by
  have hx : 0 ≤ Λ*H := mul_nonneg hΛ hH
  have he : Real.exp (Λ*H) ≤ Real.exp (2*Λ*H) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hp := Real.exp_pos (Λ*H)
  have hs : 0 < 2*Real.exp (2*Λ*H) - Real.exp (Λ*H) := by linarith
  exact mul_pos (sq_pos_of_pos hn) hs

/-- Positive radius, uniformly for every fixed finite species tree and positive
    birth exposure on its nontrivial root-child edges. -/
theorem loss_radius_pos {n b Λ H L : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hΛ : 0 < Λ) (hH : 0 < H) : 0 < lossRadius n b Λ H L := by
  unfold lossRadius
  apply lt_min hΛ
  have hC := count_constant_pos hn
  have hQ := second_moment_pos hn hΛ.le hH.le
  positivity

theorem explicit_margin_lower_bound {n b Λ ρ H L : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hΛ : 0 < Λ) (hH : 0 < H)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (small : ρ ≤ lossRadius n b Λ H L) :
    b * Real.exp (-4*Λ*L) / 2 ≤ margin n b Λ ρ H L := by
  have hC := count_constant_pos hn
  have hQ := second_moment_pos hn hΛ.le hH.le
  have ρΛ : ρ ≤ Λ := small.trans (min_le_left _ _)
  have ρsmall : ρ ≤ b*Real.exp (-4*Λ*L) /
      (2*countConstant n*H*secondMomentBound n Λ H) :=
    small.trans (min_le_right _ _)
  have den : 0 < 2*countConstant n*H*secondMomentBound n Λ H := by positivity
  have budget := (le_div_iff₀ den).mp ρsmall
  have exponent : -4*Λ*L ≤ -2*(Λ+ρ)*L := by nlinarith
  have witness : b*Real.exp (-4*Λ*L) ≤ b*Real.exp (-2*(Λ+ρ)*L) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) hb.le
  unfold margin witnessBound lossBudget
  nlinarith

theorem explicit_margin_pos {n b Λ ρ H L : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hΛ : 0 < Λ) (hH : 0 < H)
    (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (small : ρ ≤ lossRadius n b Λ H L) :
    0 < margin n b Λ ρ H L := by
  exact lt_of_lt_of_le (by positivity)
    (explicit_margin_lower_bound hn hb hΛ hH hL hρ small)

/-- The Yule one-species moment bounds need no independence across species. -/
theorem total_count_second_moment_pointwise {ι : Type*} (s : Finset ι) (N : ι → ℝ) :
    (∑ i ∈ s, N i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, (N i)^2 := by
  exact sq_sum_le_card_mul_sum_sq

theorem total_count_second_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (N : ι → Ω → ℝ) {q : ℝ}
    (square : ∀ i, MemLp (N i) 2 μ)
    (moments : ∀ i, (∫ ω, (N i ω)^2 ∂μ) ≤ q) :
    (∫ ω, (∑ i, N i ω)^2 ∂μ) ≤ (Fintype.card ι : ℝ)^2*q := by
  classical
  have hsum : MemLp (fun ω => ∑ i, N i ω) 2 μ :=
    memLp_finsetSum _ (fun i _ => square i)
  have hsquares : Integrable (fun ω => ∑ i, (N i ω)^2) μ :=
    integrable_finsetSum _ (fun i _ => (square i).integrable_sq)
  have bound := integral_mono hsum.integrable_sq
    (hsquares.const_mul (Fintype.card ι : ℝ))
    (fun ω => by simpa using total_count_second_moment_pointwise Finset.univ (fun i => N i ω))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (square i).integrable_sq)] at bound
  have hq : (∑ i, ∫ ω, (N i ω)^2 ∂μ) ≤ (Fintype.card ι:ℝ)*q := by
    calc
      (∑ i, ∫ ω, (N i ω)^2 ∂μ) ≤ ∑ _i : ι, q := Finset.sum_le_sum (fun i _ => moments i)
      _ = _ := by simp
  calc
    (∫ ω, (∑ i, N i ω)^2 ∂μ) ≤ (Fintype.card ι:ℝ)*(∑ i, ∫ ω, (N i ω)^2 ∂μ) := bound
    _ ≤ (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)*q) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (Fintype.card ι:ℝ)^2*q := by ring

theorem pointwise_score_gap {α : Type*} [DecidableEq α] {a b : Tree α}
    (valid : (Tree.fork a b).Valid) (calls : List (Finset α))
    (R : Finset α) (loss witness : Prop) {E : ℝ}
    (loss_free : ¬loss → SoundCalls (.fork a b) calls)
    (witness_good : witness → ¬loss)
    (witness_call : witness → ∃ C ∈ calls, Straddles (Tree.fork a b).taxa R C)
    (budget : (score (Tree.fork a b).taxa a.taxa calls:ℝ) ≤ E) :
    (if witness then (1:ℝ) else 0) - (if loss then E else 0) ≤
      (score (Tree.fork a b).taxa R calls:ℝ) - score (Tree.fork a b).taxa a.taxa calls := by
  classical
  by_cases bad : loss
  · have nw : ¬witness := fun hw => witness_good hw bad
    simp only [if_pos bad, if_neg nw]
    have hnonneg : (0:ℝ) ≤ score (Tree.fork a b).taxa R calls := by positivity
    linarith
  · have hz := sound_true_score_zero valid (loss_free bad)
    simp only [if_neg bad, hz, Nat.cast_zero, sub_zero]
    by_cases hw : witness
    · obtain ⟨C, hC, hs⟩ := witness_call hw
      have hp := score_pos_of_call hC hs
      have hreal : (1:ℝ) ≤ score (Tree.fork a b).taxa R calls := by exact_mod_cast hp
      simpa only [if_pos hw] using hreal
    · simp [hw]

/-- Conditional Poisson loss probability multiplied by the unbounded count.
    This is why merely bounding the probability of any loss is insufficient. -/
theorem poisson_weighted_error {C ρ H N B : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hN : 0 ≤ N) (length : B ≤ H*N) :
    C*N*(1-Real.exp (-ρ*B)) ≤ C*ρ*H*N^2 := by
  have expBound : 1-Real.exp (-ρ*B) ≤ ρ*B := by
    have h := Real.add_one_le_exp (-ρ*B)
    linarith
  calc
    C*N*(1-Real.exp (-ρ*B)) ≤ C*N*(ρ*B) :=
      mul_le_mul_of_nonneg_left expBound (mul_nonneg hC hN)
    _ ≤ C*N*(ρ*(H*N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left length hρ)
        (mul_nonneg hC hN)
    _ = C*ρ*H*N^2 := by ring

theorem integrated_loss_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N B : Ω → ℝ} {C ρ H Q : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hH : 0 ≤ H)
    (hN : ∀ ω, 0 ≤ N ω) (length : ∀ ω, B ω ≤ H*N ω)
    (intN : Integrable (fun ω => (N ω)^2) μ)
    (intE : Integrable (fun ω => C*N ω*(1-Real.exp (-ρ*B ω))) μ)
    (moment : (∫ ω, (N ω)^2 ∂μ) ≤ Q) :
    (∫ ω, C*N ω*(1-Real.exp (-ρ*B ω)) ∂μ) ≤ C*ρ*H*Q := by
  have scaled := intN.const_mul (C*ρ*H)
  have bound := integral_mono intE scaled
    (fun ω => poisson_weighted_error hC hρ (hN ω) (length ω))
  rw [integral_const_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left moment (by positivity))

/-- Expectation transfer from actual witnesses and the coupling error. -/
theorem expected_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D W E : Ω → ℝ} {p e : ℝ}
    (intD : Integrable D μ) (intW : Integrable W μ) (intE : Integrable E μ)
    (pointwise : ∀ ω, W ω-E ω ≤ D ω)
    (witness : p ≤ ∫ ω, W ω ∂μ) (errors : (∫ ω, E ω ∂μ) ≤ e) :
    p-e ≤ ∫ ω, D ω ∂μ := by
  have h := integral_mono (intW.sub intE) intD pointwise
  change (∫ ω, W ω - E ω ∂μ) ≤ ∫ ω, D ω ∂μ at h
  rw [integral_sub intW intE] at h
  linarith

theorem positive_loss_expected_gap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D W E : Ω → ℝ} {n b Λ ρ H L : ℝ}
    (intD : Integrable D μ) (intW : Integrable W μ) (intE : Integrable E μ)
    (pointwise : ∀ ω, W ω-E ω ≤ D ω)
    (witness : witnessBound b Λ ρ L ≤ ∫ ω, W ω ∂μ)
    (errors : (∫ ω, E ω ∂μ) ≤ lossBudget n Λ ρ H) :
    margin n b Λ ρ H L ≤ ∫ ω, D ω ∂μ := by
  exact expected_gap μ intD intW intE pointwise witness errors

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
    have sumFunction : (∑ i ∈ Finset.range m, X i) =
        (fun ω => ∑ i ∈ Finset.range m, X i ω) := by
      funext ω
      exact Finset.sum_apply ω (Finset.range m) X
    rw [← sumFunction]
    exact ProbabilityTheory.IndepFun.variance_sum (fun i _ => square i)
      (fun _ _ _ _ hij => independent hij)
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

/-- A finite union over wrong root edges; no independence between root scores is used. -/
theorem all_roots_error_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → ℕ → Ω → ℝ)
    {δ V : ℝ} (hδ : 0 < δ)
    (square : ∀ r i, MemLp (X r i) 2 μ)
    (independent : ∀ r, Pairwise (fun i j => IndepFun (X r i) (X r j) μ))
    (means : ∀ r i, δ ≤ ∫ ω, X r i ω ∂μ)
    (variances : ∀ r i, ProbabilityTheory.variance (X r i) μ ≤ V)
    (m : ℕ) (hm : 0 < m) :
    μ {ω | ∃ r, (∑ i ∈ Finset.range m, X r i ω) ≤ 0} ≤
      (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (V/((m:ℝ)*δ^2)) := by
  classical
  calc
    μ {ω | ∃ r, (∑ i ∈ Finset.range m, X r i ω) ≤ 0} =
        μ (⋃ r, {ω | (∑ i ∈ Finset.range m, X r i ω) ≤ 0}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑ r, μ {ω | (∑ i ∈ Finset.range m, X r i ω) ≤ 0} :=
      measure_iUnion_fintype_le μ _
    _ ≤ ∑ r : ι, ENNReal.ofReal (V/((m:ℝ)*δ^2)) :=
      Finset.sum_le_sum (fun r _ => sample_left_tail μ (X r) hδ
        (square r) (independent r) (means r) (variances r) m hm)
    _ = _ := by simp [nsmul_eq_mul]

/-- Almost-sure eventual correctness for a finite candidate family. This applies
    to the actual signed STRIDE score differences, not to a perfect detector oracle. -/
theorem iid_gaps_eventually_positive {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → ℕ → Ω → ℝ)
    (integrable : ∀ r, Integrable (X r 0) μ)
    (independent : ∀ r, Pairwise (fun i j => IndepFun (X r i) (X r j) μ))
    (identical : ∀ r i, IdentDistrib (X r i) (X r 0) μ μ)
    (positive : ∀ r, 0 < ∫ ω, X r 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ r, 0 < ∑ i ∈ Finset.range m, X r i ω := by
  have laws : ∀ᵐ ω ∂μ, ∀ r,
      Tendsto (fun m : ℕ => (∑ i ∈ Finset.range m, X r i ω)/(m:ℝ))
        atTop (𝓝 (∫ z, X r 0 z ∂μ)) := by
    rw [ae_all_iff]
    intro r
    exact ProbabilityTheory.strong_law_ae_real (X r) (integrable r) (independent r)
      (identical r)
  filter_upwards [laws] with ω hω
  have averages : ∀ᶠ m in atTop, ∀ r,
      0 < (∑ i ∈ Finset.range m, X r i ω)/(m:ℝ) := by
    rw [Filter.eventually_all]
    intro r
    exact Filter.Tendsto.eventually_const_lt (positive r) (hω r)
  filter_upwards [averages, eventually_gt_atTop 0] with m hmeans hm
  intro r
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  exact (div_pos_iff_of_pos_right hmR).mp (hmeans r)

theorem iid_scores_eventually_unique {Ω ι α : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq α] (μ : Measure Ω)
    (U A : Finset α) (roots : ι → Finset α) (calls : ℕ → Ω → List (Finset α))
    (integrable : ∀ r, Integrable
      (fun ω => (score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) μ)
    (independent : ∀ r, Pairwise (fun i j => IndepFun
      (fun ω => (score U (roots r) (calls i ω):ℝ) - score U A (calls i ω))
      (fun ω => (score U (roots r) (calls j ω):ℝ) - score U A (calls j ω)) μ))
    (identical : ∀ r i, IdentDistrib
      (fun ω => (score U (roots r) (calls i ω):ℝ) - score U A (calls i ω))
      (fun ω => (score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) μ μ)
    (positive : ∀ r, 0 < ∫ ω,
      ((score U (roots r) (calls 0 ω):ℝ) - score U A (calls 0 ω)) ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ r,
      (∑ i ∈ Finset.range m, (score U A (calls i ω):ℝ)) <
        ∑ i ∈ Finset.range m, (score U (roots r) (calls i ω):ℝ) := by
  have h := iid_gaps_eventually_positive μ
    (fun r i ω => (score U (roots r) (calls i ω):ℝ) - score U A (calls i ω))
    integrable independent identical positive
  filter_upwards [h] with ω hω
  filter_upwards [hω] with m hm
  intro r
  have hr := hm r
  rw [Finset.sum_sub_distrib] at hr
  linarith

end StrideConsistency
