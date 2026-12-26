module
public import DirectRooted.Defs

@[expose] public section

namespace DirectRooted

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

variable {Query Quintet Edge Tree Gene : Type}
variable [DecidableEq Quintet] [DecidableEq Edge] [MeasurableSpace Gene]

private theorem score_le_iff (row : Signature) (τ : ℝ) (f : Frequency) (b : ℝ) :
    score row τ f ≤ b ↔
      0 ≤ b ∧ (∀ i j, (i,j) ∈ row.equal → |f i - f j| ≤ b) ∧
      (∀ i j, (i,j) ∈ row.greater → τ + f j - f i ≤ b) := by
  classical
  simp only [score, Finset.sup'_le_iff, id, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · intro bound
    refine ⟨bound _ (Or.inl rfl), ?_, ?_⟩
    · intro i j member
      exact bound _ (Or.inr (Or.inl ⟨(i, j), member, rfl⟩))
    · intro i j member
      exact bound _ (Or.inr (Or.inr ⟨(i, j), member, rfl⟩))
  · rintro ⟨nonnegative, equal, greater⟩ b' (rfl | ⟨⟨⟨i, j⟩, mem, rfl⟩ | ⟨⟨i, j⟩, mem, rfl⟩⟩)
    · exact nonnegative
    · exact equal i j mem
    · exact greater i j mem

/-- Lemma 2 of the manuscript. -/
theorem local_stability (sig : Signatures) (separates : Separates sig)
    (r : RootedQuintet) (p f : Frequency) (g e τ : ℝ)
    (gap : HasGap (sig r) p g) (close : Close f p e)
    (margin : 4 * e < τ) (le_gap : τ ≤ g) :
    ∀ s, s ≠ r → score (sig r) τ f < score (sig s) τ f := by
  intro s different
  have errors i := abs_le.mp (close i)
  have e_nonneg : 0 ≤ e := (abs_nonneg _).trans (close 0)
  have true_score : score (sig r) τ f ≤ 2 * e := by
    apply (score_le_iff _ _ _ _).2
    refine ⟨by positivity, ?_, ?_⟩
    · intro i j member
      have eq_p := gap.1 i j member
      rw [abs_le]
      constructor <;> linarith [(errors i).1, (errors i).2, (errors j).1, (errors j).2]
    · intro i j member
      linarith [gap.2 i j member, (errors i).1, (errors j).2]
  apply true_score.trans_lt
  by_contra! wrong
  obtain ⟨_, wrong_eq, wrong_gt⟩ := (score_le_iff _ _ _ _).1 wrong
  rcases separates r s (Ne.symm different) with ⟨i, j, greater, eq | eq⟩ |
      ⟨i, j, greater, eq | eq⟩ | ⟨i, j, greater, reverse⟩
  · linarith [gap.2 i j greater, (errors i).1, (errors j).2, le_abs_self (f i - f j), wrong_eq i j eq]
  · linarith [gap.2 i j greater, (errors i).1, (errors j).2, neg_le_abs (f j - f i), wrong_eq j i eq]
  · linarith [gap.1 i j eq, (errors i).2, (errors j).1, wrong_gt i j greater]
  · linarith [gap.1 j i eq, (errors i).2, (errors j).1, wrong_gt i j greater]
  · linarith [gap.2 i j greater, (errors i).1, (errors j).2, wrong_gt j i reverse]

/-- Section 4. Centered side retention halves the number of excess edges. -/
theorem candidate_shrink (step : CentroidStep Edge) (reply : Reply) :
    (step.side reply).card - 1 ≤ (step.candidates.card - 1) / 2 := by
  have bound := step.balanced reply
  omega

/-- Sections 2 and 4. The total budget follows from halving the excess edges.
    For insertion k, sizes k t is the number of eligible edges before query t. -/
theorem total_query_bound (n : ℕ) (hn : 5 ≤ n) (queries : ℕ → ℕ)
    (sizes : ℕ → ℕ → ℕ)
    (initial : ∀ k ∈ Finset.Icc 2 (n - 1), sizes k 0 ≤ 2 * k - 1)
    (active : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ t < queries k, 2 ≤ sizes k t)
    (half : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ t < queries k,
      sizes k (t + 1) - 1 ≤ (sizes k t - 1) / 2) :
    (∑ k ∈ Finset.Icc 2 (n - 1), queries k) ≤ queryBudget n := by
  have per : ∀ k ∈ Finset.Icc 2 (n - 1), queries k ≤ Nat.clog 2 (2 * n - 3) := by
    intro k member
    let limit := Nat.clog 2 (2 * n - 3)
    by_contra! missed
    have shrink : ∀ t ≤ queries k, 2 ^ t * (sizes k t - 1) ≤ sizes k 0 - 1 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro h
        have h' : t < queries k := by omega
        have step : 2 * (sizes k (t + 1) - 1) ≤ sizes k t - 1 := by
          have := half k member t h'
          omega
        calc
          _ = 2 ^ t * (2 * (sizes k (t + 1) - 1)) := by rw [pow_succ, Nat.mul_assoc]
          _ ≤ 2 ^ t * (sizes k t - 1) := Nat.mul_le_mul_left _ step
          _ ≤ _ := ih h'.le
    have above : 1 ≤ sizes k limit - 1 := by
      have := active k member limit missed
      omega
    have reaches : 2 * n - 3 ≤ 2 ^ limit := Nat.le_pow_clog (by decide) _
    have after : 2 ^ limit * (sizes k limit - 1) ≤ sizes k 0 - 1 := shrink limit missed.le
    have from_initial := initial k member
    have k_bound := (Finset.mem_Icc.mp member).2
    have lbs : 2 * n - 3 ≤ 2 ^ limit * (sizes k limit - 1) := reaches.trans (by
      conv_lhs => rw [← Nat.mul_one (2 ^ limit)]
      exact Nat.mul_le_mul_left _ above)
    omega
  unfold queryBudget
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 2 (n - 1), Nat.clog 2 (2 * n - 3) :=
      Finset.sum_le_sum per
    _ = _ := by simp; omega

/-- Section 5. The two executions agree if responses coincide along the true path. -/
theorem truth_path_agreement (program : Program Query Tree) (truth observed : Query → Reply)
    (agree : ∀ query ∈ program.trace truth, observed query = truth query) :
    program.eval observed = program.eval truth := by
  induction program with
  | done tree => rfl
  | ask query next ih =>
    have same := agree query (by simp)
    simp only [Program.eval, same]
    apply ih
    intro other member
    exact agree other (by simp [member])

omit [DecidableEq Quintet] in
theorem coordinate_concentration (model : LocusModel Gene Quintet) (q : Quintet)
    (i : Observation) (m : ℕ) (hm : 0 < m) (τ : ℝ) (positive : 0 ≤ τ) :
    iidLaw model m {sample | τ / 5 < |empirical model sample q i - population model q i|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) := by
  let μ := iidLaw model m
  have : IsProbabilityMeasure model.law := model.isProbability
  have : IsProbabilityMeasure μ := by
    dsimp [μ, iidLaw]
    infer_instance
  let hit : Set Gene := {gene | model.outcome q gene = i}
  have mhit : MeasurableSet hit := (model.measurable_outcome q) (measurableSet_singleton i)
  let indicator : Gene → ℝ := hit.indicator (fun _ => 1)
  have mind : Measurable indicator := measurable_const.indicator mhit
  let X (j : Fin m) (sample : Fin m → Gene) := indicator (sample j) - population model q i
  have Xindep : iIndepFun X μ := iIndepFun_pi
    (μ := fun _ : Fin m => model.law)
    (X := fun _ g => indicator g - population model q i)
    (fun _ => (mind.sub_const _).aemeasurable)
  have Xsub : ∀ j, HasSubgaussianMGF (X j) (1 / 4 : NNReal) μ := by
    intro j
    let I (sample : Fin m → Gene) := indicator (sample j)
    have meas : Measurable I := mind.comp (measurable_pi_apply j)
    have center : ∫ sample, I sample ∂μ = population model q i := by
      have hp : MeasurePreserving (fun sample : Fin m → Gene => sample j) μ model.law :=
        measurePreserving_eval (fun _ : Fin m => model.law) j
      calc
        _ = ∫ gene, indicator gene ∂(μ.map (fun sample => sample j)) :=
          (integral_map_of_stronglyMeasurable (measurable_pi_apply j) mind.stronglyMeasurable).symm
        _ = ∫ gene, indicator gene ∂model.law := by rw [hp.map_eq]
        _ = _ := by rw [integral_indicator_const 1 mhit]; simp [population, hit, measureReal_def]
    have range : ∀ᵐ sample ∂μ, I sample ∈ Set.Icc (0 : ℝ) 1 := by
      exact ae_of_all _ fun sample => by
        simp only [I, indicator, Set.indicator_apply]
        split <;> simp
    have sub := hasSubgaussianMGF_of_mem_Icc (μ := μ) meas.aemeasurable range
    have coeff : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : NNReal) := by norm_num
    rw [center, coeff] at sub
    exact sub
  let ε : ℝ := (m : ℝ) * (τ / 5)
  have ε_nonneg : 0 ≤ ε := by positivity
  let upper : Set (Fin m → Gene) := {sample | ε ≤ ∑ j, X j sample}
  let lower : Set (Fin m → Gene) := {sample | ε ≤ ∑ j, -X j sample}
  have exponent :
      -ε ^ 2 / (2 * ↑(∑ _j : Fin m, (1 / 4 : NNReal))) = -2 * (m : ℝ) * τ ^ 2 / 25 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, ε]
    have m_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    field_simp
    ring
  have plus : μ.real upper ≤ Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25) := by
    rw [← exponent]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun Xindep
      (c := fun _ => (1 / 4 : NNReal)) (fun j _ => Xsub j) ε_nonneg
  have neg_indep : iIndepFun (fun j sample => -X j sample) μ :=
    Xindep.comp (fun _ x => -x) (fun _ => continuous_neg.measurable)
  have minus : μ.real lower ≤ Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25) := by
    rw [← exponent]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun neg_indep
      (c := fun _ => (1 / 4 : NNReal)) (fun j _ => (Xsub j).neg) ε_nonneg
  have summed (sample : Fin m → Gene) :
      ∑ j, X j sample = (m : ℝ) * (empirical model sample q i - population model q i) := by
    have m_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    simp only [X, Finset.sum_sub_distrib, indicator, Set.indicator_apply, hit, Set.mem_ofPred_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, empirical]
    field_simp
  have inside :
      {sample | τ / 5 < |empirical model sample q i - population model q i|} ⊆ upper ∪ lower := by
    intro sample mem
    change τ / 5 < |empirical model sample q i - population model q i| at mem
    rw [lt_abs] at mem
    have m_pos : 0 < (m : ℝ) := by exact_mod_cast hm
    rcases mem with h | h
    · left
      change ε ≤ ∑ j, X j sample
      rw [summed]
      exact mul_le_mul_of_nonneg_left h.le m_pos.le
    · right
      change ε ≤ ∑ j, -X j sample
      rw [Finset.sum_neg_distrib, summed, ← mul_neg]
      exact mul_le_mul_of_nonneg_left h.le m_pos.le
  calc
    _ ≤ μ upper + μ lower := (measure_mono inside).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) +
        ENNReal.ofReal (Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) := by
      rw [← ofReal_measureReal (measure_ne_top μ upper), ← ofReal_measureReal (measure_ne_top μ lower)]
      exact add_le_add (ENNReal.ofReal_le_ofReal plus) (ENNReal.ofReal_le_ofReal minus)
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]

/-- Theorem 1 risk bound with species geometry and marginal MSC gaps supplied as hypotheses. -/
theorem direct_risk (model : LocusModel Gene Quintet) (sig : Signatures)
    (decoder : Decoder sig) (separates : Separates sig)
    (program : Program Query Tree) (tree : Tree) (truth : Query → Reply)
    (pad : Query → Quintet) (trueRow : Quintet → RootedQuintet)
    (outgroup : Query → RootedQuintet → Reply)
    (right_output : program.eval truth = tree)
    (right_reply : ∀ query ∈ program.trace truth, outgroup query (trueRow (pad query)) = truth query)
    (g τ : ℝ) (gap : PathHasGap model sig program truth pad trueRow g)
    (positive : 0 < τ) (small : τ ≤ g) (m : ℕ) (hm : 0 < m) :
    iidLaw model m {sample | estimatedTree model decoder τ program pad outgroup sample ≠ tree} ≤
      ENNReal.ofReal (30 * ((PaddedPath program truth pad).card : ℝ) *
        Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25)) := by
  let path := PaddedPath program truth pad
  let bad (q : Quintet) (i : Observation) : Set (Fin m → Gene) :=
    {sample | τ / 5 < |empirical model sample q i - population model q i|}
  have fails_in_path :
      {sample | estimatedTree model decoder τ program pad outgroup sample ≠ tree} ⊆
        ⋃ q ∈ path, ⋃ i : Observation, bad q i := by
    intro sample fails
    by_contra no_bad
    simp only [Set.mem_iUnion, not_exists] at no_bad
    apply fails
    unfold estimatedTree
    rw [← right_output]
    apply truth_path_agreement
    intro query member
    have in_path : pad query ∈ path :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨query, member, rfl⟩)
    have close : Close (empirical model sample (pad query)) (population model (pad query)) (τ / 5) :=
      fun i => le_of_not_gt (no_bad (pad query) in_path i)
    have minimizer := decoder.minimizes τ (empirical model sample (pad query))
    have correct : decoder.select τ (empirical model sample (pad query)) = trueRow (pad query) := by
      by_contra different
      have smaller := local_stability sig separates (trueRow (pad query))
        (population model (pad query)) (empirical model sample (pad query)) g (τ / 5) τ
        (gap _ in_path) close (by linarith) small _ different
      exact (not_lt_of_ge (minimizer (trueRow (pad query)))) smaller
    rw [correct]
    exact right_reply query member
  let μ := iidLaw model m
  let tail := ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * τ ^ 2 / 25))
  calc
    _ ≤ μ (⋃ q ∈ path, ⋃ i : Observation, bad q i) := measure_mono fails_in_path
    _ ≤ ∑ q ∈ path, μ (⋃ i : Observation, bad q i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ path, ∑ _i : Observation, tail := by
      apply Finset.sum_le_sum
      intro q _
      apply (measure_iUnion_fintype_le μ (bad q)).trans
      exact Finset.sum_le_sum fun i _ => coordinate_concentration model q i m hm τ positive.le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tail]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring

/-- Theorem 1 consistency for the explicit data-independent margin. -/
theorem direct_consistency (model : LocusModel Gene Quintet) (sig : Signatures)
    (decoder : Decoder sig) (separates : Separates sig)
    (program : Program Query Tree) (tree : Tree) (truth : Query → Reply)
    (pad : Query → Quintet) (trueRow : Quintet → RootedQuintet)
    (outgroup : Query → RootedQuintet → Reply)
    (right_output : program.eval truth = tree)
    (right_reply : ∀ query ∈ program.trace truth, outgroup query (trueRow (pad query)) = truth query)
    (g : ℝ) (positive : 0 < g) (gap : PathHasGap model sig program truth pad trueRow g) :
    Tendsto (fun m : ℕ => iidLaw model m {sample |
      estimatedTree model decoder (defaultMargin m) program pad outgroup sample ≠ tree}) atTop (𝓝 0) := by
  let d (m : ℕ) : ℕ := m.sqrt.sqrt
  have d_inf : Tendsto (fun m : ℕ => (d m : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_iff.mpr
    apply tendsto_atTop.mpr
    intro bound
    filter_upwards [eventually_ge_atTop ((bound ^ 2) ^ 2)] with m hb
    exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hb)
  have margin_zero : Tendsto defaultMargin atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => 1 / (d m : ℝ)) atTop (𝓝 0)
    simpa [defaultMargin, d, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp d_inf
  let factor : ℝ := 30 * ((PaddedPath program truth pad).card : ℝ)
  have factor_nonneg : 0 ≤ factor := by positivity
  have majorant : Tendsto (fun m : ℕ => ENNReal.ofReal (factor *
      Real.exp ((-2 / 25 : ℝ) * (d m : ℝ)))) atTop (𝓝 0) := by
    have exponent := d_inf.const_mul_atTop_of_neg (show (-2 / 25 : ℝ) < 0 by norm_num)
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp exponent |>.const_mul factor)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds majorant
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop 1, margin_zero.eventually_le_const positive] with m hm small
  have hm_pos : 0 < m := by omega
  have d_pos : (0 : ℝ) < d m := by
    exact_mod_cast Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hm_pos)
  have margin_pos : 0 < defaultMargin m := one_div_pos.mpr d_pos
  apply (direct_risk model sig decoder separates program tree truth pad trueRow outgroup
    right_output right_reply g (defaultMargin m) gap margin_pos small m hm_pos).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ factor_nonneg
  apply Real.exp_le_exp.mpr
  have square : (d m : ℝ) ^ 2 ≤ (m.sqrt : ℝ) := by
    exact_mod_cast Nat.sqrt_le' m.sqrt
  have fourth : ((d m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) := by
    calc
      _ ≤ (m.sqrt : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by exact_mod_cast Nat.sqrt_le' m
  have gain : (d m : ℝ) ^ 2 ≤ (m : ℝ) * (defaultMargin m) ^ 2 := by
    change (d m : ℝ) ^ 2 ≤ (m : ℝ) * (1 / (d m : ℝ)) ^ 2
    rw [div_pow, one_pow, mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa [pow_two] using fourth)
  have d_one : (1 : ℝ) ≤ d m := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hm_pos))
  have d_sq : (d m : ℝ) ≤ (d m : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr d_one) d_pos.le]
  linarith [d_sq.trans gain]

end DirectRooted
