module
public import RelativeBlocks.Input
public import RelativeBlocks.Limit

@[expose] public noncomputable section
open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter
namespace RelativeBlocksProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] in
lemma stopped_square (X : ℕ → Ω → ℝ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (ω : Ω) :
    (∀ i ≤ n, |partialLength X i ω| ≤ r) ∧ squareBound X r n ω = partialLength X n ω ^ 2 ∨
    r^2 ≤ squareBound X r n ω := by
  classical
  suffices h : (if ∀ i ∈ range (n+1), |partialLength X i ω| ≤ r
      then squareBound X r n ω = partialLength X n ω ^ 2
      else r^2 ≤ squareBound X r n ω) by
    split at h
    · rename_i a; exact Or.inl ⟨fun i hi => a i (mem_range.mpr (by omega)), h⟩
    exact Or.inr h
  induction n with
  | zero => simp [squareBound,partialLength,hr]
  | succ n ih =>
    have recS : partialLength X (n+1) ω = partialLength X n ω + X n ω := sum_range_succ _ _
    have recV : squareBound X r (n+1) ω =
        squareBound X r n ω + (stoppedSlope X r n ω * X n ω + X n ω^2) := sum_range_succ _ _
    rw [recV,stoppedSlope,range_add_one]
    split at ih
    · rename_i a
      rw [ite_eq_left a,ih,recS]
      split
      · ring
      rename_i bad
      have big : ¬ |partialLength X (n+1) ω| ≤ r :=
        fun h => bad (by simpa only [forall_mem_insert] using And.intro h a)
      rw [recS,abs_le] at big
      rcases not_and_or.mp big with l|u
      · nlinarith
      nlinarith
    rename_i a
    rw [ite_eq_right a,ite_eq_right (fun h => a (fun j hj => h j (mem_insert_of_mem hj)))]
    nlinarith [sq_nonneg (X n ω)]

omit [IsProbabilityMeasure μ] in
lemma previous_indep (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (r : ℝ) (n : ℕ) :
    Measurable (stoppedSlope X r n) ∧ IndepFun (stoppedSlope X r n) (X n) μ := by
  classical
  let F (j : ℕ) (x : ↥(range n) → ℝ) := ∑ i ∈ range j,
      if h : i ∈ range n then x ⟨i,h⟩ else 0
  let g (x : ↥(range n) → ℝ) :=
    if ∀ j ∈ range (n+1), |F j x| ≤ r then 2 * F n x else 0
  have mf (j : ℕ) : Measurable (F j) := by
    apply Finset.measurable_sum
    intro i _
    by_cases h : i ∈ range n
    · simp only [dite_eq_left h]; exact measurable_pi_apply _
    simp only [dite_eq_right h]; exact measurable_const
  have mg : Measurable g := by
    apply Measurable.ite _ (measurable_const.mul (mf n)) measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (mf j).abs measurable_const
  let U (ω : Ω) (i : ↥(range n)) := X i.val ω
  have e : stoppedSlope X r n = g ∘ U := by
    funext ω
    have h (j) (hj : j ≤ n) : F j (U ω) = partialLength X j ω := by
      apply sum_congr rfl
      intro i m
      rw [dite_eq_left (show i ∈ range n by simp at m ⊢; omega)]
    have v : (∀ j ∈ range (n+1), |F j (U ω)| ≤ r) ↔
        ∀ j ∈ range (n+1), |partialLength X j ω| ≤ r :=
      forall_congr' fun j => forall_congr' fun hj => by rw [h j (by simp at hj;omega)]
    simp only [stoppedSlope,g,Function.comp_apply,v,h n le_rfl]
  rw [e]
  refine ⟨mg.comp (Measurable.of_eval fun i => meas i.val),?_⟩
  have dep := hi.indepFun_finset (range n) {n} (by simp) meas
  exact dep.comp mg (measurable_pi_apply (⟨n,by simp⟩ : ↥({n} : Finset ℕ)))

/-- `lem:drift` Maximal bound for centered prefix sums. -/
theorem prefix_bound (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (int : ∀ i, Integrable (X i) μ)
    (sq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (center : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v : ℝ) (variance : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ v)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    μ.real {ω | ¬∀ i ≤ n, |partialLength X i ω| ≤ r} ≤ n*v/r^2 := by
  have intB (i) : Integrable (stoppedSlope X r i) μ := by
    refine (integrable_const (2*r)).mono' (previous_indep X meas hi r i).1.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs,stoppedSlope]
    split
    · rename_i h
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (h i (by simp)) (by norm_num)
    rw [abs_zero]; positivity
  have intP (i) : Integrable (fun ω => stoppedSlope X r i ω * X i ω) μ :=
    (previous_indep X meas hi r i).2.integrable_mul (intB i) (int i)
  have intF (i) : Integrable (fun ω => stoppedSlope X r i ω * X i ω + X i ω ^ 2) μ :=
    (intP i).add (sq i)
  have ok : Integrable (squareBound X r n) μ :=
    integrable_finsetSum _ (fun i _ => intF i)
  have nn : 0 ≤ᵐ[μ] squareBound X r n := by
    filter_upwards with ω
    rcases stopped_square X r hr.le n ω with h|h
    · exact h.2.symm ▸ sq_nonneg _
    exact (sq_nonneg _).trans h
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    ((mul_meas_ge_le_integral_of_nonneg nn ok (r^2)).trans ?_)
  · intro ω h
    exact (stopped_square X r hr.le n ω).resolve_left (fun a => h a.1)
  unfold squareBound
  rw [integral_finsetSum _ (fun i _ => intF i)]
  apply le_trans (b := ∑ _ ∈ range n, v) _ (by simp)
  refine sum_le_sum fun i _ => ?_
  rw [integral_add (intP i) (sq i)]
  have h := (previous_indep X meas hi r i).2.integral_mul_eq_mul_integral
    (intB i).aestronglyMeasurable (int i).aestronglyMeasurable
  simp only [Pi.mul_apply,center,mul_zero] at h
  rw [h,zero_add]
  exact variance i

/-- `lem:drift` Uniform control of the prefixes at the chosen radius. -/
theorem length_drift (P : ℕ → Ω → ℕ) (m : ℝ)
    (X : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (int : ∀ i, Integrable (X i) μ)
    (sq : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (center : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (v : ℝ) (variance : ∀ i, (∫ ω, X i ω ^ 2 ∂μ) ≤ v)
    (lengths : ∀ i ω, (P i ω : ℝ) - m*i = partialLength X i ω) :
    ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2 : ℝ) - m*i| ≤ driftRadius p.1 := by
  rw [eventually_highProb]
  have hlim : Tendsto (fun n : ℕ => v * (n:ℝ)^(-(1/100:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/100) |>.comp
      tendsto_natCast_atTop_atTop).const_mul v
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pos : 0 < (n:ℝ) := by positivity
  simp only [lengths]
  refine (prefix_bound X meas hi int sq center v variance n (driftRadius n)
    (by unfold driftRadius; positivity)).trans_eq ?_
  unfold driftRadius
  rw [← Real.rpow_mul_natCast pos.le]
  rw [show -(1/100:ℝ) = 1 - 101/200 * (↑(2:ℕ) : ℝ) by norm_num,
    Real.rpow_sub pos,Real.rpow_one]
  ring

end RelativeBlocksProof
