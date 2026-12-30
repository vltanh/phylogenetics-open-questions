module

public import SparseClades.Greedy
public import SparseClades.Star
public import SparseClades.Sampling

public section
noncomputable section
namespace SparseClades
open SparseCladesChallenge Finset Filter Topology MeasureTheory

variable {α Γ : Type*} [DecidableEq α] [Fintype Γ]
variable {U : Finset α} {S H : Family α} {L : GeneLaw S Γ}
variable {G : Rule α Γ} {τ : ℕ → ℝ}

private theorem value_bounds (f : Test) (x y : Bool) :
    0 ≤ testValue f x y ∧ testValue f x y ≤ 1 := by
  unfold testValue
  split <;> simp

theorem rate_range (U : Finset α) (H : Family α) (L : GeneLaw S Γ) (G : Rule α Γ)
    (τ : ℕ → ℝ) (f : Test) (m : ℕ) :
    0 ≤ rate U H L G τ f m ∧ rate U H L G τ f m ≤ 1 := by
  unfold rate weightedMean
  constructor
  · exact sum_nonneg (fun ω _ => mul_nonneg (sample_nonneg L ω) (value_bounds _ _ _).1)
  · refine le_trans ?_ (sample_unit L m).le
    exact sum_le_sum (fun ω _ => mul_le_of_le_one_right (sample_nonneg L ω) (value_bounds _ _ _).2)

private theorem rate_control (m : ℕ) (hm : 0 < m) (f : Test) (z : Bool)
    (ht : 0 < τ m)
    (correct : ∀ ω : Profile m Γ, l1Error S (observed L ω) (population L) ≤ τ m →
      testValue f (decide (hybrid U S (observed L ω) (τ m) ≠ H)) (decide (G m ω ≠ H)) =
        testValue f false z) :
    |rate U H L G τ f m - testValue f false z| ≤
      S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
  let w : Profile m Γ → ℝ := fun ω => sampleWeight L ω
  let x : Profile m Γ → ℝ := fun ω =>
    testValue f (decide (hybrid U S (observed L ω) (τ m) ≠ H)) (decide (G m ω ≠ H))
  let y := testValue f false z
  let err : Profile m Γ → ℝ := fun ω => l1Error S (observed L ω) (population L)
  have point (ω : Profile m Γ) : |w ω * (x ω - y)| ≤ w ω * (err ω)^2 / (τ m)^2 := by
    have hw : 0 ≤ w ω := sample_nonneg L ω
    rw [abs_mul,abs_of_nonneg hw, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hw
    by_cases h : err ω ≤ τ m
    · have eq : x ω = y := correct ω h
      rw [eq, sub_self, abs_zero]
      positivity
    · have gap : (τ m)^2 ≤ (err ω)^2 := by
        exact pow_le_pow_left₀ ht.le (le_of_not_ge h) 2
      refine le_trans ?_ ((one_le_div (by positivity : 0 < (τ m)^2)).mpr gap)
      have h1 : 0 ≤ x ω ∧ x ω ≤ 1 := value_bounds _ _ _
      have h2 : 0 ≤ y ∧ y ≤ 1 := value_bounds _ _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have sub : rate U H L G τ f m - y = ∑ ω, w ω * (x ω - y) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    have unit : ∑ ω, w ω = 1 := sample_unit L m
    rw [unit, one_mul]
    rfl
  rw [sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun ω _ => point ω)).trans ?_)
  rw [← sum_div, ← div_div, mul_div_assoc]
  exact div_le_div_of_nonneg_right (table_second_moment L m hm) (sq_nonneg _)

theorem finite_comparison (m : ℕ) (hm : 0 < m) (f : Test) (z : Bool)
    (ht : 0 < τ m) (hs : Signal U S H (population L) (τ m))
    (hz : Side S H (population L) z (τ m)) (hg : Valid L G) :
    |rate U H L G τ f m - testValue f false z| ≤
      S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
  apply rate_control _ hm _ _ ht
  intro ω herr
  obtain ⟨hy, gr⟩ := joint_recovery hs hz herr (hg m ω)
  simp only [hy,gr,ne_eq,not_true_eq_false,decide_false]

theorem finite_hybrid (m : ℕ) (hm : 0 < m) (ht : 0 < τ m)
    (hs : Signal U S H (population L) (τ m)) (f : Test) (hf : ∀ y, f false y = false) :
    rate U H L G τ f m ≤ S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
  have h : |rate U H L G τ f m - testValue f false false| ≤
      S.card * meanSize L / ((m : ℝ) * (τ m)^2) := by
    apply rate_control _ hm _ _ ht
    intro ω herr
    have hy := hybrid_recovery hs herr
    simp [hy,testValue,hf]
  simpa [testValue,hf] using (abs_le.mp h).2

theorem independent_limit (f : Test) (hf : ∀ y, f false y = false)
    (h : Signal U S H (population L) 0) (ht : Schedule τ) :
    Tendsto (rate U H L G τ f) atTop (𝓝 0) := by
  have limit : Tendsto (fun m : ℕ => S.card * meanSize L / ((m : ℝ) * (τ m)^2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht.large
  apply squeeze_zero' (Eventually.of_forall fun m => (rate_range U H L G τ f m).1) _ limit
  filter_upwards [signal_eventually h τ ht.small,ht.pos,eventually_gt_atTop 0] with m hs hτ hm
  exact finite_hybrid m hm hτ hs f hf

theorem star_consistency (h : StarModel U S H (population L)) (ht : Schedule τ) :
    Tendsto (rate U H L G τ hybridError) atTop (𝓝 0) := by
  exact independent_limit _ (fun _ => rfl) (star_signal h) ht

theorem comparison_limit (f : Test) (h : Regular U S H (population L)) (ht : Schedule τ)
    (hg : Valid L G) :
    Tendsto (rate U H L G τ f) atTop
      (𝓝 (testValue f false (zone S H (population L)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have limit : Tendsto (fun m : ℕ => S.card * meanSize L / ((m : ℝ) * (τ m)^2))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht.large
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ limit
  filter_upwards [regular_eventually h τ ht.small,ht.pos,eventually_gt_atTop 0] with m hs hτ hm
  rw [Real.norm_eq_abs]
  exact finite_comparison m hm f _ hτ hs.1 hs.2 hg

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
variable {T : Θ → Family α} {Q : Θ → GeneLaw S Γ}

theorem integrated_limit (f : Test) (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ f) atTop
      (𝓝 (∫ t, testValue f false (zone S (T t) (population (Q t))) ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) meas
    (integrable_const _) ?_ ?_
  · intro m
    exact Eventually.of_forall fun t => by
      have hr := rate_range U (T t) (Q t) G τ f m
      rw [Real.norm_of_nonneg hr.1]
      exact hr.2
  exact h.mono fun _ ht' => comparison_limit f ht'.1 ht ht'.2

theorem predictive_comparison (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    Tendsto (averageRate ν U T Q G τ hybridError) atTop (𝓝 0) ∧
    Tendsto (averageRate ν U T Q G τ greedyError) atTop (𝓝 (zoneMass ν T Q)) ∧
    Tendsto (averageRate ν U T Q G τ win) atTop (𝓝 (zoneMass ν T Q)) ∧
    Tendsto (averageRate ν U T Q G τ loss) atTop (𝓝 0) := by
  have all := fun f => integrated_limit f ht h (meas f)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [testValue, hybridError] using all hybridError
  · exact all greedyError
  · simpa [testValue, win, zoneMass] using all win
  · simpa [testValue, loss] using all loss

theorem strict_improvement (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν)
    (positive : 0 < zoneMass ν T Q) :
    (∀ᶠ m in atTop, averageRate ν U T Q G τ hybridError m <
      averageRate ν U T Q G τ greedyError m) ∧
    Tendsto (fun m => averageRate ν U T Q G τ win m /
      (averageRate ν U T Q G τ win m + averageRate ν U T Q G τ loss m)) atTop (𝓝 1) := by
  obtain ⟨a,b,c,d⟩ := predictive_comparison ht h meas
  refine ⟨a.eventually_lt b positive, ?_⟩
  simpa [positive.ne', Pi.div_def, Pi.add_def] using c.div (c.add d) (by simpa using positive.ne')

theorem majority_criterion (ht : Schedule τ)
    (h : ∀ᵐ t ∂ν, Regular U S (T t) (population (Q t)) ∧ Valid (Q t) G)
    (meas : ∀ f m, AEStronglyMeasurable (fun t => rate U (T t) (Q t) G τ f m) ν) :
    (1/2 < zoneMass ν T Q → ∀ᶠ m in atTop, 1/2 < averageRate ν U T Q G τ win m) ∧
    (zoneMass ν T Q < 1/2 → ∀ᶠ m in atTop, averageRate ν U T Q G τ greedyError m < 1/2) := by
  obtain ⟨_,b,c,_⟩ := predictive_comparison ht h meas
  exact ⟨fun h' => c.eventually_const_lt h', fun h' => b.eventually_lt_const h'⟩

end SparseClades
