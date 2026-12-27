module

public import CSMCConcentration.Defs

@[expose] public section

namespace CSMCConcentration

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

theorem propagated_bounded (d : Model S) (j : ℕ) (f : S → ℝ) (M B : ℝ)
    (hf : Bounded f M) (hw : ∀ x y, 0 ≤ d.weight j x y ∧ d.weight j x y ≤ B) :
    Bounded (Q d j f) (B*M) := by
  intro x
  have := d.markov j
  have hBound : ∀ y, ‖d.weight j x y * f y‖ ≤ B*M := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x y).1]
    exact mul_le_mul (hw x y).2 (hf y) (abs_nonneg _) ((hw x y).1.trans (hw x y).2)
  simpa [Q, applyKernel, Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := d.proposal j x)
      (Filter.Eventually.of_forall hBound))

theorem semigroup_bounded (d : Model S) (R n j : ℕ) (f : S → ℝ) (M B : ℝ)
    (hf : Bounded f M) (hw : BoundedWeights d R B) (hRank : j+n ≤ R) :
    Bounded (semigroup d n j f) (M*B^n) := by
  induction n generalizing j with
  | zero => simpa [semigroup] using hf
  | succ n ih =>
    have hInner := ih (j+1) (by omega)
    have hApply := propagated_bounded d j (semigroup d n (j+1) f) (M*B^n) B hInner
      (hw j (by omega))
    simpa [semigroup, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hApply

omit [MeasurableSpace Ω] in
theorem estimate_mass_bounds (d : Model S) (a : Draws S Ω) (N R r : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hw : BoundedWeights d R B) (hr : r ≤ R) (ω : Ω) :
    0 ≤ estimate d a N r one ω ∧ estimate d a N r one ω ≤ B^r := by
  induction r with
  | zero => simp [estimate, one]
  | succ r ih =>
    obtain ⟨hNonneg, hUpper⟩ := ih (by omega)
    let weights (i : Fin (N+1)) := d.weight r (a.parent N r i ω) (a.child N r i ω)
    let K : ℝ := (N : ℝ) + 1
    have hK : 0 < K := by positivity
    have hSum₀ : 0 ≤ ∑ i, weights i :=
      Finset.sum_nonneg fun i _ => (hw r (by omega) _ _).1
    have hSum₁ : (∑ i, weights i) ≤ K*B := by
      calc
        _ ≤ ∑ _i : Fin (N+1), B := Finset.sum_le_sum fun i _ => (hw r (by omega) _ _).2
        _ = _ := by simp [K, nsmul_eq_mul]
    change 0 ≤ estimate d a N r one ω * (∑ i, weights i * one _) / K ∧
      estimate d a N r one ω * (∑ i, weights i * one _) / K ≤ B^(r+1)
    simp only [one, mul_one]
    constructor
    · exact div_nonneg (mul_nonneg hNonneg hSum₀) hK.le
    · apply (div_le_iff₀ hK).2
      calc
        _ ≤ B^r * (K*B) := mul_le_mul hUpper hSum₁ hSum₀ (pow_nonneg hB _)
        _ = _ := by rw [pow_succ]; ring

omit [MeasurableSpace Ω] in
theorem estimate_relative_bound (d : Model S) (a : Draws S Ω) (N R r : ℕ) (B M : ℝ)
    (f : S → ℝ) (hB : 0 ≤ B) (hw : BoundedWeights d R B)
    (hr : r ≤ R) (hb : Bounded f M) (ω : Ω) :
    |estimate d a N r f ω| ≤ M * estimate d a N r one ω := by
  cases r with
  | zero => simpa [estimate, one] using hb d.initial
  | succ r =>
    let w (i : Fin (N+1)) := d.weight r (a.parent N r i ω) (a.child N r i ω)
    let F (i : Fin (N+1)) := f (a.child N r i ω)
    let mass := estimate d a N r one ω
    let K : ℝ := (N : ℝ)+1
    have hMass : 0 ≤ mass := (estimate_mass_bounds d a N R r B hB hw (by omega) ω).1
    have hK : 0 < K := by positivity
    have hW (i : Fin (N+1)) : 0 ≤ w i := (hw r (by omega) _ _).1
    have hSum : |∑ i, w i * F i| ≤ M * ∑ i, w i := by
      calc
        _ ≤ ∑ i, |w i * F i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, M * w i := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hW i), mul_comm M]
          exact mul_le_mul_of_nonneg_left (hb _) (hW i)
        _ = _ := (Finset.mul_sum _ _ _).symm
    change |mass * (∑ i, w i * F i)/K| ≤ M * (mass * (∑ i, w i * one _) / K)
    rw [abs_div, abs_mul, abs_of_nonneg hMass, abs_of_pos hK]
    simp only [one, mul_one]
    calc
      _ ≤ mass * (M*∑ i, w i) / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hMass) hK.le
      _ = _ := by ring

theorem semigroup_snoc (d : Model S) (n j : ℕ) (f : S → ℝ) :
    semigroup d (n+1) j f = semigroup d n j (Q d (j+n) f) := by
  induction n generalizing j with
  | zero => simp [semigroup]
  | succ n ih =>
    change Q d j (semigroup d (n+1) (j+1) f) =
      Q d j (semigroup d n (j+1) (Q d (j+(n+1)) f))
    rw [ih (j+1)]
    rw [show j+1+n = j+(n+1) by omega]

omit [MeasurableSpace Ω] in
theorem propagation_telescope (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (ω : Ω) :
    estimate d a N R f ω - exactValue d R f =
      ∑ r ∈ Finset.range R,
        let g := semigroup d (R-(r+1)) (r+1) f
        estimate d a N (r+1) g ω - estimate d a N r (Q d r g) ω := by
  let v (r : ℕ) := estimate d a N r (semigroup d (R-r) r f) ω
  have hTerm (r : ℕ) (hr : r ∈ Finset.range R) :
      estimate d a N r (Q d r (semigroup d (R-(r+1)) (r+1) f)) ω = v r := by
    have h : R-r = (R-(r+1))+1 := by simp only [Finset.mem_range] at hr; omega
    change _ = estimate d a N r (semigroup d (R-r) r f) ω
    rw [h, semigroup]
  simp_rw [← show v R = estimate d a N R f ω by simp [v, semigroup],
    ← show v 0 = exactValue d R f by simp [v, estimate, exactValue]]
  rw [← Finset.sum_range_sub (f := v) R]
  exact Finset.sum_congr rfl fun r hr => by rw [hTerm r hr]

theorem rank_marginal_law (μ : Measure Ω) (d : Model S) (a : Draws S Ω) (R N r : ℕ)
    (hs : MultinomialDraws μ d a R) (hr : r < R) (i : Fin (N+1))
    (g : S → S → ℝ) (hg : Measurable (Function.uncurry g))
    (hBound : ∃ C : ℝ, ∀ x y, |g x y| ≤ C)
    (A : Set Ω) (hA : @MeasurableSet Ω (a.past N r) A)
    (hMass : ∀ ω ∈ A, 0 < estimate d a N r one ω) :
    (∫ ω in A, g (a.parent N r i ω) (a.child N r i ω) ∂μ) =
      ∫ ω in A, estimate d a N r (applyKernel d r g) ω / estimate d a N r one ω ∂μ := by
  let tests (j : Fin (N+1)) : S → S → ℝ := if j = i then g else fun _ _ => 1
  have hMeas (j : Fin (N+1)) : Measurable (Function.uncurry (tests j)) := by
    by_cases h : j = i
    · simpa [tests, h] using hg
    · rw [show tests j = (fun _ _ => 1) by simp [tests, h]]
      exact measurable_const
  have hSupp (j : Fin (N+1)) : ∃ C : ℝ, ∀ x y, |tests j x y| ≤ C := by
    by_cases h : j = i
    · simpa [tests, h] using hBound
    · exact ⟨1, fun x y => by simp [tests, h]⟩
  have hsInt := hs.2.2.2 N r hr tests hMeas hSupp A hA hMass
  have hOne : applyKernel d r (fun _ _ => 1) = one := by
    funext x
    have := d.markov r
    simp [applyKernel, one]
  have hLeft (ω : Ω) : (∏ j, tests j (a.parent N r j ω) (a.child N r j ω)) =
      g (a.parent N r i ω) (a.child N r i ω) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [tests, hj]) (by simp)]
    simp [tests]
  have hRight (ω : Ω) (hω : ω ∈ A) :
      (∏ j, estimate d a N r (applyKernel d r (tests j)) ω / estimate d a N r one ω) =
      estimate d a N r (applyKernel d r g) ω / estimate d a N r one ω := by
    rw [Finset.prod_eq_single i]
    · simp [tests]
    · intro j _ hj
      simp [tests, hj, hOne, (hMass ω hω).ne']
    · simp
  simp_rw [hLeft] at hsInt
  refine hsInt.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (hs.1 N r _ hA)] with ω hω
  exact hRight ω hω

theorem normalized_error (denominator exactMass estimate numerator target t : ℝ)
    (hMass : 0 < exactMass) (hGood : |denominator-exactMass| < exactMass/2)
    (ht : 0 ≤ t) (hDeviation : t ≤ |estimate/denominator - target|)
    (hCentered : numerator = estimate - target*denominator) :
    t*exactMass/2 ≤ |numerator| := by
  have hDen : exactMass/2 < denominator := by
    have h := (abs_lt.mp hGood).1
    linarith
  have hPositive : 0 < denominator := by linarith
  have hEq : estimate/denominator-target = numerator/denominator := by
    rw [hCentered, sub_div, mul_div_cancel_right₀ _ hPositive.ne']
  have hScale : t*denominator ≤ |numerator| := by
    rwa [hEq, abs_div, abs_of_pos hPositive, le_div_iff₀ hPositive] at hDeviation
  exact (by
    calc t * exactMass / 2 = t * (exactMass/2) := by ring
         _ ≤ t * denominator := mul_le_mul_of_nonneg_left hDen.le ht
         _ ≤ |numerator| := hScale)

omit [MeasurableSpace Ω] in
theorem estimate_centered (d : Model S) (a : Draws S Ω) (N r : ℕ) (f : S → ℝ)
    (c : ℝ) (ω : Ω) :
    estimate d a N r (fun x => f x-c) ω =
      estimate d a N r f ω - c*estimate d a N r one ω := by
  cases r with
  | zero => simp [estimate, one]
  | succ r =>
    simp only [estimate, one, mul_one, mul_sub, Finset.sum_sub_distrib, mul_comm _ c,
      ← Finset.mul_sum]
    ring

theorem posterior_tail_decomposition (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hMass : 0 < exactValue d R one) :
    μ.real {ω | t ≤ |posteriorEstimate d a N R f ω-posterior d R f|} ≤
      μ.real {ω | exactValue d R one/2 ≤ |estimate d a N R one ω-exactValue d R one|} +
      μ.real {ω | t*exactValue d R one/2 ≤
        |estimate d a N R (fun x => f x-posterior d R f) ω|} := by
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases h : exactValue d R one/2 ≤ |estimate d a N R one ω-exactValue d R one|
  · exact Or.inl h
  · exact Or.inr (normalized_error _ _ _ _ _ _ hMass (lt_of_not_ge h) ht hω
      (estimate_centered d a N R f (posterior d R f) ω))

theorem subgaussian_absolute_tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (c : ℝ≥0) (hX : HasSubgaussianMGF X c μ) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t^2/(2*c)) := by
  have hSet : {ω | t ≤ |X ω|} = {ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω} := by
    ext ω
    simp [le_abs]
  calc
    _ = μ.real ({ω | t ≤ X ω} ∪ {ω | t ≤ (-X) ω}) := by rw [hSet]
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith [hX.measure_ge_le ht, hX.neg.measure_ge_le ht]

theorem conditional_increment_tail [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (Y : ℕ → Ω → ℝ) (c : ℝ≥0) (R : ℕ)
    (hAdapted : StronglyAdapted ℱ Y) (hZero : HasSubgaussianMGF (Y 0) c μ)
    (hIncrements : ∀ i < R-1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) c μ)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ Finset.range R, Y i ω|} ≤
      2 * Real.exp (-t^2/(2*((R : ℝ)*c))) := by
  have hSum := HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF
    (cY := fun _ => c) hAdapted hZero R hIncrements
  simpa [nsmul_eq_mul] using subgaussian_absolute_tail μ _ _ hSum t ht

theorem conditional_particle_tail [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (d : Model S) (a : Draws S Ω) (N R : ℕ) (f : S → ℝ) (M B : ℝ)
    (Y : ℕ → Ω → ℝ) (c : ℝ≥0) (hc : (c : ℝ) = M^2*B^(2*R)/((N : ℝ)+1))
    (hSteps : ∀ r < R, ∀ ω,
      let g := semigroup d (R-(r+1)) (r+1) f
      Y r ω = estimate d a N (r+1) g ω - estimate d a N r (Q d r g) ω)
    (hAdapted : StronglyAdapted ℱ Y) (hZero : HasSubgaussianMGF (Y 0) c μ)
    (hIncrements : ∀ i < R-1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i+1)) c μ)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |estimate d a N R f ω - exactValue d R f|} ≤
      2 * Real.exp (-(((N : ℝ)+1)*t^2)/(2*R*M^2*B^(2*R))) := by
  have hEq (ω : Ω) :
      (∑ i ∈ Finset.range R, Y i ω) = estimate d a N R f ω - exactValue d R f := by
    rw [propagation_telescope]
    exact Finset.sum_congr rfl fun r hr => hSteps r (Finset.mem_range.mp hr) ω
  have h := conditional_increment_tail μ ℱ Y c R hAdapted hZero hIncrements t ht
  simp_rw [hEq] at h
  rw [hc] at h
  convert h using 1
  congr 2
  ring_nf
  rw [inv_inv]
  ring

theorem almost_sure_from_summable_tails (μ : Measure Ω) (X : ℕ → Ω → ℝ) (v : ℝ)
    (hTail : ∀ t : ℝ, 0 < t → (∑' N, μ {ω | t ≤ |X N ω - v|}) ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun N => X N ω) atTop (nhds v) := by
  have hEvent : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ N in atTop, |X N ω - v| < 1 / ((j : ℝ)+1) :=
    ae_all_iff.mpr fun j => by
      simpa only [Set.mem_ofPred_eq, not_le] using
        (ae_eventually_notMem (hTail (1/((j : ℝ)+1)) (by positivity)))
  filter_upwards [hEvent] with ω hω
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω j)
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using (hN n hn).trans hj⟩

theorem independent_batch_variance (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ℕ)
    (X : Fin (N+1) → Ω → ℝ) (v Z : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hV : ∀ i, variance (X i) μ = v)
    (hInd : ∀ i j, i ≠ j → IndepFun (X i) (X j) μ) :
    variance (fun ω => Z * (∑ i, X i ω) / ((N : ℝ)+1)) μ =
      Z^2*v / ((N : ℝ)+1) := by
  let K : ℝ := (N : ℝ)+1
  have hK : K ≠ 0 := ne_of_gt (by positivity)
  have hMean : (fun ω => Z * (∑ i, X i ω) / K) =
      fun ω => Z/K * (∑ i, X i) ω := by
    funext ω
    simp only [Finset.sum_apply]
    ring
  have hVar : variance (∑ i, X i) μ = K*v := by
    rw [IndepFun.variance_sum (s := Finset.univ) (fun i _ => hX i)
      (fun i _ j _ h => hInd i j h)]
    simp [hV, K, nsmul_eq_mul]
  change variance (fun ω => Z * (∑ i, X i ω) / K) μ = Z^2*v/K
  rw [hMean, variance_const_mul, hVar]
  field_simp [hK]

end CSMCConcentration
