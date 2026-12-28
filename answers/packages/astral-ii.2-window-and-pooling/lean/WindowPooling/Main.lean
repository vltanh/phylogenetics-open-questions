module
public import WindowPooling.Concentration
public import WindowPooling.ReferenceDefs
public import WindowPooling.Limits

@[expose] public section

open WindowPooling Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WindowPoolingProof

/-- `thm:anchor` Theorem 1, perturbing the MSC quartet gap by a per-label error budget. -/
theorem stable_quartet_margin (a b a' b' epsilon : ℝ)
    (ha : |a' - a| ≤ epsilon) (hb : |b' - b| ≤ epsilon) :
    a - b - 2 * epsilon ≤ a' - b' := by
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]

/-- `thm:anchor` Theorem 1, robustness of four-point to a tolerance below half the quartet gap. -/
theorem four_point_anchor_margin (x y u v x' y' u' v' f : ℝ)
    (hf : 0 < f) (hgap : x + y + 2 * f ≤ u + v)
    (hx : |x' - x| ≤ f / 4) (hy : |y' - y| ≤ f / 4)
    (hu : |u' - u| ≤ f / 4) (hv : |v' - v| ≤ f / 4) :
    x' + y' < u' + v' := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).2,(abs_le.mp hu).1,(abs_le.mp hv).1]

/-- `thm:anchor` Theorem 1, shrinking the physical window and increasing its site count. -/
theorem shrinking_window_budget (w : ℕ → ℝ) (L : ℕ → ℕ)
    (H rare f D : ℝ) (hf : 0 < f)
    (hw : Tendsto w atTop (nhds 0)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => windowError (w k) H rare f D (L k)) atTop (nhds rare) := by
  exact window_tendsto w L H rare f D hf hw hL

/-- `thm:anchor` Equation (1), combining the breakpoint, metric-tail and concentration bounds. -/
theorem anchor_error_budget (failure breakpoint metricTail noise w H rare f D : ℝ)
    (L : ℕ) (hFailure : failure ≤ breakpoint + metricTail + noise)
    (hBreakpoint : breakpoint ≤ w * H) (hMetric : metricTail ≤ rare)
    (hNoise : noise ≤ 12 * Real.exp (-(L : ℝ) * f ^ 2 * Real.exp (-(8 * D / 3)) / 8)) :
    failure ≤ windowError w H rare f D L := by
  exact hFailure.trans (add_le_add (add_le_add hBreakpoint hMetric) hNoise)

/-- `thm:anchor` Equation (2), use the MSC margin bound in the two-rival Hoeffding bound. -/
theorem quartet_plurality_bound (m : ℕ) (failure gap Δ ε : ℝ)
    (hε : 2 * ε < Δ) (hgap : Δ - 2 * ε ≤ gap)
    (hfailure : failure ≤ 2 * Real.exp (-(m : ℝ) * gap ^ 2 / 2)) :
    failure ≤ 2 * Real.exp (-(m : ℝ) * (Δ - 2 * ε) ^ 2 / 2) := by
  apply hfailure.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by linarith) hgap 2) (by simp)

/-- `thm:anchor` Section 2, topology mass remains positive after estimation error. -/
theorem species_candidate_positive (p ε q : ℝ) (hε : ε < p) (h : p - ε ≤ q) :
    0 < q := by
  linarith

/-- `thm:anchor` Section 2, strict quartet modes make the eligible species tree uniquely optimal. -/
theorem astral_unique_score {T Q : Type*} [Fintype Q]
    (eligible : Set T) (trueTree : T) (view : T → Q → Vote) (score : Q → Vote → ℕ)
    (hEligible : trueTree ∈ eligible) (hIdentifies : Function.Injective view)
    (hModes : ∀ q j, j ≠ view trueTree q → score q j < score q (view trueTree q)) :
    trueTree ∈ eligible ∧
      ∀ t ∈ eligible, t ≠ trueTree →
        (∑ q, score q (view t q)) < ∑ q, score q (view trueTree q) := by
  refine ⟨hEligible,fun t _ ht => ?_⟩
  have hne : ∃ q, view t q ≠ view trueTree q := by
    by_contra! h
    exact ht (hIdentifies (funext h))
  obtain ⟨q,hq⟩ := hne
  apply Finset.sum_lt_sum _ ⟨q,Finset.mem_univ _,hModes q _ hq⟩
  intro p _
  by_cases h : view t p = view trueTree p
  · rw [h]
  exact (hModes _ _ h).le

/-- `thm:anchor` The Jukes–Cantor mismatch transformation preserves a distance gap. -/
theorem mismatch_lower {x y D : ℝ} (hxy : x ≤ y) (hy : y ≤ D) :
    (y-x)*Real.exp (-(4*D/3)) ≤
    3/4*(1-Real.exp (-(4*y/3))) - 3/4*(1-Real.exp (-(4*x/3))) := by
  exact mismatch_gap hxy hy

/-- `thm:anchor` Concentration conditional on a fixed genealogy, allowing dependence across pairs. -/
theorem mismatch_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℕ} (hL : 0 < L) (X : Fin 6 → Fin L → Ω → ℝ)
    (hi : ∀ r, iIndepFun (X r) μ) (hmeas : ∀ r i, AEMeasurable (X r i) μ)
    (hb : ∀ r i, ∀ᵐ ω ∂μ, X r i ω ∈ Set.Icc (0:ℝ) 1)
    {f D : ℝ} (hf : 0 < f) :
    μ.real {ω | ∃ r, L * (f * Real.exp (-(4*D/3))/4) ≤
      |∑ i, (X r i ω - ∫ z, X r i z ∂μ)|} ≤
      12 * Real.exp (-(L:ℝ) * f^2 * Real.exp (-(8*D/3))/8) := by
  exact site_noise hL X hi hmeas hb hf

/-- `thm:anchor` Hoeffding bound on the event that either rival matches or beats the truth. -/
theorem plurality_failure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 0 < m) (X : Fin 2 → Fin m → Ω → ℝ)
    (hi : ∀ r, iIndepFun (X r) μ) (hmeas : ∀ r i, AEMeasurable (X r i) μ)
    (hb : ∀ r i, ∀ᵐ ω ∂μ, X r i ω ∈ Set.Icc (-1:ℝ) 1)
    {Δ ε : ℝ} (he : ∀ r i, (∫ z, X r i z ∂μ) ≤ -(Δ-2*ε)) (hd : 2*ε < Δ) :
    μ.real {ω | ∃ r, 0 ≤ ∑ i, X r i ω} ≤ 2*Real.exp (-(m:ℝ)*(Δ-2*ε)^2/2) := by
  exact two_rivals hm X hi hmeas hb he (sub_pos.mpr hd)

/-- `thm:pool` The probability of a plurality cone increases strictly under a shift. -/
theorem cone_increasing (μ : Measure (Vote → ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] :
    StrictMono (fun v : ℝ => μ.real {z | max (z 1) (z 2) - z 0 < v}) := by
  exact monotone_cone μ

/-- `thm:pool` Theorem 2, compare the limiting accuracies for a strictly increasing normal cone. -/
theorem local_pooling_comparison (F : ℝ → ℝ) (h g γ : ℝ)
    (hF : StrictMono F) (hh : 0 < h) :
    F (Real.sqrt 6 * h * γ) < F (Real.sqrt 3 * h * g) ↔ Real.sqrt 2 * γ < g := by
  have he : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hF.lt_iff_lt,he,show Real.sqrt 3*Real.sqrt 2*h*γ = Real.sqrt 3*h*(Real.sqrt 2*γ) by ring]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- `thm:pool` Equation (4), the derivative of pooled votes at a species star. -/
theorem pool_derivative (A z : ℝ) :
    HasDerivAt
      (fun θ => pooledProbability A ((1 - A) / 2) z
        ((1 + 2 * θ) / 3) ((1 - θ) / 3) ((1 - θ) / 3))
      ((2 / 3) * ((3 * A - 1) / 3 + 1 / 3 - z)) 0 := by
  let p := fun θ : ℝ => (1+2*θ)/3
  let q := fun θ : ℝ => (1-θ)/3
  have hp : HasDerivAt p (2/3) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_add 1).div_const 3
  have hq : HasDerivAt q (-1/3) 0 := by
    simpa [q] using ((hasDerivAt_id' (0:ℝ)).const_sub 1).div_const 3
  have h := ((((hp.pow 2).const_mul A).add
    (((hq.pow 2).add (hq.pow 2)).const_mul ((1-A)/2))).add
    ((hp.const_mul (1-z)).mul (hp.const_sub 1))).add
    (((hq.const_mul (2*z)).mul hq))
  convert h using 1
  · rfl
  norm_num [p,q]
  ring

/-- `thm:pool` Theorem 2, exact finite equal-budget crossover on the reference emissions. -/
theorem reference_crossover (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    (poolSlope L ^ 2 > 2 * gamma L ^ 2 ↔ L ≤ 6) ∧
    (poolSlope L ^ 2 < 2 * gamma L ^ 2 ↔ 7 ≤ L) := by
  exact (finite_comparisons L hmin hmax).2.2

/-- `thm:pool` Section 3, the single-site pooling multiplier with uniformly randomized ties. -/
theorem one_site_pool : poolSlope 1 = (2 - (35 / 128 : ℚ)) * gamma 1 := by
  exact single_site

/-- `thm:pool` Section 3, abstentions remove the one-site advantage of pooling. -/
theorem one_site_abstention (v : ℝ) (hv : 0 < v ∧ v ≤ 1) :
    Real.sqrt (2 * v - v ^ 2) < Real.sqrt (2 * v) := by
  exact Real.sqrt_lt_sqrt (by nlinarith [hv.1,hv.2]) (by nlinarith [hv.1])

/-- `thm:pool` Theorem 2, the large-segment response loses to the two separate votes. -/
theorem long_segment_splitting (g z : ℕ → ℝ)
    (hg : Tendsto g atTop (nhds 1)) (hz : Tendsto z atTop (nhds 0)) :
    ∀ᶠ L in atTop, (2 * g (2 * L) + 1) / 3 - z L < Real.sqrt 2 * g L := by
  exact eventual_split g z hg hz

/-- `thm:pool` The integer coefficient computes the randomized vote for arbitrary segment lengths. -/
theorem exact_digit (N M : ℕ) (g h i j k : Vote)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    mixedWin N M g h k = (packedWins N M g h i j k : ℚ) / (6*128^(N+M)) := by
  exact packed_fraction N M g h i j k hij hik hjk

/-- `thm:pool` Exact conditional laws of the single and pooled calls under the reference emissions. -/
theorem vote_channels (L : ℕ) (g h k : Vote) :
    (mixedWin L 0 g g k:ℝ) = response (gamma L) g k ∧
    (mixedWin L L g h k:ℝ) = bothCall (gamma (2*L)) (thirdWin L) g h k := by
  exact ⟨clean_law L g k,pooled_law L g h k⟩

/-- `thm:pool` The squared comparisons use positive coefficients. -/
theorem reference_positive (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    0 < gamma L ∧ 0 < poolSlope L := by
  obtain ⟨h₁,h₂,_⟩ := finite_comparisons L hmin hmax
  exact ⟨h₁,h₂⟩

/-- `thm:pool` Finite exponential bounds on single-segment errors and mixed third votes. -/
theorem reference_tails (L : ℕ) :
    (0 ≤ 1-cleanWin L ∧ 1-cleanWin L ≤ 2*(507/512:ℚ)^L) ∧
    (0 ≤ thirdWin L ∧ thirdWin L ≤ ((507/512:ℚ)*(515/512))^L) := by
  exact ⟨clean_tail L,third_tail L⟩

/-- `thm:pool` The explicit reference sequences favor splitting for long segments. -/
theorem reference_eventual :
    ∀ᶠ L in atTop, (poolSlope L:ℝ) < Real.sqrt 2 * (gamma L:ℝ) := by
  have h := long_segment_splitting _ _ clean_limit third_limit
  simpa [poolSlope] using h

/-- `thm:copy` Marginal and null joint probabilities of separate calls. -/
theorem dependent_votes (θ ρ r : ℝ) (i j : Vote) :
    (∑ k, separateLaw θ ρ r i k) = response (θ*r) 0 i ∧
    separateLaw 0 ρ r i j = (1-ρ*r^2)/9 + if i = j then ρ*r^2/3 else 0 := by
  exact ⟨separate_marginal θ ρ r i,star_joint ρ r i j⟩

/-- `thm:copy` Null variance along every contrast. -/
theorem dependent_variance (ρ r : ℝ) (v : Vote → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ j, separateLaw 0 ρ r i j * (v i + v j)^2) =
    2*(1+ρ*r^2)/3 * ∑ i, v i ^ 2 := by
  exact star_variance ρ r v hv

/-- `thm:copy` Exact pooled gaps and local response. -/
theorem dependent_response (θ ρ r z h : ℝ) :
    (poolLaw θ ρ r z 0 - poolLaw θ ρ r z 1 = θ*(copySlope ρ r z + (r-copySlope ρ r z)*θ)) ∧
    Tendsto (fun M : ℕ => Real.sqrt M *
      (poolLaw (h/Real.sqrt M) ρ r z 0 - poolLaw (h/Real.sqrt M) ρ r z 1))
      atTop (nhds (h*copySlope ρ r z)) := by
  exact ⟨exact_gap θ ρ r z,scaled_gap h ρ r z⟩

/-- `thm:copy` Sign criterion for the normal-limit comparison with dependent labels. -/
theorem dependent_comparison (F : ℝ → ℝ) (h ρ a b c : ℝ) (hF : StrictMono F)
    (hh : 0 < h) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    F (Real.sqrt 6 * h * a / Real.sqrt (1+ρ*a^2)) <
      F (Real.sqrt 3 * h * ((1-ρ)*b+ρ*c)) ↔ 0 < advantage ρ a b c := by
  exact copy_local_factor F h ρ a b c hF hh hρ ha hb hc

/-- `thm:copy` In a single region, pooling improves the probability of a correct plurality. -/
theorem one_region_advantage (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15)
    (θ ρ : ℝ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, ∑ j, separateLaw θ ρ (gamma L) i j *
      (((if i = 0 then 1 else 0)+(if j = 0 then 1 else 0))/2)) <
      poolLaw θ ρ (gamma (2*L)) (thirdWin L) 0 := by
  exact single_region_better L hmin hmax θ ρ hθ hρ

/-- `thm:copy` The comparison is strictly increasing in copying and positive at one half. -/
theorem copy_half (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 15) :
    StrictMonoOn (referenceAdvantage L) (Set.Ici 0) ∧ 0 < referenceAdvantage L (1/2) ∧
      (gamma L < poolSlope L ∧ poolSlope L ≤ gamma (2*L)) := by
  exact ⟨reference_strict L hmin hmax,reference_half L hmin hmax,
    finite_improvement L hmin hmax,(dependence_finite L hmin hmax).1⟩

/-- `thm:copy` Positivity throughout the range of copy probabilities for short segments. -/
theorem copy_short (L : ℕ) (hmin : 1 ≤ L) (hmax : L ≤ 6) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    0 < referenceAdvantage L ρ := by
  have hu : L ≤ 15 := by omega
  have h := (reference_crossover L hmin hu).1.mpr hmax
  have hz : 0 < referenceAdvantage L 0 := by
    simp only [referenceAdvantage,advantage,sub_zero,one_mul,zero_mul,add_zero,mul_one,sub_pos]
    exact_mod_cast h
  exact hz.trans_le ((copy_half L hmin hu).1.monotoneOn (Set.mem_Ici.mpr le_rfl) hρ hρ)

/-- `thm:copy` The unique crossing lies strictly between zero and one half. -/
theorem copy_threshold (L : ℕ) (hmin : 7 ≤ L) (hmax : L ≤ 15) :
    ∃ x ∈ Set.Ioo (0:ℝ) (1/2), referenceAdvantage L x = 0 ∧
    ∀ ρ ∈ Set.Icc (0:ℝ) 1, (0 < referenceAdvantage L ρ ↔ x < ρ) ∧
      (referenceAdvantage L ρ < 0 ↔ ρ < x) := by
  exact reference_root L hmin hmax

/-- `thm:copy` Splitting wins for all sufficiently long segments at any fixed copying rate below one. -/
theorem copy_eventual (ρ : ℝ) (hρ : ρ < 1) :
    Tendsto (fun L => referenceAdvantage L ρ) atTop (nhds (ρ-1)) ∧
      ∀ᶠ L in atTop, referenceAdvantage L ρ < 0 := by
  exact ⟨dependence_limit ρ,(dependence_limit ρ).eventually_lt_const (by linarith)⟩

/-- `thm:pool` The binary tree law yields the vote channel and uninformative patterns. -/
theorem reference_emission :
    (∀ g : Vote, ∑ x : Pattern, patternLaw g x = 1) ∧
    (∀ g : Vote, ∀ j : Category,
      (∑ x : Pattern, if category x = j then patternLaw g x else 0) = emission g j) ∧
    (∀ x : Pattern, ∀ g : Vote, patternLaw g x =
      if category x = 0 then patternLaw 0 x else emission g (category x) / 2) := by
  decide +kernel

/-- `thm:copy` The exact root falls strictly inside the tabulated interval. -/
theorem copy_bracket (L : ℕ) (hmin : 7 ≤ L) (hmax : L ≤ 15) :
    ∃ x ∈ Set.Ioo ((lowerTick L : ℝ) / 1000) (((lowerTick L : ℝ) + 1) / 1000),
      referenceAdvantage L x = 0 ∧
      ∀ ρ ∈ Set.Icc (0:ℝ) 1, (0 < referenceAdvantage L ρ ↔ x < ρ) ∧
        (referenceAdvantage L ρ < 0 ↔ ρ < x) := by
  let test (r : ℚ) := ((1-r)*poolSlope L+r*gamma (2*L))^2 * (1+r*gamma L^2) - 2*gamma L^2
  let lo := (lowerTick L:ℚ)/1000
  let hi := ((lowerTick L:ℚ)+1)/1000
  have signs : test lo < 0 ∧ 0 < test hi ∧ hi ≤ 1 := by
    unfold test lo hi
    rw [pooling_fraction,clean_response,clean_response]
    interval_cases L <;> decide +kernel
  have cast (r : ℚ) : referenceAdvantage L r = (test r:ℝ) := by
    unfold referenceAdvantage advantage test
    push_cast
    rfl
  obtain ⟨x,_,zero,cross⟩ := reference_root L hmin hmax
  have l : (lo : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    have : lo ≤ hi := by unfold lo hi; linarith
    exact ⟨by unfold lo; positivity,by exact_mod_cast this.trans signs.2.2⟩
  have u : (hi : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold hi; positivity,by exact_mod_cast signs.2.2⟩
  have low := (cross _ l).2.mp (by rw [cast]; exact_mod_cast signs.1)
  have high := (cross _ u).1.mp (by rw [cast]; exact_mod_cast signs.2.1)
  unfold lo at low
  unfold hi at high
  push_cast at low high
  exact ⟨x,⟨low,high⟩,zero,cross⟩

end WindowPoolingProof
