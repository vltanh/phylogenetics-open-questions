import SupertreeRate.Information

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace SupertreeRate

theorem half_affinity_identity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (hz : Integrable (fun x => Real.exp (z x)) μ)
    (hh : Integrable (fun x => Real.exp (z x / 2)) μ)
    (hn : ∫ x, Real.exp (z x) ∂μ = 1) :
    (∫ x, hellKernel (z x) ∂μ) = 2 - 2 * ∫ x, Real.exp (z x / 2) ∂μ := by
  have heq : (fun x => hellKernel (z x)) =
      (fun x => (Real.exp (z x) - 2 * Real.exp (z x / 2)) + 1) := by
    funext x
    have hs : Real.exp (z x / 2) ^ 2 = Real.exp (z x) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    dsimp [hellKernel]
    nlinarith
  erw [heq, integral_add (hz.sub (hh.const_mul 2)) (integrable_const 1),
    integral_sub hz (hh.const_mul 2), integral_const_mul, hn]
  simp
  ring

theorem half_affinity_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (hz : Integrable (fun x => Real.exp (z x)) μ)
    (hh : Integrable (fun x => Real.exp (z x / 2)) μ)
    (hn : ∫ x, Real.exp (z x) ∂μ = 1) :
    (∫ x, Real.exp (z x / 2) ∂μ) ≤ Real.exp (-(∫ x, hellKernel (z x) ∂μ) / 2) := by
  have hid := half_affinity_identity μ z hz hh hn
  have he := Real.add_one_le_exp (-(∫ x, hellKernel (z x) ∂μ) / 2)
  linarith

theorem half_likelihood_moment_bound {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (z : (i : I) → X i → ℝ)
    (hz : ∀ i, Integrable (fun x => Real.exp (z i x)) (μ i))
    (hh : ∀ i, Integrable (fun x => Real.exp (z i x / 2)) (μ i))
    (hn : ∀ i, ∫ x, Real.exp (z i x) ∂μ i = 1) :
    (∫ x, ∏ i, Real.exp (z i (x i) / 2) ∂Measure.pi μ) ≤
      Real.exp (-(∑ i, ∫ x, hellKernel (z i x) ∂μ i) / 2) := by
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (z i x / 2))]
  calc
    (∏ i, ∫ x, Real.exp (z i x / 2) ∂μ i) ≤
        ∏ i, Real.exp (-(∫ x, hellKernel (z i x) ∂μ i) / 2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact integral_nonneg (fun x => (Real.exp_pos _).le)
      · intro i _
        exact half_affinity_bound (μ i) (z i) (hz i) (hh i) (hn i)
    _ = Real.exp (-(∑ i, ∫ x, hellKernel (z i x) ∂μ i) / 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- A quartet chosen for the candidate is sufficient. Its locus set may depend
    on that quartet; all other information contributions are only nonnegative. -/
theorem information_from_coverage {I Q : Type*} [Fintype I] [DecidableEq I]
    (cover : Q → Finset I) (H distLocal : I → ℝ)
    (m c kappa r : ℝ) (hm : 0 ≤ m) (hc : 0 ≤ c) (hk : 0 ≤ kappa) (hr : 0 ≤ r)
    (hH : ∀ i, 0 ≤ H i) (hd : ∀ i, 0 ≤ distLocal i)
    (hquad : ∀ i, c * distLocal i ^ 2 ≤ H i)
    (hcover : ∀ q, m ≤ (cover q).card)
    (hsep : ∃ q, ∀ i ∈ cover q, kappa * r ≤ distLocal i) :
    m * c * kappa ^ 2 * r ^ 2 ≤ ∑ i, H i := by
  obtain ⟨q, hq⟩ := hsep
  have hterm : ∀ i ∈ cover q, c * (kappa * r) ^ 2 ≤ H i := by
    intro i hi
    have hs := (sq_le_sq₀ (mul_nonneg hk hr) (hd i)).2 (hq i hi)
    exact (mul_le_mul_of_nonneg_left hs hc).trans (hquad i)
  have hsum := Finset.sum_le_sum hterm
  have hsub : (∑ i ∈ cover q, H i) ≤ ∑ i, H i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hH i)
  have hcard := mul_le_mul_of_nonneg_right (hcover q)
    (show 0 ≤ c * (kappa * r) ^ 2 by positivity)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  calc
    m * c * kappa ^ 2 * r ^ 2 = m * (c * (kappa * r) ^ 2) := by ring
    _ ≤ (cover q).card * (c * (kappa * r) ^ 2) := hcard
    _ ≤ ∑ i ∈ cover q, H i := hsum
    _ ≤ ∑ i, H i := hsub

theorem net_escape {Θ J Ω : Type*} [PseudoMetricSpace Θ]
    (net : J → Θ) (truth : Θ) (estimate : Ω → Θ) (score : Ω → Θ → ℝ)
    (epsilon r K eta : ℝ) (hK : 0 ≤ K)
    (hnet : ∀ θ, ∃ j, dist θ (net j) ≤ epsilon)
    (hlip : ∀ x θ θ', |score x θ - score x θ'| ≤ K * dist θ θ')
    (hfit : ∀ x, score x truth - eta ≤ score x (estimate x)) :
    ∀ x, r + epsilon ≤ dist (estimate x) truth →
      ∃ j, r ≤ dist (net j) truth ∧
        -(K * epsilon + eta) ≤ score x (net j) - score x truth := by
  intro x hx
  obtain ⟨j, hj⟩ := hnet (estimate x)
  have htri := dist_triangle (estimate x) (net j) truth
  have hs := (abs_le.mp (hlip x (estimate x) (net j))).2
  have hke := mul_le_mul_of_nonneg_left hj hK
  refine ⟨j, by linarith, ?_⟩
  linarith [hfit x]

theorem markov_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → ℝ) (a B : ℝ)
    (hF : ∀ x, 0 ≤ F x) (hi : Integrable F μ)
    (hmean : ∫ x, F x ∂μ ≤ Real.exp (-B / 2)) :
    μ.real {x | Real.exp (-a / 2) ≤ F x} ≤ Real.exp ((a - B) / 2) := by
  have h := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hF) hi (Real.exp (-a / 2))).trans hmean
  have hc : Real.exp (-a / 2) * Real.exp ((a - B) / 2) = Real.exp (-B / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hc] at h
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h

theorem finite_net_event_bound {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : J → Ω → ℝ) (far : J → Prop)
    (E : Set Ω) (a B : ℝ)
    (hF : ∀ j x, 0 ≤ F j x) (hi : ∀ j, Integrable (F j) μ)
    (hmean : ∀ j, far j → ∫ x, F j x ∂μ ≤ Real.exp (-B / 2))
    (hE : ∀ x ∈ E, ∃ j, far j ∧ Real.exp (-a / 2) ≤ F j x) :
    μ.real E ≤ (Fintype.card J : ℝ) * Real.exp ((a - B) / 2) := by
  let events : J → Set Ω := fun j => {x | far j ∧ Real.exp (-a / 2) ≤ F j x}
  have hsub : E ⊆ ⋃ j, events j := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := hE x hx
    exact Set.mem_iUnion.mpr ⟨j, hj, hxj⟩
  have hsingle : ∀ j, μ.real (events j) ≤ Real.exp ((a - B) / 2) := by
    intro j
    by_cases hj : far j
    · have hm := markov_exp_bound μ (F j) a B (hF j) (hi j) (hmean j hj)
      simpa [events, hj] using hm
    · simp [events, hj, (Real.exp_pos _).le]
  calc
    μ.real E ≤ μ.real (⋃ j, events j) := measureReal_mono hsub
    _ ≤ ∑ j, μ.real (events j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : J, Real.exp ((a - B) / 2) := Finset.sum_le_sum (fun j _ => hsingle j)
    _ = (Fintype.card J : ℝ) * Real.exp ((a - B) / 2) := by simp

/-- This combines the actual product-distribution moment calculation with the
    finite-net escape event. `H` is the literal one-observation Hellinger integral.
    The distance/information premise is supplied by `information_from_coverage`. -/
theorem mle_net_bound {I J Θ : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace Θ]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (z : Θ → (i : I) → X i → ℝ) (net : J → Θ) (truth : Θ)
    (estimate : ((i : I) → X i) → Θ)
    (score : ((i : I) → X i) → Θ → ℝ)
    (epsilon r K eta information : ℝ)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hinfo0 : 0 ≤ information)
    (hnet : ∀ θ, ∃ j, dist θ (net j) ≤ epsilon)
    (hlip : ∀ x θ θ', |score x θ - score x θ'| ≤ K * dist θ θ')
    (hfit : ∀ x, score x truth - eta ≤ score x (estimate x))
    (hscore : ∀ x j, score x (net j) - score x truth = ∑ i, z (net j) i (x i))
    (hz : ∀ j i, Integrable (fun x => Real.exp (z (net j) i x)) (μ i))
    (hh : ∀ j i, Integrable (fun x => Real.exp (z (net j) i x / 2)) (μ i))
    (hn : ∀ j i, ∫ x, Real.exp (z (net j) i x) ∂μ i = 1)
    (hinfo : ∀ j, information * dist (net j) truth ^ 2 ≤
      ∑ i, ∫ x, hellKernel (z (net j) i x) ∂μ i) :
    (Measure.pi μ).real {x | r + epsilon ≤ dist (estimate x) truth} ≤
      (Fintype.card J : ℝ) *
        Real.exp ((K * epsilon + eta - information * r ^ 2) / 2) := by
  let F : J → ((i : I) → X i) → ℝ :=
    fun j x => ∏ i, Real.exp (z (net j) i (x i) / 2)
  apply finite_net_event_bound (Measure.pi μ) F (fun j => r ≤ dist (net j) truth)
    {x | r + epsilon ≤ dist (estimate x) truth} (K * epsilon + eta)
    (information * r ^ 2)
  · intro j x
    exact Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
  · intro j
    exact Integrable.fintype_prod_dep (f := fun i x => Real.exp (z (net j) i x / 2)) (hh j)
  · intro j hj
    have hm := half_likelihood_moment_bound μ (z (net j)) (hz j) (hh j) (hn j)
    have hs := (sq_le_sq₀ hr (dist_nonneg : 0 ≤ dist (net j) truth)).2 hj
    have hrad := mul_le_mul_of_nonneg_left hs hinfo0
    exact hm.trans (Real.exp_le_exp.mpr (by linarith [hinfo j]))
  · intro x hx
    obtain ⟨j, hj, hs⟩ := net_escape net truth estimate score epsilon r K eta hK
      hnet hlip hfit x hx
    refine ⟨j, hj, ?_⟩
    have he := Real.exp_le_exp.mpr (show -(K * epsilon + eta) / 2 ≤
      (score x (net j) - score x truth) / 2 by linarith)
    rw [hscore x j, Finset.sum_div, Real.exp_sum] at he
    exact he

theorem sample_net_substitution (k : ℕ) (L eta information r N : ℝ) (hk : k ≠ 0) :
    N * Real.exp (((k : ℝ) * L * (1 / k) + eta - information * r ^ 2) / 2) =
      likelihoodNetBound N L eta information r := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have he : (k : ℝ) * L * (1 / k) = L := by field_simp [hkR]
  rw [he]
  rfl

end SupertreeRate
