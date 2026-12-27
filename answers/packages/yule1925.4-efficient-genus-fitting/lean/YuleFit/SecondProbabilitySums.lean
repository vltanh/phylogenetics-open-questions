module
public import YuleFit.LogBounds
public import YuleFit.PolynomialMoments
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology BigOperators
open Filter

lemma probability_geometric_explicit (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (k : ℕ) :
    ‖prob a θ k‖ ≤ (1+θ)*(1-a)^k := by
  have expr : prob a θ k=tailAtom a θ k+θ*shapeLogIntegral a θ 0 k := by
    simp only [prob,tailAtom,shapeLogIntegral,pow_zero,mul_one]
  rw [expr]
  calc
    _ ≤ ‖tailAtom a θ k‖+‖θ*shapeLogIntegral a θ 0 k‖ := norm_add_le _ _
    _ = a^(θ+1)*(1-a)^k+θ*‖shapeLogIntegral a θ 0 k‖ := by
      simp only [tailAtom,norm_mul,norm_pow,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),
        Real.norm_of_nonneg (sub_pos.mpr hb).le,Real.norm_of_nonneg hθ.le]
    _ ≤ 1*(1-a)^k+θ*(((1-a)*|Real.log a|^0)*(1-a)^k) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (Real.rpow_le_one ha.le hb.le (by linarith)) (by positivity)
      · exact mul_le_mul_of_nonneg_left (shape_log_integral_explicit a θ ha hb hθ.le 0 k) hθ.le
    _ ≤ 1*(1-a)^k+θ*(1*(1-a)^k) := by
      simp only [pow_zero,mul_one]
      gcongr
      linarith
    _ = _ := by ring

lemma unnormalize_derivative_bound {x p C : ℝ} (hp : p ≠ 0) (hC : 0 ≤ C) (b : ‖x/p‖ ≤ C) :
    ‖x‖ ≤ C*‖p‖ := by
  have eq : x=(x/p)*p := by field_simp
  calc
    ‖x‖=‖x/p‖*‖p‖ := by conv_lhs => rw [eq,norm_mul]
    _ ≤ C*‖p‖ := mul_le_mul_of_nonneg_right b (norm_nonneg _)

lemma probability_second_uniform_envelope (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1), ∀ k : ℕ, ∀ i j,
      ‖probabilitySecond q k i j‖ ≤ C*((k+1:ℝ)^2*(1-a/2)^k) := by
  obtain ⟨C,hC,b⟩ := probability_tensors_locally_bounded a θ ha hb hθ
  refine ⟨C*(θ+2),by positivity,fun q hq k i j => ?_⟩
  have q0 : 0 < q.1 := by have := hq.1.1; linarith
  have q1 : q.1 < 1 := by have := hq.1.2; linarith
  have qθ : 0 < q.2 := by have := hq.2.1; linarith
  have pbound : ‖prob q.1 q.2 k‖ ≤ (θ+2)*(1-a/2)^k := by
    calc
      _ ≤ (1+q.2)*(1-q.1)^k := probability_geometric_explicit q.1 q.2 q0 q1 qθ k
      _ ≤ (θ+2)*(1-a/2)^k :=
        mul_le_mul (by linarith [hq.2.2])
          (pow_le_pow_left₀ (sub_pos.mpr q1).le (by linarith [hq.1.1]) k) (by positivity) (by positivity)
  calc
    _ ≤ (C*(k+1:ℝ)^2)*‖prob q.1 q.2 k‖ := unnormalize_derivative_bound
      (prob_positive_core _ _ q0 q1 qθ k).ne' (by positivity) ((b q hq k).2.1 i j)
    _ ≤ (C*(k+1:ℝ)^2)*((θ+2)*(1-a/2)^k) := mul_le_mul_of_nonneg_left pbound (by positivity)
    _ = _ := by ring

lemma probability_partial_summable (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (i : Fin 2) :
    Summable (fun k => probabilityPartial (a,θ) k i) := by
  have hs := weighted_partial_summable a θ ha hb hθ (fun _ => 1) (growth_const 1)
  fin_cases i
  · change Summable (fun k => partialA a θ k)
    simpa only [one_mul] using hs.1
  · change Summable (fun k => partialShape a θ k)
    simpa only [one_mul] using hs.2

lemma probability_second_sum (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ) (i j : Fin 2) :
    (∑' k,probabilitySecond (a,θ) k i j)=0 := by
  obtain ⟨C,hC,b⟩ := probability_second_uniform_envelope a θ ha hb hθ
  let U := Set.Ioo (a/2) ((a+1)/2) ×ˢ Set.Ioo (θ/2) (θ+1)
  let f : ℕ → (ℝ × ℝ) → ℝ := fun k q => probabilityPartial q k j
  let df := fun k q => fderiv ℝ (f k) q
  have hU : (a,θ) ∈ U := ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have dbound : ∀ k q, q ∈ U → ‖df k q‖ ≤ (2*C)*((k+1:ℝ)^2*(1-a/2)^k) := by
    intro k q hq
    have q0 : 0 < q.1 := by have := hq.1.1; linarith
    have q1 : q.1 < 1 := by have := hq.1.2; linarith
    have qθ : 0 < q.2 := by have := hq.2.1; linarith
    calc
      _ ≤ 2*(C*((k+1:ℝ)^2*(1-a/2)^k)) := by
        apply pair_clm_norm_le_of_axis
        intro l
        dsimp [df,f]
        rw [probability_partial_fderiv q.1 q.2 q0 q1 qθ k l j]
        exact b q ⟨⟨hq.1.1.le,hq.1.2.le⟩,hq.2.1.le,hq.2.2.le⟩ k l j
      _ = _ := by ring
  have summableBound := (geometric_shifted_power_summable (a/2) (by linarith) (by linarith) 2).mul_left (2*C)
  have derivative : HasFDerivAt (fun q => ∑' k,f k q) (∑' k,df k (a,θ)) (a,θ) := by
    apply hasFDerivAt_tsum_of_isPreconnected summableBound
      (isOpen_Ioo.prod isOpen_Ioo) (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (s := U) (x₀ := (a,θ))
    · intro k q hq
      exact (probability_partial_contDiffAt 1 q.1 q.2 (by have := hq.1.1; linarith)
        (by have := hq.1.2; linarith) (by have := hq.2.1; linarith) k j).differentiableAt_one.hasFDerivAt
    · exact dbound
    · exact hU
    · exact probability_partial_summable a θ ha hb hθ j
    · exact hU
  have constant : HasFDerivAt (fun _ : ℝ × ℝ => (0:ℝ)) (∑' k,df k (a,θ)) (a,θ) := by
    apply derivative.congr_of_eventuallyEq
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
    dsimp [f]
    fin_cases j
    · exact (total_cutoff_sum q.1 q.2 hq.1.1 hq.1.2 hq.2).symm
    · exact (total_shape_sum q.1 q.2 hq.1.1 hq.1.2 hq.2).symm
  have eqzero : (∑' k,df k (a,θ))=0 := constant.unique (hasFDerivAt_const 0 (a,θ))
  have dsummable : Summable (fun k => df k (a,θ)) :=
    Summable.of_norm_bounded summableBound (fun k => dbound k (a,θ) hU)
  have eq : (∑' k,(df k (a,θ)) (pairAxis i))=0 := by
    have mapped := (ContinuousLinearMap.apply ℝ ℝ (pairAxis i)).map_tsum dsummable
    simpa only [eqzero,map_zero,ContinuousLinearMap.apply_apply] using mapped.symm
  convert eq using 1
  apply tsum_congr
  intro k
  exact (probability_partial_fderiv a θ ha hb hθ k i j).symm

end YuleFit
