module
public import YuleFit.LogTensors
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma log_second_polynomial_bound (q : ℝ × ℝ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (b1 : ∀ i, ‖logPartial q k i‖ ≤ C*(k+1:ℝ))
    (b2 : ∀ i j, ‖probabilitySecond q k i j/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)^2)
    (i j : Fin 2) : ‖logSecond q k i j‖ ≤ (C+C^2)*(k+1:ℝ)^2 := by
  unfold logSecond
  calc
    _ ≤ ‖probabilitySecond q k i j/prob q.1 q.2 k‖+‖logPartial q k i*logPartial q k j‖ := norm_sub_le _ _
    _ ≤ C*(k+1:ℝ)^2+(C*(k+1:ℝ))*(C*(k+1:ℝ)) := by
      rw [norm_mul]
      exact add_le_add (b2 i j) (mul_le_mul (b1 i) (b1 j) (norm_nonneg _) (by positivity))
    _ = _ := by ring

lemma log_third_polynomial_bound (q : ℝ × ℝ) (k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (b1 : ∀ i, ‖logPartial q k i‖ ≤ C*(k+1:ℝ))
    (b2 : ∀ i j, ‖probabilitySecond q k i j/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)^2)
    (b3 : ∀ i j l, ‖probabilityThird q k i j l/prob q.1 q.2 k‖ ≤ C*(k+1:ℝ)^3)
    (i j l : Fin 2) : ‖logThird q k i j l‖ ≤ (C+3*C^2+2*C^3)*(k+1:ℝ)^3 := by
  have mixed (r s u : Fin 2) :
      ‖(probabilitySecond q k r s/prob q.1 q.2 k)*logPartial q k u‖ ≤ C^2*(k+1:ℝ)^3 := by
    rw [norm_mul]
    calc
      _ ≤ (C*(k+1:ℝ)^2)*(C*(k+1:ℝ)) := mul_le_mul (b2 r s) (b1 u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have triple : ‖2*logPartial q k i*logPartial q k j*logPartial q k l‖ ≤ 2*C^3*(k+1:ℝ)^3 := by
    simp only [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ 2*(C*(k+1:ℝ))*(C*(k+1:ℝ))*(C*(k+1:ℝ)) := by
        gcongr
        · exact b1 i
        · exact b1 j
        · exact b1 l
      _ = _ := by ring
  have sum : ‖(probabilitySecond q k i j/prob q.1 q.2 k)*logPartial q k l+
      (probabilitySecond q k i l/prob q.1 q.2 k)*logPartial q k j+
      (probabilitySecond q k j l/prob q.1 q.2 k)*logPartial q k i‖ ≤ 3*C^2*(k+1:ℝ)^3 := by
    calc
      _ ≤ (‖(probabilitySecond q k i j/prob q.1 q.2 k)*logPartial q k l‖+
        ‖(probabilitySecond q k i l/prob q.1 q.2 k)*logPartial q k j‖)+
        ‖(probabilitySecond q k j l/prob q.1 q.2 k)*logPartial q k i‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (C^2*(k+1:ℝ)^3+C^2*(k+1:ℝ)^3)+C^2*(k+1:ℝ)^3 :=
        add_le_add (add_le_add (mixed i j l) (mixed i l j)) (mixed j l i)
      _ = _ := by ring
  unfold logThird
  calc
    _ ≤ ‖probabilityThird q k i j l/prob q.1 q.2 k-
      ((probabilitySecond q k i j/prob q.1 q.2 k)*logPartial q k l+
       (probabilitySecond q k i l/prob q.1 q.2 k)*logPartial q k j+
       (probabilitySecond q k j l/prob q.1 q.2 k)*logPartial q k i)‖+
      ‖2*logPartial q k i*logPartial q k j*logPartial q k l‖ := norm_add_le _ _
    _ ≤ (‖probabilityThird q k i j l/prob q.1 q.2 k‖+
      ‖(probabilitySecond q k i j/prob q.1 q.2 k)*logPartial q k l+
       (probabilitySecond q k i l/prob q.1 q.2 k)*logPartial q k j+
       (probabilitySecond q k j l/prob q.1 q.2 k)*logPartial q k i‖)+
      ‖2*logPartial q k i*logPartial q k j*logPartial q k l‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (C*(k+1:ℝ)^3+3*C^2*(k+1:ℝ)^3)+2*C^3*(k+1:ℝ)^3 := add_le_add (add_le_add (b3 i j l) sum) triple
    _ = _ := by ring

lemma pair_clm_norm_le_of_axis {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (ℝ × ℝ) →L[ℝ] G) (C : ℝ) (b : ∀ i : Fin 2, ‖L (pairAxis i)‖ ≤ C) : ‖L‖ ≤ 2*C := by
  calc
    _ ≤ ‖L (1,0)‖+‖L (0,1)‖ := pair_clm_norm_le L
    _ ≤ C+C := add_le_add (b 0) (b 1)
    _ = _ := by ring

lemma pair_bilinear_norm_le_of_axis {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] G) (C : ℝ)
    (b : ∀ i j : Fin 2, ‖L (pairAxis i) (pairAxis j)‖ ≤ C) : ‖L‖ ≤ 4*C := by
  have h := pair_clm_norm_le_of_axis L (2*C) (fun i => pair_clm_norm_le_of_axis _ C (b i))
  linarith

lemma pair_trilinear_norm_le_of_axis {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] G) (C : ℝ)
    (b : ∀ i j l : Fin 2, ‖L (pairAxis i) (pairAxis j) (pairAxis l)‖ ≤ C) : ‖L‖ ≤ 8*C := by
  have h := pair_clm_norm_le_of_axis L (4*C) (fun i => pair_bilinear_norm_le_of_axis _ C (b i))
  linarith

lemma log_probability_raw_second (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => Real.log (prob q.1 q.2 k))) (a,θ))
      (pairAxis i) (pairAxis j)=logSecond (a,θ) k i j := by
  have smooth : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.log (prob q.1 q.2 k)) (a,θ) :=
    (probability_joint_contDiffAt 2 a θ ha hb k).log (prob_positive_core a θ ha hb hθ k).ne'
  rw [← fderiv_clm_const_apply _ _ (pairAxis j) (pairAxis i)
    (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  have identity : (fun q : ℝ × ℝ =>
    (fderiv ℝ (fun z : ℝ × ℝ => Real.log (prob z.1 z.2 k)) q) (pairAxis j))=ᶠ[nhds (a,θ)]
    (fun q => logPartial q k j) := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
    exact log_probability_raw_fderiv q.1 q.2 hq.1.1 hq.1.2 hq.2 k j
  rw [identity.fderiv_eq]
  exact log_partial_fderiv a θ ha hb hθ k i j

lemma log_probability_raw_third (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j l : Fin 2) :
    (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => Real.log (prob q.1 q.2 k)))) (a,θ))
      (pairAxis i) (pairAxis j) (pairAxis l)=logThird (a,θ) k i j l := by
  have smooth : ContDiffAt ℝ 3 (fun q : ℝ × ℝ => Real.log (prob q.1 q.2 k)) (a,θ) :=
    (probability_joint_contDiffAt 3 a θ ha hb k).log (prob_positive_core a θ ha hb hθ k).ne'
  rw [← fderiv_bilinear_const_apply _ _ (pairAxis j) (pairAxis l) (pairAxis i)
    ((smooth.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt_one]
  have identity : (fun q : ℝ × ℝ =>
    (fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ => Real.log (prob z.1 z.2 k))) q) (pairAxis j) (pairAxis l))=ᶠ[nhds (a,θ)]
    (fun q => logSecond q k j l) := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
    exact log_probability_raw_second q.1 q.2 hq.1.1 hq.1.2 hq.2 k j l
  rw [identity.fderiv_eq]
  exact log_second_fderiv a θ ha hb hθ k i j l

end YuleFit
