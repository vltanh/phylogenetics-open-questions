module
public import YuleFit.HessianExpectation
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

/-- The actual score admits the quadratic Taylor bound used by the one-step proof. -/
lemma rate_score_taylor_local (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∃ R : ℝ, 0 < R ∧ ∀ q : ℝ × ℝ, ‖q-(t,ρ)‖ < R → ∀ k : ℕ, ∀ j : Fin 2,
      ‖rateScore q.1 q.2 k j-rateScore t ρ k j-
        (fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) (t,ρ)) (q-(t,ρ))‖ ≤
          B*(k+1:ℝ)^3*‖q-(t,ρ)‖^2 := by
  obtain ⟨B,hB,eventual⟩ := rate_tensors_locally_bounded t ρ ht hρ
  obtain ⟨R,hR,bR⟩ := Metric.eventually_nhds_iff.mp eventual
  refine ⟨4*B,by positivity,R,hR,fun q hq k j => ?_⟩
  let p := (t,ρ)
  have inside (x : ℝ × ℝ) (hx : x ∈ Metric.ball p R) := bR hx
  have hessLip (i : Fin 2) (x : ℝ × ℝ) (hx : x ∈ Metric.ball p R) :
      ‖rateHessian x k i j-rateHessian p k i j‖ ≤ (2*B*(k+1:ℝ)^3)*‖x-p‖ := by
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (s := Metric.ball p R) (𝕜 := ℝ) (f := fun z => rateHessian z k i j)
    · intro z hz
      exact (rate_hessian_contDiffAt 1 z.1 z.2 (inside z hz).1 (inside z hz).2.1 k i j).differentiableAt_one
    · intro z hz
      calc
        _ ≤ 2*(B*(k+1:ℝ)^3) := by
          apply pair_clm_norm_le_of_axis
          intro l
          rw [rate_hessian_fderiv z.1 z.2 (inside z hz).1 (inside z hz).2.1 k l i j]
          exact ((inside z hz).2.2 k).2.2 l i j
        _ = _ := by ring
    · exact convex_ball p R
    · exact Metric.mem_ball_self hR
    · exact hx
  have segmentInside (x : ℝ × ℝ) (hx : x ∈ segment ℝ p q) : x ∈ Metric.ball p R := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (norm_sub_le_of_mem_segment hx).trans_lt hq
  have differentiable : ∀ x ∈ segment ℝ p q,
      DifferentiableAt ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) x := by
    intro x hx
    have pos := inside x (segmentInside x hx)
    exact (rate_score_coordinate_contDiffAt 1 x.1 x.2 pos.1 pos.2.1 k j).differentiableAt_one
  have gradBound : ∀ x ∈ segment ℝ p q,
      ‖fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) x-
        fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) p‖ ≤
          (4*B*(k+1:ℝ)^3)*‖q-p‖ := by
    intro x hx
    have xp := inside x (segmentInside x hx)
    calc
      _ ≤ 2*((2*B*(k+1:ℝ)^3)*‖q-p‖) := by
        apply pair_clm_norm_le_of_axis
        intro i
        rw [ContinuousLinearMap.sub_apply,rate_score_fderiv x.1 x.2 xp.1 xp.2.1 k i j,
          rate_score_fderiv t ρ ht hρ k i j]
        exact (hessLip i x (segmentInside x hx)).trans
          (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) (by positivity))
      _ = _ := by ring
  have result := Convex.norm_image_sub_le_of_norm_fderiv_le' differentiable gradBound
    (convex_segment p q) (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  calc
    _ ≤ ((4*B*(k+1:ℝ)^3)*‖q-p‖)*‖q-p‖ := result
    _ = _ := by dsimp [p]; ring

lemma rate_score_fderiv_apply (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ)
    (k : ℕ) (j : Fin 2) (v : ℝ × ℝ) :
    (fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) (t,ρ)) v=
      v.1*rateHessian (t,ρ) k 0 j+v.2*rateHessian (t,ρ) k 1 j := by
  rw [pair_clm_apply]
  change v.1*((fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) (t,ρ)) (pairAxis 0))+
    v.2*((fderiv ℝ (fun z : ℝ × ℝ => rateScore z.1 z.2 k j) (t,ρ)) (pairAxis 1))=_
  rw [rate_score_fderiv t ρ ht hρ k 0 j,rate_score_fderiv t ρ ht hρ k 1 j]

end YuleFit
