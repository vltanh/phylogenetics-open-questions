module
public import YuleFit.ProbabilitySmooth
public import YuleFit.ShapeDerivatives
public import YuleFit.PairDifferential
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

def pairAxis (i : Fin 2) : ℝ × ℝ := if i=0 then (1,0) else (0,1)

lemma probability_fderiv_axes (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k) (a,θ)) (1,0)=partialA a θ k ∧
    (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k) (a,θ)) (0,1)=partialShape a θ k := by
  have parts := score_gradient_core a θ ha hb hθ k
  exact fderiv_pair_axes _ _ _ _ (probability_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one parts.1 parts.2

lemma partial_cutoff_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => partialA q.1 q.2 k) (a,θ) := by
  unfold partialA
  fun_prop (disch := positivity)

lemma partial_shape_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => partialShape q.1 q.2 k) (a,θ) := by
  have dl : ContDiffAt ℝ n (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k)) (a,θ) :=
    (probability_joint_contDiffAt (n+1) a θ ha hb k).fderiv_right (by simp)
  have h := dl.clm_apply (show ContDiffAt ℝ n (fun _ : ℝ × ℝ => ((0:ℝ),1)) (a,θ) by fun_prop)
  apply h.congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
  exact (probability_fderiv_axes q.1 q.2 hq.1.1 hq.1.2 hq.2 k).2.symm

lemma cutoff_fderiv_axes (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    (fderiv ℝ (fun q : ℝ × ℝ => partialA q.1 q.2 k) (a,θ)) (1,0)=secondCutoff a θ k ∧
    (fderiv ℝ (fun q : ℝ × ℝ => partialA q.1 q.2 k) (a,θ)) (0,1)=partialA a θ k*Real.log a :=
  fderiv_pair_axes _ _ _ _ (partial_cutoff_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one
    (partial_cutoff_gradient a θ ha hb k) (partial_cutoff_shape_gradient a θ ha hb k)

lemma shape_fderiv_axes (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    (fderiv ℝ (fun q : ℝ × ℝ => partialShape q.1 q.2 k) (a,θ)) (1,0)=partialA a θ k*Real.log a ∧
    (fderiv ℝ (fun q : ℝ × ℝ => partialShape q.1 q.2 k) (a,θ)) (0,1)=secondShape a θ k :=
  fderiv_pair_axes _ _ _ _ (partial_shape_joint_contDiffAt 1 a θ ha hb hθ k).differentiableAt_one
    (partial_shape_cutoff_gradient a θ ha hb k) (partial_shape_gradient a θ ha hb k)

lemma second_cutoff_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => secondCutoff q.1 q.2 k) (a,θ) := by
  unfold secondCutoff edgeFactor edgeLogDerivative cutoffPolynomial
  fun_prop (disch := positivity)

lemma second_shape_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => secondShape q.1 q.2 k) (a,θ) := by
  have dl : ContDiffAt ℝ n (fderiv ℝ (fun q : ℝ × ℝ => partialShape q.1 q.2 k)) (a,θ) :=
    (partial_shape_joint_contDiffAt (n+1) a θ ha hb hθ k).fderiv_right (by simp)
  have h := dl.clm_apply (show ContDiffAt ℝ n (fun _ : ℝ × ℝ => ((0:ℝ),1)) (a,θ) by fun_prop)
  apply h.congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
  exact (shape_fderiv_axes q.1 q.2 hq.1.1 hq.1.2 hq.2 k).2.symm

lemma mixed_joint_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => partialA q.1 q.2 k*Real.log q.1) (a,θ) := by
  have h := partial_cutoff_joint_contDiffAt n a θ ha hb k
  fun_prop (disch := positivity)

end YuleFit
