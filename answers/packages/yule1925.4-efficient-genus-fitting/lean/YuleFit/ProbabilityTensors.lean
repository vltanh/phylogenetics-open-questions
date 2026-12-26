module
public import YuleFit.ProbabilityDifferential
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

def probabilityPartial (q : ℝ × ℝ) (k : ℕ) : Vec := ![partialA q.1 q.2 k,partialShape q.1 q.2 k]
def probabilitySecond (q : ℝ × ℝ) (k : ℕ) : Mat :=
  !![secondCutoff q.1 q.2 k,partialA q.1 q.2 k*Real.log q.1;
     partialA q.1 q.2 k*Real.log q.1,secondShape q.1 q.2 k]

lemma probability_fderiv_axis (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) (i : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k) (a,θ)) (pairAxis i)=probabilityPartial (a,θ) k i := by
  have axes := probability_fderiv_axes a θ ha hb hθ k
  fin_cases i
  · exact axes.1
  · exact axes.2

lemma probability_second_fderiv (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k)) (a,θ)) (pairAxis i) (pairAxis j)=
      probabilitySecond (a,θ) k i j := by
  have smooth : DifferentiableAt ℝ (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k)) (a,θ) :=
    ((probability_joint_contDiffAt 2 a θ ha hb k).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [← fderiv_clm_const_apply _ _ (pairAxis j) (pairAxis i) smooth]
  have identity : (fun q : ℝ × ℝ =>
      (fderiv ℝ (fun z : ℝ × ℝ => prob z.1 z.2 k) q) (pairAxis j))=ᶠ[nhds (a,θ)]
      (fun q => probabilityPartial q k j) := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
    exact probability_fderiv_axis q.1 q.2 hq.1.1 hq.1.2 hq.2 k j
  rw [identity.fderiv_eq]
  have cutoff := cutoff_fderiv_axes a θ ha hb k
  have shape := shape_fderiv_axes a θ ha hb hθ k
  fin_cases i <;> fin_cases j
  · exact cutoff.1
  · exact shape.1
  · exact cutoff.2
  · exact shape.2

lemma probability_second_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (k : ℕ) (i j : Fin 2) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ => probabilitySecond q k i j) (a,θ) := by
  fin_cases i <;> fin_cases j
  · exact second_cutoff_joint_contDiffAt n a θ ha hb k
  · exact mixed_joint_contDiffAt n a θ ha hb k
  · exact mixed_joint_contDiffAt n a θ ha hb k
  · exact second_shape_joint_contDiffAt n a θ ha hb hθ k

def probabilityThird (q : ℝ × ℝ) (k : ℕ) (i j l : Fin 2) : ℝ :=
  if i=0 then
    (!![thirdCutoff q.1 q.2 k,secondCutoff q.1 q.2 k*Real.log q.1+partialA q.1 q.2 k/q.1;
      secondCutoff q.1 q.2 k*Real.log q.1+partialA q.1 q.2 k/q.1,partialA q.1 q.2 k*(Real.log q.1)^2]) j l
  else
    (!![secondCutoff q.1 q.2 k*Real.log q.1+partialA q.1 q.2 k/q.1,partialA q.1 q.2 k*(Real.log q.1)^2;
      partialA q.1 q.2 k*(Real.log q.1)^2,thirdShape q.1 q.2 k]) j l

lemma probability_second_gradient_axis (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ)
    (i j l : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => probabilitySecond q k j l) (a,θ)) (pairAxis i)=
      probabilityThird (a,θ) k i j l := by
  have shapeDirection := second_cutoff_shape_gradient a θ ha hb k
  rw [← partial_cutoff_factor a θ hb k] at shapeDirection
  have axisAA := fderiv_pair_axes (fun q : ℝ × ℝ => secondCutoff q.1 q.2 k) (a,θ) _ _
    (second_cutoff_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one
    (second_cutoff_gradient a θ ha hb k) shapeDirection
  have axisAT := fderiv_pair_axes (fun q : ℝ × ℝ => partialA q.1 q.2 k*Real.log q.1) (a,θ) _ _
    (mixed_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one
    (mixed_cutoff_gradient a θ ha hb k) (partial_cutoff_shape_second_gradient a θ ha hb k)
  have axisTT := fderiv_pair_axes (fun q : ℝ × ℝ => secondShape q.1 q.2 k) (a,θ) _ _
    (second_shape_joint_contDiffAt 1 a θ ha hb hθ k).differentiableAt_one
    (second_shape_cutoff_gradient a θ ha hb k) (second_shape_gradient a θ ha hb k)
  fin_cases i <;> fin_cases j <;> fin_cases l
  · exact axisAA.1
  · exact axisAT.1
  · exact axisAT.1
  · exact axisTT.1
  · exact axisAA.2
  · exact axisAT.2
  · exact axisAT.2
  · exact axisTT.2

lemma probability_third_fderiv (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ)
    (i j l : Fin 2) :
    (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k))) (a,θ))
      (pairAxis i) (pairAxis j) (pairAxis l)=probabilityThird (a,θ) k i j l := by
  have smooth : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ (fun q : ℝ × ℝ => prob q.1 q.2 k))) (a,θ) :=
    (((probability_joint_contDiffAt 3 a θ ha hb k).fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt_one
  rw [← fderiv_bilinear_const_apply _ _ (pairAxis j) (pairAxis l) (pairAxis i) smooth]
  have identity : (fun q : ℝ × ℝ =>
      (fderiv ℝ (fderiv ℝ (fun z : ℝ × ℝ => prob z.1 z.2 k)) q) (pairAxis j) (pairAxis l))=ᶠ[nhds (a,θ)]
      (fun q => probabilitySecond q k j l) := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ha hb) (Ioi_mem_nhds hθ)] with q hq
    exact probability_second_fderiv q.1 q.2 hq.1.1 hq.1.2 hq.2 k j l
  rw [identity.fderiv_eq]
  exact probability_second_gradient_axis a θ ha hb hθ k i j l

end YuleFit
