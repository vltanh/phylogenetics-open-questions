module
public import YuleFit.TensorEnvelopes
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma derivative_on_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ × ℝ → G) (q v : ℝ × ℝ) (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun x : ℝ => f (q+x • v)) ((fderiv ℝ f q) v) 0 := by
  have line : HasDerivAt (fun x : ℝ => q+x • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have h : HasFDerivAt f (fderiv ℝ f q) (q+(0:ℝ) • v) := by simpa using hf.hasFDerivAt
  simpa only [Function.comp_def] using h.comp_hasDerivAt (f := fun x : ℝ => q+x • v) 0 line

lemma quotient_fderiv_apply (f g : ℝ × ℝ → ℝ) (q v : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) (h0 : g q ≠ 0) :
    (fderiv ℝ (fun x => f x/g x) q) v=
      (((fderiv ℝ f q) v)*g q-f q*((fderiv ℝ g q) v))/(g q)^2 := by
  have differentiable : DifferentiableAt ℝ (fun x => f x/g x) q := by
    simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using hf.mul (hg.inv h0)
  apply (derivative_on_line _ q v differentiable).unique
  simpa only [zero_smul,add_zero,Pi.div_def] using
    ((derivative_on_line f q v hf).div (derivative_on_line g q v hg) (by simpa using h0))

lemma product_fderiv_apply (f g : ℝ × ℝ → ℝ) (q v : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    (fderiv ℝ (fun x => f x*g x) q) v=
      ((fderiv ℝ f q) v)*g q+f q*((fderiv ℝ g q) v) := by
  have hprod : DifferentiableAt ℝ (fun x => f x*g x) q := by simpa only [Pi.mul_def] using hf.mul hg
  apply (derivative_on_line _ q v hprod).unique
  simpa only [zero_smul,add_zero,Pi.mul_def] using
    ((derivative_on_line f q v hf).mul (derivative_on_line g q v hg))

lemma power_fderiv_apply (f : ℝ × ℝ → ℝ) (q v : ℝ × ℝ) (r : ℕ)
    (hf : DifferentiableAt ℝ f q) :
    (fderiv ℝ (fun x => (f x)^r) q) v=(r:ℝ)*(f q)^(r-1)*((fderiv ℝ f q) v) := by
  have hpow : DifferentiableAt ℝ (fun x => (f x)^r) q := by simpa only [Pi.pow_def] using hf.pow r
  apply (derivative_on_line _ q v hpow).unique
  simpa only [zero_smul,add_zero,Pi.pow_def] using ((derivative_on_line f q v hf).pow r)

def logPartial (q : ℝ × ℝ) (k : ℕ) (i : Fin 2) := probabilityPartial q k i/prob q.1 q.2 k
def logSecond (q : ℝ × ℝ) (k : ℕ) (i j : Fin 2) :=
  probabilitySecond q k i j/prob q.1 q.2 k-
    logPartial q k i*logPartial q k j

def logThird (q : ℝ × ℝ) (k : ℕ) (i j l : Fin 2) :=
  probabilityThird q k i j l/prob q.1 q.2 k-
    ((probabilitySecond q k i j/prob q.1 q.2 k)*logPartial q k l+
     (probabilitySecond q k i l/prob q.1 q.2 k)*logPartial q k j+
     (probabilitySecond q k j l/prob q.1 q.2 k)*logPartial q k i)+
    2*logPartial q k i*logPartial q k j*logPartial q k l

lemma probability_partial_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i : Fin 2) : ContDiffAt ℝ n (fun q : ℝ × ℝ => probabilityPartial q k i) (a,θ) := by
  fin_cases i
  · exact partial_cutoff_joint_contDiffAt n a θ ha hb k
  · exact partial_shape_joint_contDiffAt n a θ ha hb hθ k

lemma probability_partial_fderiv (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => probabilityPartial q k j) (a,θ)) (pairAxis i)=
      probabilitySecond (a,θ) k i j := by
  have axes1 := cutoff_fderiv_axes a θ ha hb k
  have axes2 := shape_fderiv_axes a θ ha hb hθ k
  fin_cases i <;> fin_cases j
  · exact axes1.1
  · exact axes2.1
  · exact axes1.2
  · exact axes2.2

lemma log_partial_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i : Fin 2) : ContDiffAt ℝ n (fun q : ℝ × ℝ => logPartial q k i) (a,θ) := by
  have pp := probability_partial_contDiffAt n a θ ha hb hθ k i
  have p := probability_joint_contDiffAt n a θ ha hb k
  unfold logPartial
  fun_prop (disch := exact (prob_positive_core a θ ha hb hθ k).ne')

lemma log_probability_raw_fderiv (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => Real.log (prob q.1 q.2 k)) (a,θ)) (pairAxis i)=logPartial (a,θ) k i := by
  rw [fderiv.log (probability_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one
    (prob_positive_core a θ ha hb hθ k).ne']
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,probability_fderiv_axis a θ ha hb hθ k i]
  unfold logPartial
  ring

lemma log_partial_fderiv (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => logPartial q k j) (a,θ)) (pairAxis i)=logSecond (a,θ) k i j := by
  unfold logPartial
  rw [quotient_fderiv_apply _ _ _ _ (probability_partial_contDiffAt 1 a θ ha hb hθ k j).differentiableAt_one
    (probability_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one (prob_positive_core a θ ha hb hθ k).ne',
    probability_partial_fderiv a θ ha hb hθ k i j,probability_fderiv_axis a θ ha hb hθ k i]
  unfold logSecond logPartial
  field_simp
  <;> ring

lemma log_second_contDiffAt (n : ℕ∞) (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j : Fin 2) : ContDiffAt ℝ n (fun q : ℝ × ℝ => logSecond q k i j) (a,θ) := by
  have pp := probability_second_contDiffAt n a θ ha hb hθ k i j
  have p := probability_joint_contDiffAt n a θ ha hb k
  have li := log_partial_contDiffAt n a θ ha hb hθ k i
  have lj := log_partial_contDiffAt n a θ ha hb hθ k j
  unfold logSecond
  fun_prop (disch := exact (prob_positive_core a θ ha hb hθ k).ne')

lemma log_second_fderiv (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (k : ℕ) (i j l : Fin 2) :
    (fderiv ℝ (fun q : ℝ × ℝ => logSecond q k j l) (a,θ)) (pairAxis i)=logThird (a,θ) k i j l := by
  have hp := (prob_positive_core a θ ha hb hθ k).ne'
  have dpp := (probability_second_contDiffAt 1 a θ ha hb hθ k j l).differentiableAt_one
  have dp := (probability_joint_contDiffAt 1 a θ ha hb k).differentiableAt_one
  have dli := (log_partial_contDiffAt 1 a θ ha hb hθ k j).differentiableAt_one
  have dlj := (log_partial_contDiffAt 1 a θ ha hb hθ k l).differentiableAt_one
  have dq : DifferentiableAt ℝ (fun q : ℝ × ℝ => probabilitySecond q k j l/prob q.1 q.2 k) (a,θ) := by
    simpa only [div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using dpp.mul (dp.inv hp)
  have dprod : DifferentiableAt ℝ (fun q : ℝ × ℝ => logPartial q k j*logPartial q k l) (a,θ) := by
    simpa only [Pi.mul_def] using dli.mul dlj
  unfold logSecond
  rw [show (fun q : ℝ × ℝ => probabilitySecond q k j l/prob q.1 q.2 k-logPartial q k j*logPartial q k l)=
    (fun q : ℝ × ℝ => probabilitySecond q k j l/prob q.1 q.2 k)-(fun q : ℝ × ℝ => logPartial q k j*logPartial q k l) by rfl,
    fderiv_sub dq dprod,ContinuousLinearMap.sub_apply,
    quotient_fderiv_apply _ _ _ _ dpp dp hp, product_fderiv_apply _ _ _ _ dli dlj,
    probability_second_gradient_axis a θ ha hb hθ k i j l,probability_fderiv_axis a θ ha hb hθ k i,
    log_partial_fderiv a θ ha hb hθ k i j,log_partial_fderiv a θ ha hb hθ k i l]
  unfold logThird logSecond logPartial
  field_simp
  <;> ring

end YuleFit
