module
public import YuleFit.AtomDerivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

def edgeFactor (a θ : ℝ) (k : ℕ) := a^θ*(1-a)^k
def edgeLogDerivative (a θ : ℝ) (k : ℕ) := θ/a-(k:ℝ)/(1-a)
def cutoffPolynomial (a : ℝ) (k : ℕ) := 1-(k:ℝ)*a/(1-a)
def secondCutoff (a θ : ℝ) (k : ℕ) := edgeFactor a θ k*
  (edgeLogDerivative a θ k*cutoffPolynomial a k-(k:ℝ)/(1-a)^2)
def thirdCutoff (a θ : ℝ) (k : ℕ) := edgeFactor a θ k*
  (((edgeLogDerivative a θ k)^2-θ/a^2-(k:ℝ)/(1-a)^2)*cutoffPolynomial a k-
    2*edgeLogDerivative a θ k*(k:ℝ)/(1-a)^2-2*(k:ℝ)/(1-a)^3)

lemma edge_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => edgeFactor x θ k) (edgeFactor a θ k*edgeLogDerivative a θ k) a := by
  simpa only [tailAtom,edgeFactor,edgeLogDerivative,sub_add_cancel] using
    atom_cutoff_gradient a (θ-1) ha hb k

lemma edge_shape_gradient (a θ : ℝ) (ha : 0<a) (k : ℕ) :
    HasDerivAt (fun x => edgeFactor a x k) (edgeFactor a θ k*Real.log a) θ := by
  have raw := ((hasDerivAt_id θ).const_rpow ha).mul_const ((1-a)^k)
  change HasDerivAt (fun x => a^x*(1-a)^k) _ θ
  convert raw using 1
  · simp only [id_eq]
  · simp only [id_eq,mul_one,edgeFactor]
    ring

lemma cutoff_polynomial_gradient (a : ℝ) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => cutoffPolynomial x k) (-(k:ℝ)/(1-a)^2) a := by
  have raw := (hasDerivAt_const a (1:ℝ)).sub
    (((hasDerivAt_id a).const_mul (k:ℝ)).div
      ((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)) (sub_pos.mpr hb).ne')
  change HasDerivAt (fun x => 1-(k:ℝ)*x/(1-x)) _ a
  convert raw using 1
  · simp only [Pi.sub_def,Pi.div_def,Pi.mul_def,id_eq]
  · simp only [zero_sub,zero_mul,mul_one,one_mul,sub_zero,id_eq,Pi.sub_apply,Pi.pow_apply]
    field_simp [(sub_pos.mpr hb).ne'] <;> ring

lemma cutoff_polynomial_second_gradient (a : ℝ) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x : ℝ => -(k:ℝ)/(1-x)^2) (-2*(k:ℝ)/(1-a)^3) a := by
  have raw := (hasDerivAt_const a (-(k:ℝ))).div
    (((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)).pow 2)
    (pow_ne_zero 2 (sub_pos.mpr hb).ne')
  convert raw using 1
  · simp only [Pi.div_def,Pi.pow_def,Pi.sub_def,id_eq]
  · simp only [zero_sub,zero_mul,mul_one,one_mul,sub_zero,id_eq,Nat.cast_ofNat,pow_one,Pi.sub_apply,Pi.pow_apply]
    field_simp [(sub_pos.mpr hb).ne'] <;> ring

lemma edge_log_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => edgeLogDerivative x θ k) (-θ/a^2-(k:ℝ)/(1-a)^2) a := by
  have raw := ((hasDerivAt_const a θ).div (hasDerivAt_id a) ha.ne').sub
    ((hasDerivAt_const a (k:ℝ)).div ((hasDerivAt_const a (1:ℝ)).sub (hasDerivAt_id a)) (sub_pos.mpr hb).ne')
  change HasDerivAt (fun x => θ/x-(k:ℝ)/(1-x)) _ a
  convert raw using 1
  · simp only [Pi.sub_def,Pi.div_def,id_eq]
  · simp only [zero_sub,zero_mul,mul_one,one_mul,sub_zero,id_eq,Pi.sub_apply,Pi.pow_apply]
    ring

lemma partial_cutoff_factor (a θ : ℝ) (hb : a<1) (k : ℕ) :
    partialA a θ k=edgeFactor a θ k*cutoffPolynomial a k := by
  unfold partialA edgeFactor cutoffPolynomial
  field_simp [(sub_pos.mpr hb).ne'] <;> ring

lemma partial_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialA x θ k) (secondCutoff a θ k) a := by
  have raw := (edge_cutoff_gradient a θ ha hb k).mul (cutoff_polynomial_gradient a hb k)
  have derivative : HasDerivAt (fun x => edgeFactor x θ k*cutoffPolynomial x k) (secondCutoff a θ k) a := by
    convert raw using 1
    unfold secondCutoff
    ring
  apply derivative.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hb] with x hx
  exact partial_cutoff_factor x θ hx k

lemma second_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => secondCutoff x θ k) (thirdCutoff a θ k) a := by
  have inner := ((edge_log_gradient a θ ha hb k).mul (cutoff_polynomial_gradient a hb k)).add
    (cutoff_polynomial_second_gradient a hb k)
  have raw := (edge_cutoff_gradient a θ ha hb k).mul inner
  change HasDerivAt (fun x => edgeFactor x θ k*
    (edgeLogDerivative x θ k*cutoffPolynomial x k-(k:ℝ)/(1-x)^2)) _ a
  convert raw using 1
  · simp only [Pi.mul_def,Pi.add_def,Pi.div_def,Pi.pow_def,Pi.sub_def,sub_eq_add_neg,neg_div]
  · simp only [Pi.add_apply,Pi.mul_apply]
    unfold thirdCutoff
    ring

lemma partial_cutoff_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialA a x k) (partialA a θ k*Real.log a) θ := by
  have raw := (edge_shape_gradient a θ ha k).mul_const (cutoffPolynomial a k)
  have identity : (fun x => partialA a x k)=(fun x => edgeFactor a x k*cutoffPolynomial a k) := by
    funext x
    exact partial_cutoff_factor a x hb k
  rw [identity]
  convert raw using 1
  rw [partial_cutoff_factor a θ hb k]
  ring

lemma partial_cutoff_shape_second_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialA a x k*Real.log a) (partialA a θ k*(Real.log a)^2) θ := by
  convert (partial_cutoff_shape_gradient a θ ha hb k).mul_const (Real.log a) using 1
  ring

lemma second_cutoff_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => secondCutoff a x k)
      (secondCutoff a θ k*Real.log a+edgeFactor a θ k*cutoffPolynomial a k/a) θ := by
  have dQ : HasDerivAt (fun x => edgeLogDerivative a x k) (1/a) θ := by
    simpa only [edgeLogDerivative,mul_one,Pi.sub_def,Pi.div_def,id_eq] using
      ((hasDerivAt_id θ).div_const a).sub_const ((k:ℝ)/(1-a))
  have inner := (dQ.mul_const (cutoffPolynomial a k)).sub_const ((k:ℝ)/(1-a)^2)
  have raw := (edge_shape_gradient a θ ha k).mul inner
  change HasDerivAt (fun x => edgeFactor a x k*
    (edgeLogDerivative a x k*cutoffPolynomial a k-(k:ℝ)/(1-a)^2)) _ θ
  convert raw using 1
  unfold secondCutoff
  ring

end YuleFit
