module
public import YuleFit.ShapeLogIntegrals
public import YuleFit.AtomDerivatives
public import YuleFit.CutoffDerivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

def secondShape (a θ : ℝ) (k : ℕ) := tailAtom a θ k*(Real.log a)^2+
  2*shapeLogIntegral a θ 1 k+θ*shapeLogIntegral a θ 2 k

def thirdShape (a θ : ℝ) (k : ℕ) := tailAtom a θ k*(Real.log a)^3+
  3*shapeLogIntegral a θ 2 k+θ*shapeLogIntegral a θ 3 k

lemma partial_shape_as_log_integrals (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    partialShape a θ k=tailAtom a θ k*Real.log a+shapeLogIntegral a θ 0 k+
      θ*shapeLogIntegral a θ 1 k := by
  have ints (m : ℕ) : IntervalIntegrable (fun u : ℝ => u^θ*(Real.log u)^m*(1-u)^k)
      MeasureTheory.volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb.le]
    exact (log_kernel_continuous a θ ha m).mul ((continuousOn_const.sub continuousOn_id).pow k)
  have int : (∫ u in a..1,u^θ*(1+θ*Real.log u)*(1-u)^k)=
      shapeLogIntegral a θ 0 k+θ*shapeLogIntegral a θ 1 k := by
    calc
      _ = ∫ u in a..1,u^θ*(Real.log u)^0*(1-u)^k+θ*(u^θ*(Real.log u)^1*(1-u)^k) := by
        apply intervalIntegral.integral_congr
        intro u hu
        simp only [pow_zero,pow_one,mul_one]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (ints 0) ((ints 1).const_mul θ),intervalIntegral.integral_const_mul]
        rfl
  rw [partialShape,int,tailAtom]
  ring

lemma partial_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialShape a x k) (secondShape a θ k) θ := by
  have raw := (((atom_shape_gradient a θ ha k).mul_const (Real.log a)).add
    (shape_log_integral_gradient a θ ha hb 0 k)).add
      ((hasDerivAt_id θ).mul (shape_log_integral_gradient a θ ha hb 1 k))
  have d : HasDerivAt (fun x => tailAtom a x k*Real.log a+shapeLogIntegral a x 0 k+
      x*shapeLogIntegral a x 1 k) (secondShape a θ k) θ := by
    convert raw using 1
    · simp only [Pi.add_def,Pi.mul_def,id_eq]
    · simp only [id_eq,one_mul]
      unfold secondShape
      ring
  apply d.congr_of_eventuallyEq
  exact Eventually.of_forall fun x => partial_shape_as_log_integrals a x ha hb k

lemma second_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => secondShape a x k) (thirdShape a θ k) θ := by
  have raw := (((atom_shape_gradient a θ ha k).mul_const ((Real.log a)^2)).add
    ((shape_log_integral_gradient a θ ha hb 1 k).const_mul 2)).add
      ((hasDerivAt_id θ).mul (shape_log_integral_gradient a θ ha hb 2 k))
  change HasDerivAt (fun x => tailAtom a x k*(Real.log a)^2+2*shapeLogIntegral a x 1 k+
      x*shapeLogIntegral a x 2 k) _ θ
  convert raw using 1
  · simp only [Pi.add_def,Pi.mul_def,id_eq]
  · simp only [id_eq,one_mul]
    unfold thirdShape
    ring

lemma partial_shape_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialShape x θ k) (partialA a θ k*Real.log a) a := by
  have raw := (((atom_cutoff_gradient a θ ha hb k).mul (Real.hasDerivAt_log ha.ne')).add
    (shape_log_cutoff_gradient a θ ha hb 0 k)).add
      ((shape_log_cutoff_gradient a θ ha hb 1 k).const_mul θ)
  have d : HasDerivAt (fun x => tailAtom x θ k*Real.log x+shapeLogIntegral x θ 0 k+
      θ*shapeLogIntegral x θ 1 k) (partialA a θ k*Real.log a) a := by
    convert raw using 1
    simp only [pow_zero,pow_one,mul_one,Pi.add_apply,Pi.mul_apply]
    unfold tailAtom partialA
    rw [Real.rpow_add ha,Real.rpow_one]
    field_simp [ha.ne',(sub_pos.mpr hb).ne'] <;> ring
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ha hb] with x hx
  exact partial_shape_as_log_integrals x θ hx.1 hx.2 k

lemma second_shape_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => secondShape x θ k) (partialA a θ k*(Real.log a)^2) a := by
  have raw := (((atom_cutoff_gradient a θ ha hb k).mul ((Real.hasDerivAt_log ha.ne').pow 2)).add
    ((shape_log_cutoff_gradient a θ ha hb 1 k).const_mul 2)).add
      ((shape_log_cutoff_gradient a θ ha hb 2 k).const_mul θ)
  change HasDerivAt (fun x => tailAtom x θ k*(Real.log x)^2+2*shapeLogIntegral x θ 1 k+
      θ*shapeLogIntegral x θ 2 k) _ a
  convert raw using 1
  simp only [pow_one,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat]
  unfold tailAtom partialA
  rw [Real.rpow_add ha,Real.rpow_one]
  field_simp [ha.ne',(sub_pos.mpr hb).ne'] <;> ring

lemma mixed_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun x => partialA x θ k*Real.log x)
      (secondCutoff a θ k*Real.log a+partialA a θ k/a) a := by
  have raw := (partial_cutoff_gradient a θ ha hb k).mul (Real.hasDerivAt_log ha.ne')
  convert raw using 1
  ring

end YuleFit
