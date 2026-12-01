module
public import YuleFit.AtomDerivatives
public import YuleFit.TailIntegralDerivatives
public import YuleFit.Derivatives
@[expose] public noncomputable section
namespace YuleFit
open scoped Interval Topology
open Filter

def tailCorrection (a θ : ℝ) (k : ℕ) := H a θ*tailIntegral (tailRatio a) θ k

def correctionCutoff (a θ : ℝ) (k : ℕ) :=
  (-θ/a^2)*tailIntegral (tailRatio a) θ k+H a θ*
    ((∫ z : ℝ in 0..1,θ*z*(1+tailRatio a*z)^(θ-1)*(1-z)^k)*(-1/a^2))

def correctionShape (a θ : ℝ) (k : ℕ) :=
  tailRatio a*tailIntegral (tailRatio a) θ k+H a θ*
    (∫ z : ℝ in 0..1,(1+tailRatio a*z)^θ*Real.log (1+tailRatio a*z)*(1-z)^k)

lemma tail_correction_cutoff_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    HasDerivAt (fun z => tailCorrection z θ k) (correctionCutoff a θ k) a := by
  have integral := (tail_integral_cutoff_gradient (tailRatio a) θ (tail_ratio_positive a ha hb) hθ k).comp a
    (ratio_gradient a ha)
  have result := (h_cutoff_gradient a θ ha).mul integral
  change HasDerivAt (fun z => H z θ*tailIntegral (tailRatio z) θ k) _ a
  simpa only [correctionCutoff,Pi.mul_def,Function.comp_def] using result

lemma tail_correction_shape_gradient (a θ : ℝ) (ha : 0<a) (hb : a<1) (k : ℕ) :
    HasDerivAt (fun z => tailCorrection a z k) (correctionShape a θ k) θ := by
  have result := (h_shape_gradient a θ).mul
    (tail_integral_shape_gradient (tailRatio a) θ (tail_ratio_positive a ha hb) k)
  change HasDerivAt (fun z => H a z*tailIntegral (tailRatio a) z k) _ θ
  simpa only [correctionShape,Pi.mul_def] using result

lemma score_tail_decomposition (a θ x y : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ) (k : ℕ) :
    dirScore a θ x y k=atomDirection a θ x y k+
      (x*correctionCutoff a θ k+y*correctionShape a θ k)/(1+tailCorrection a θ k) := by
  have cutoffRight : HasDerivAt (fun z => tailAtom z θ k*(1+tailCorrection z θ k))
      ((tailAtom a θ k*((θ+1)/a-(k:ℝ)/(1-a)))*(1+tailCorrection a θ k)+
        tailAtom a θ k*correctionCutoff a θ k) a := by
    simpa only [Pi.mul_def,Pi.add_def,zero_add] using
      (atom_cutoff_gradient a θ ha hb k).mul
        ((hasDerivAt_const a (1:ℝ)).add (tail_correction_cutoff_gradient a θ ha hb hθ k))
  have cutoffEq : (fun z => prob z θ k)=ᶠ[nhds a]
      (fun z => tailAtom z θ k*(1+tailCorrection z θ k)) := by
    filter_upwards [Ioo_mem_nhds ha hb] with z hz
    exact prob_tail_identity z θ hz.1 hz.2 k
  have pa := (cutoff_gradient a θ ha hb hθ k).unique (cutoffRight.congr_of_eventuallyEq cutoffEq)
  have shapeRight : HasDerivAt (fun z => tailAtom a z k*(1+tailCorrection a z k))
      ((tailAtom a θ k*Real.log a)*(1+tailCorrection a θ k)+
        tailAtom a θ k*correctionShape a θ k) θ := by
    simpa only [Pi.mul_def,Pi.add_def,zero_add] using
      (atom_shape_gradient a θ ha k).mul
        ((hasDerivAt_const θ (1:ℝ)).add (tail_correction_shape_gradient a θ ha hb k))
  have shapeEq : (fun z => prob a z k)=ᶠ[nhds θ]
      (fun z => tailAtom a z k*(1+tailCorrection a z k)) :=
    Eventually.of_forall fun z => prob_tail_identity a z ha hb k
  have ps := (shape_gradient a θ ha hb k).unique (shapeRight.congr_of_eventuallyEq shapeEq)
  have atompos : 0<tailAtom a θ k := by unfold tailAtom; positivity
  have normalpos : 0<1+tailCorrection a θ k := tail_normalizer_positive a θ ha hb hθ k
  have probEq : prob a θ k=tailAtom a θ k*(1+tailCorrection a θ k) := prob_tail_identity a θ ha hb k
  rw [dirScore,pa,ps,probEq]
  unfold atomDirection
  field_simp
  ring

end YuleFit
