module
public import YuleFit.ScoreCross
public import YuleFit.SummaryGram
@[expose] public noncomputable section
namespace YuleFit
open Matrix

/-- The covariance of the actual least-squares residual, using the manuscript's projection. -/
lemma projection_residual_gram (a θ : ℝ) (ha : 0<a) (hb : a<1) (hθ : 0<θ)
    (f h : ℕ → Vec) (hf : ∀ i,LinearGrowth (fun k => f k i))
    (hh : ∀ i,LinearGrowth (fun k => h k i)) (hSigma : (modelGram a θ h).PosDef) :
    modelGram a θ (rowSubtract f (rowMap
      ((modelCross a θ h f).transpose*(modelGram a θ h)⁻¹) h))=
      modelGram a θ f-(modelCross a θ h f).transpose*(modelGram a θ h)⁻¹*modelCross a θ h f := by
  let Sigma := modelGram a θ h
  let J := modelCross a θ h f
  have symm : Sigma.transpose=Sigma := hSigma.1.isSymm
  have inv : Sigma⁻¹*Sigma=1 := Matrix.nonsing_inv_mul Sigma ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit)
  have cross : modelCross a θ f h=J.transpose := (model_cross_transpose a θ h f).symm
  rw [model_gram_residual a θ ha hb hθ f h hf hh]
  change modelGram a θ f-(J.transpose*Sigma⁻¹)*J-
    modelCross a θ f h*(J.transpose*Sigma⁻¹).transpose+
    (J.transpose*Sigma⁻¹)*Sigma*(J.transpose*Sigma⁻¹).transpose=_
  rw [cross,transpose_mul,transpose_nonsing_inv,symm,transpose_transpose]
  have cancel : (J.transpose*Sigma⁻¹)*Sigma*(Sigma⁻¹*J)=J.transpose*Sigma⁻¹*J := by
    calc _ = J.transpose*(Sigma⁻¹*Sigma)*(Sigma⁻¹*J) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [inv,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [cancel]
  noncomm_ring

lemma rate_score_growth (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (i : Fin 2) :
    LinearGrowth (fun k => rateScore t ρ k i) := by
  obtain ⟨ha,hb⟩ := cutoff_valid t ht
  have hθ : 0<1/ρ := one_div_pos.mpr hρ
  fin_cases i
  · change LinearGrowth (fun k => (-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k)
    simpa only [LinearGrowth,dirScore,zero_mul,add_zero] using
      directional_score_envelope (cutoff t) (1/ρ) (-Real.log 2*cutoff t) 0 ha hb hθ
  · change LinearGrowth (fun k => -partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k)
    have eq : (fun k => -partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k)=
        dirScore (cutoff t) (1/ρ) 0 (-1/ρ^2) := by
      funext k
      unfold dirScore
      ring
    rw [eq]
    exact directional_score_envelope (cutoff t) (1/ρ) 0 (-1/ρ^2) ha hb hθ

lemma information_gram (t ρ : ℝ) :
    information t ρ=modelGram (cutoff t) (1/ρ) (rateScore t ρ) := rfl

lemma response_cross (t ρ : ℝ) :
    response t ρ=modelCross (cutoff t) (1/ρ) (centeredSummary t ρ) (rateScore t ρ) := rfl

lemma rate_residual_as_fc (t ρ : ℝ) (L : Mat) (v : Vec) (k : ℕ) :
    rowLinear (rowSubtract (rateScore t ρ) (rowMap L (centeredSummary t ρ))) v k=
      fc (cutoff t) (1/ρ)
        (-(v 0*L 0 0+v 1*L 1 0)*means t ρ 0-(v 0*L 0 1+v 1*L 1 1)*means t ρ 1)
        (v 0*L 0 1+v 1*L 1 1) (v 0*L 0 0+v 1*L 1 0)
        ((-Real.log 2*cutoff t)*v 0) ((-1/ρ^2)*v 1) k := by
  simp only [rowLinear,rowSubtract,Pi.sub_apply,rowMap,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  change v 0*((-Real.log 2*cutoff t)*partialA (cutoff t) (1/ρ) k/prob (cutoff t) (1/ρ) k-
      (L 0 0*((if k=0 then (1:ℝ) else 0)-means t ρ 0)+L 0 1*((k+1:ℝ)-means t ρ 1)))+
    v 1*(-partialShape (cutoff t) (1/ρ) k/ρ^2/prob (cutoff t) (1/ρ) k-
      (L 1 0*((if k=0 then (1:ℝ) else 0)-means t ρ 0)+L 1 1*((k+1:ℝ)-means t ρ 1)))=
    (((-Real.log 2*cutoff t)*v 0)*partialA (cutoff t) (1/ρ) k+
      ((-1/ρ^2)*v 1)*partialShape (cutoff t) (1/ρ) k)/prob (cutoff t) (1/ρ) k-
      (-(v 0*L 0 0+v 1*L 1 0)*means t ρ 0-(v 0*L 0 1+v 1*L 1 1)*means t ρ 1+
        (v 0*L 0 1+v 1*L 1 1)*(k+1:ℝ)+(if k=0 then v 0*L 0 0+v 1*L 1 0 else 0))
  split <;> ring

lemma rate_direction_nonzero (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) (v : Vec) (hv : v≠0) :
    (-Real.log 2*cutoff t)*v 0≠0 ∨ (-1/ρ^2)*v 1≠0 := by
  by_contra! zero
  have hx : v 0=0 := (mul_eq_zero.mp zero.1).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')
      (cutoff_valid t ht).1.ne')
  have hy : v 1=0 := (mul_eq_zero.mp zero.2).resolve_left (div_ne_zero (by norm_num) (pow_ne_zero 2 hρ.ne'))
  apply hv
  funext i
  fin_cases i <;> simp [hx,hy]

end YuleFit
