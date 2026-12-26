module

public import CycleSpectral.SampleCore
public import CycleSpectral.Stability

@[expose] public noncomputable section

namespace CycleSpectral

open MeasureTheory ProbabilityTheory

/-- Finite-gene recovery with dependence allowed among entries of each observation. -/
theorem sample_order_bound {d m : ℕ} (hd : 4 ≤ d) (hm : 0 < m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ k, Measurable (X k)) (hi : iIndepFun X μ)
    (F : Matrix (Fin d) (Fin d) ℝ) (hF : SymmetricConstant F)
    (hmeans : ∀ k i j, (∫ ω, X k ω i j ∂μ) = F i j)
    (hrange : ∀ k ω i j, 0 ≤ X k ω i j ∧ X k ω i j ≤ ((d-2).choose 2 : ℝ))
    (hdiag : ∀ k ω i, X k ω i i = 0)
    (hmat : ∀ k ω, SymmetricConstant (X k ω))
    (plane : TwoPlane F) (order : Equiv.Perm (Fin d)) (δ η : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) (hsep : Separated plane δ)
    (hgap : HasMargin (points plane) order η) :
    (μ {ω | ¬Recovers (fun i j => (∑ k, X k ω i j) / (m : ℝ)) order}).toReal ≤
      HoeffdingBound d m δ η := by
  exact sample_given_stability hd hm μ X hX hi F hmeans hrange hdiag hmat order δ η hδ hη
    (fun G hG e he => stable_order hd F G hF hG plane order δ η e hδ hη he hsep hgap)

end CycleSpectral
