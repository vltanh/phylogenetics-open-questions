module
public import YuleFit.InformationContinuous
@[expose] public noncomputable section
namespace YuleFit
open Matrix

/-- The existing matrix linear map in the product basis used by the parameter domain. -/
def pairMatrixMap (A : Mat) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (A.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)).toContinuousLinearMap

lemma pair_matrix_apply (A : Mat) (v : ℝ × ℝ) :
    pairMatrixMap A v=(A 0 0*v.1+A 0 1*v.2,A 1 0*v.1+A 1 1*v.2) := by
  have repr : A=!![A 0 0,A 0 1;A 1 0,A 1 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  unfold pairMatrixMap
  rw [repr]
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ v

lemma pair_matrix_mul (A B : Mat) : (pairMatrixMap A).comp (pairMatrixMap B)=pairMatrixMap (A*B) := by
  apply ContinuousLinearMap.ext
  intro v
  exact (Matrix.toLin_mul_apply (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) A B v).symm

lemma pair_matrix_one : pairMatrixMap 1=ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) => L v) (Matrix.toLin_one (Module.Basis.finTwoProd ℝ))

lemma pair_matrix_continuous : Continuous pairMatrixMap := by
  let G := fun A : Mat =>
    (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ+A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ+A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have repr : pairMatrixMap=G := by
    funext A
    apply ContinuousLinearMap.ext
    intro v
    rw [pair_matrix_apply]
    rfl
  rw [repr]
  have hp : Continuous (fun p : ((ℝ × ℝ) →L[ℝ] ℝ) × ((ℝ × ℝ) →L[ℝ] ℝ) => p.1.prod p.2) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous
  have hcoords : Continuous (fun A : Mat =>
    (A 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ+A 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ,
     A 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ+A 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by fun_prop
  exact hp.comp hcoords

lemma inverse_information_operator_continuousAt (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ContinuousAt (fun q : ℝ × ℝ => pairMatrixMap (information q.1 q.2)⁻¹) (t,ρ) :=
  pair_matrix_continuous.continuousAt.comp (inverse_information_continuousAt t ρ ht hρ)

lemma information_operator_inverse (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    (pairMatrixMap (information t ρ)⁻¹).comp (pairMatrixMap (information t ρ))=
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  rw [pair_matrix_mul,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (information_posDef_core t ρ ht hρ).isUnit),pair_matrix_one]

lemma pair_matrix_mulVec (A : Mat) (v : ℝ × ℝ) :
    pairMatrixMap A v=((A *ᵥ ![v.1,v.2]) 0,(A *ᵥ ![v.1,v.2]) 1) := by
  rw [pair_matrix_apply]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.tail_cons]

end YuleFit
