module
public import YuleFit.ScoreTaylor
public import YuleFit.PairMatrix
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators

lemma emp_add {n : ℕ} (w : Fin n → ℕ) (f g : ℕ → ℝ) :
    emp w (fun k => f k+g k)=emp w f+emp w g := by
  simp only [emp,Finset.sum_add_distrib,add_div]

lemma emp_sub {n : ℕ} (w : Fin n → ℕ) (f g : ℕ → ℝ) :
    emp w (fun k => f k-g k)=emp w f-emp w g := by
  simp only [emp,Finset.sum_sub_distrib,sub_div]

lemma emp_const_mul {n : ℕ} (w : Fin n → ℕ) (C : ℝ) (f : ℕ → ℝ) :
    emp w (fun k => C*f k)=C*emp w f := by
  simp only [emp,← Finset.mul_sum]
  ring

lemma emp_mul_const {n : ℕ} (w : Fin n → ℕ) (C : ℝ) (f : ℕ → ℝ) :
    emp w (fun k => f k*C)=emp w f*C := by
  simp only [emp,← Finset.sum_mul]
  ring

lemma emp_nonneg {n : ℕ} (w : Fin n → ℕ) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : 0 ≤ emp w f := by
  unfold emp
  exact div_nonneg (Finset.sum_nonneg (fun i hi => hf (w i))) (Nat.cast_nonneg (α := ℝ) n)

lemma emp_norm_bound {n : ℕ} (w : Fin n → ℕ) (f g : ℕ → ℝ) (bound : ∀ k, ‖f k‖ ≤ g k) :
    ‖emp w f‖ ≤ emp w g := by
  unfold emp
  rw [norm_div,Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (α := ℝ) n)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => bound (w i)))

def sampleMeanScore {n : ℕ} (q : ℝ × ℝ) (w : Fin n → ℕ) : ℝ × ℝ :=
  (emp w (fun k => rateScore q.1 q.2 k 0),emp w (fun k => rateScore q.1 q.2 k 1))

def sampleHessianMap {n : ℕ} (q : ℝ × ℝ) (w : Fin n → ℕ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  pairMatrixMap (fun i j => emp w (fun k => rateHessian q k j i))

def sampleScoreRemainder {n : ℕ} (p q : ℝ × ℝ) (w : Fin n → ℕ) : ℝ × ℝ :=
  sampleMeanScore q w-sampleMeanScore p w-sampleHessianMap p w (q-p)

lemma sample_hessian_apply {n : ℕ} (q : ℝ × ℝ) (w : Fin n → ℕ) (v : ℝ × ℝ) :
    sampleHessianMap q w v=
      (v.1*emp w (fun k => rateHessian q k 0 0)+v.2*emp w (fun k => rateHessian q k 1 0),
       v.1*emp w (fun k => rateHessian q k 0 1)+v.2*emp w (fun k => rateHessian q k 1 1)) := by
  let A : Mat := fun i j => emp w (fun k => rateHessian q k j i)
  change pairMatrixMap A v=_
  rw [pair_matrix_apply]
  dsimp [A]
  congr 1 <;> ring

lemma sample_score_remainder_local (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∃ R : ℝ, 0 < R ∧ ∀ q : ℝ × ℝ, ‖q-(t,ρ)‖ < R →
      ∀ n : ℕ, ∀ w : Fin n → ℕ,
      ‖sampleScoreRemainder (t,ρ) q w‖ ≤ B*emp w (fun k => (k+1:ℝ)^3)*‖q-(t,ρ)‖^2 := by
  obtain ⟨B,hB,R,hR,bR⟩ := rate_score_taylor_local t ρ ht hρ
  refine ⟨B,hB,R,hR,fun q hq n w => ?_⟩
  let v := q-(t,ρ)
  have coordinate (j : Fin 2) :
      ‖emp w (fun k => rateScore q.1 q.2 k j)-emp w (fun k => rateScore t ρ k j)-
        (v.1*emp w (fun k => rateHessian (t,ρ) k 0 j)+v.2*emp w (fun k => rateHessian (t,ρ) k 1 j))‖ ≤
          B*emp w (fun k => (k+1:ℝ)^3)*‖v‖^2 := by
    have bound (k : ℕ) : ‖rateScore q.1 q.2 k j-rateScore t ρ k j-
        (v.1*rateHessian (t,ρ) k 0 j+v.2*rateHessian (t,ρ) k 1 j)‖ ≤ B*(k+1:ℝ)^3*‖v‖^2 := by
      have h := bR q hq k j
      rw [rate_score_fderiv_apply t ρ ht hρ k j] at h
      exact h
    have empirical := emp_norm_bound w _ _ bound
    simp only [emp_sub,emp_add,emp_const_mul,emp_mul_const] at empirical
    exact empirical
  rw [sampleScoreRemainder,sampleMeanScore,sampleMeanScore,sample_hessian_apply,Prod.norm_def]
  exact max_le (coordinate 0) (coordinate 1)

end YuleFit
