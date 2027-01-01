module

public import ReversibleGamma.Defs
public import ReversibleGamma.Calibration
public import ReversibleGamma.Gamma

@[expose] public noncomputable section

namespace ReversibleGamma

open MeasureTheory ProbabilityTheory Set
open Real (exp)

private lemma exp_int (r : Rates) (t c : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun z : ℝ => gammaPDFReal r.shape 1 z * (c * exp (-(t*z)))) (Ioi 0) := by
  have h₁ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s := r.shape-1) (p := 1) (b := 1+t) (by linarith [r.shape_pos])
    (by norm_num) (by linarith)
  have h₂ : IntegrableOn (fun z : ℝ =>
      (c / Real.Gamma r.shape) * (z ^ (r.shape-1) * exp (-(1+t) * z ^ (1:ℝ)))) (Ioi 0) :=
    Integrable.const_mul h₁ _
  apply h₂.congr_fun _ measurableSet_Ioi
  intro z hz
  change 0 < z at hz
  simp only [gammaPDFReal, ite_eq_left hz.le, Real.one_rpow, one_mul, Real.rpow_one]
  rw [show -(1+t)*z = -z + -(t*z) by ring, Real.exp_add]
  ring

private lemma avg_sum {I : Type*} [Fintype I] (r : Rates) (c t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    average r (fun z => ∑ i, c i * exp (-(t i*z))) =
      ∑ i, c i * survival r.p r.shape (t i) := by
  unfold average
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Finset.mul_sum]
  have h (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun z => gammaPDFReal r.shape 1 z * (c i * exp (-(t i*z))))
      (volume.restrict (Ioi 0)) := exp_int r (t i) (c i) (ht i)
  rw [integral_finsetSum _ h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← gamma_survival r.p r.shape _ r.shape_pos (ht i)]
  simp_rw [mul_left_comm (gammaPDFReal _ _ _) (c i), integral_const_mul]
  ring

private lemma wt_flip {Ω : Type*} [Fintype Ω] (π f g : Ω → ℝ) :
    weight π f g = weight π g f := by
  unfold weight
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma leaving {Ω I : Type*} [Fintype Ω] [Fintype I] {π : Ω → ℝ} {U : I → Ω → ℝ}
    (hu : Modes π U) (v : I → ℝ) (a b z : ℝ) (i j : I) :
    action π U (fun n => exp (-(a*v n*z))) (U i) * action π U (fun n => exp (-(b*v n*z))) (U j) =
      fun x => exp (-((a*v i+b*v j)*z)) * (U i * U j) x := by
  rw [action_mode hu, action_mode hu]
  funext x
  simp only [Pi.mul_apply, add_mul, neg_add, Real.exp_add]
  ring

/-- The mixed fourth moment of an invariant and continuous gamma mixture,
with the same random rate on every edge of the quartet.  Paper `eq:four`. -/
theorem fourth_moment {Ω I : Type*} [Fintype Ω] [Fintype I]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ)
    (hu : Modes π U) (hv : ∀ i, 0 ≤ v i)
    (r : Rates) (g : Geometry) (i j k l : I) :
    average r (prune π U v g (U i) (U j) (U k) (U l)) =
      ∑ m, weight π (U i * U j) (U m) * weight π (U k * U l) (U m) *
        survival r.p r.shape (g.a*v i + g.b*v j + g.c*v k + g.d*v l + g.e*v m) := by
  let t := fun m => g.a*v i + g.b*v j + g.c*v k + g.d*v l + g.e*v m
  have ht (m : I) : 0 ≤ t m := by
    have ha := g.a_nn
    have hb := g.b_pos
    have hc := g.c_nn
    have hd := g.d_pos
    have he := g.e_nonneg
    have h₁ := hv i
    have h₂ := hv j
    have h₃ := hv k
    have h₄ := hv l
    have h₅ := hv m
    dsimp [t]
    positivity
  rw [← avg_sum r (fun m => weight π (U i * U j) (U m) * weight π (U k * U l) (U m)) t ht]
  apply congrArg (average r)
  funext z
  unfold prune
  dsimp only
  rw [leaving hu, leaving hu, wt_flip, action_formula]
  apply Finset.sum_congr rfl
  intro m _
  rw [wt_flip π (U m), weight_scale, wt_flip π (U m), weight_scale]
  simp only [t, add_mul, neg_add, Real.exp_add]
  ring

end ReversibleGamma
