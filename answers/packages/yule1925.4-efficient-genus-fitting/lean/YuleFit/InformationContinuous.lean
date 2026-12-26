module
public import YuleFit.HessianExpectation
public import YuleFit.ScoreModelGeometry
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma information_entry_continuousAt (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) (i j : Fin 2) :
    ContinuousAt (fun q : ℝ × ℝ => information q.1 q.2 i j) (t,ρ) := by
  let a := cutoff t
  let θ := 1/ρ
  have ha : 0 < a := (cutoff_valid t ht).1
  have hb : a < 1 := (cutoff_valid t ht).2
  have hθ : 0 < θ := one_div_pos.mpr hρ
  have b0 : 0 ≤ 1-a/2 := by linarith
  obtain ⟨B,hB,ev⟩ := rate_tensors_locally_bounded t ρ ht hρ
  have rawN : Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1) ∈ nhds (a,θ) :=
    prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))
  have evRaw : ∀ᶠ q in nhds (t,ρ), parameterCoordinates q ∈ Set.Icc (a/2) ((a+1)/2) ×ˢ Set.Icc (θ/2) (θ+1) :=
    (parameter_coordinates_contDiffAt 0 t ρ hρ).continuousAt.eventually rawN
  obtain ⟨R,hR,bR⟩ := Metric.eventually_nhds_iff.mp (ev.and evRaw)
  let p := (t,ρ)
  let F : ℕ → (ℝ × ℝ) → ℝ := fun k q => parameterProbability q k*rateScore q.1 q.2 k i*rateScore q.1 q.2 k j
  have bound : ∀ k q, q ∈ Metric.ball p R → ‖F k q‖ ≤ ((θ+2)*B^2)*((k+1:ℝ)^2*(1-a/2)^k) := by
    intro k q hq
    have good := bR hq
    have qa : 0 < cutoff q.1 := (cutoff_valid q.1 good.1.1).1
    have qb : cutoff q.1 < 1 := (cutoff_valid q.1 good.1.1).2
    have qθ : 0 < 1/q.2 := one_div_pos.mpr good.1.2.1
    have pbound : ‖parameterProbability q k‖ ≤ (θ+2)*(1-a/2)^k := by
      calc
        _ ≤ (1+1/q.2)*(1-cutoff q.1)^k := probability_geometric_explicit _ _ qa qb qθ k
        _ ≤ (θ+2)*(1-a/2)^k := mul_le_mul
          (by have := good.2.2.2; change 1/q.2 ≤ θ+1 at this; linarith)
          (pow_le_pow_left₀ (sub_pos.mpr qb).le (by have := good.2.1.1; change a/2 ≤ cutoff q.1 at this; linarith) k)
          (by positivity) (by positivity)
    change ‖parameterProbability q k*rateScore q.1 q.2 k i*rateScore q.1 q.2 k j‖ ≤ _
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (((θ+2)*(1-a/2)^k)*(B*(k+1:ℝ)))*(B*(k+1:ℝ)) := by
        exact mul_le_mul (mul_le_mul pbound ((good.1.2.2 k).1 i) (norm_nonneg _) (by positivity))
          ((good.1.2.2 k).1 j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have cont (k : ℕ) : ContinuousOn (F k) (Metric.ball p R) := by
    intro q hq
    have good := (bR hq).1
    have pp := (probability_parameter_contDiffAt 0 q.1 q.2 good.1 good.2.1 k).continuousAt
    have si := (rate_score_coordinate_contDiffAt 0 q.1 q.2 good.1 good.2.1 k i).continuousAt
    have sj := (rate_score_coordinate_contDiffAt 0 q.1 q.2 good.1 good.2.1 k j).continuousAt
    exact (pp.mul si |>.mul sj).continuousWithinAt
  have hu := (geometric_shifted_power_summable (a/2) (by linarith) (by linarith) 2).mul_left ((θ+2)*B^2)
  have result := (continuousOn_tsum cont hu bound).continuousAt (Metric.ball_mem_nhds p hR)
  exact result

lemma information_continuousAt (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ContinuousAt (fun q : ℝ × ℝ => information q.1 q.2) (t,ρ) :=
  continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun j => information_entry_continuousAt t ρ ht hρ i j))

lemma inverse_information_continuousAt (t ρ : ℝ) (ht : 0 < t) (hρ : 0 < ρ) :
    ContinuousAt (fun q : ℝ × ℝ => (information q.1 q.2)⁻¹) (t,ρ) := by
  have detnonzero := (information_posDef_core t ρ ht hρ).det_pos.ne'
  have invcont : ContinuousAt Ring.inverse (information t ρ).det := by
    have eq : (Ring.inverse : ℝ → ℝ)=Inv.inv := funext Ring.inverse_eq_inv
    rw [eq]
    exact continuousAt_inv₀ detnonzero
  change ContinuousAt (Inv.inv ∘ (fun q : ℝ × ℝ => information q.1 q.2)) (t,ρ)
  exact (continuousAt_matrix_inv _ invcont).comp (f := fun q : ℝ × ℝ => information q.1 q.2) (x := (t,ρ)) (information_continuousAt t ρ ht hρ)

end YuleFit
