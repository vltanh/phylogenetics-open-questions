module
public import RareStateSelection.Defs
public noncomputable section
namespace RareStateSelection
open Finset Matrix

/-- The replacement vector has unit mass independently of its degeneracy. -/
theorem replace_sum (epsilon : ℝ) : (∑ state : State, replace epsilon state) = 1 := by
  simp [Fin.sum_univ_four, replace]
  ring

/-- The determinant depends only on fidelity. -/
theorem equal_input_fixed_determinant (theta epsilon : ℝ) :
    (equalInput theta (replace epsilon)).det = theta ^ 3 := by
  by_cases h : theta = 0
  · rw [h]; norm_num
    apply Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide)
    funext j
    simp [equalInput]
  · let u : State → ℝ := fun _ => (1-theta)/theta
    let v := replace epsilon
    have hM : equalInput theta v =
        theta • (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v) := by
      ext i j
      simp [equalInput,u, Matrix.one_apply, Matrix.mul_apply]
      split
      · field_simp
      · field_simp
        ring
    rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hu : v ⬝ᵥ u = (1-theta)/theta := by
      unfold dotProduct u
      rw [← Finset.sum_mul]
      change (∑ i : State, replace epsilon i)*((1-theta)/theta) = _
      rw [replace_sum,one_mul]
    rw [hu]
    change theta^4*(1+(1-theta)/theta)=theta^3
    field_simp
    ring

/-- Hellinger distance controls the mass discrepancy on an arbitrary event. -/
theorem hellinger_event_bound {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ)
    (hP : probabilityVector P) (hQ : probabilityVector Q) (event : Finset Ω) :
    |eventMass P event - eventMass Q event| ≤
      2 * Real.sqrt (squaredHellinger P Q * eventMass P event) + squaredHellinger P Q := by
  let d := fun i => |Real.sqrt (P i)-Real.sqrt (Q i)|
  have hpoint (i : Ω) : |P i-Q i| ≤ 2*Real.sqrt (P i)*d i+(d i)^2 := by
    have hp := Real.sq_sqrt (hP.1 i)
    have hq := Real.sq_sqrt (hQ.1 i)
    have hp' := Real.sqrt_nonneg (P i)
    have hq' := Real.sqrt_nonneg (Q i)
    have heq : P i-Q i = (Real.sqrt (P i)+Real.sqrt (Q i))*(Real.sqrt (P i)-Real.sqrt (Q i)) := by
      nlinarith
    have hupper : Real.sqrt (Q i) ≤ Real.sqrt (P i)+d i := by
      dsimp [d]
      linarith [neg_abs_le (Real.sqrt (P i)-Real.sqrt (Q i))]
    rw [heq,abs_mul,abs_of_nonneg (add_nonneg hp' hq')]
    change (Real.sqrt (P i)+Real.sqrt (Q i))*d i ≤ _
    calc
      _ ≤ (2*Real.sqrt (P i)+d i)*d i :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = _ := by ring
  have hsq : ∑ i ∈ event, (d i)^2 ≤ squaredHellinger P Q := by
    unfold squaredHellinger
    simp only [d,sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hm : 0 ≤ eventMass P event := Finset.sum_nonneg fun i _ => hP.1 i
  have hcs : (∑ i ∈ event, Real.sqrt (P i)*d i) ≤
      Real.sqrt (squaredHellinger P Q * eventMass P event) := calc
    _ ≤ Real.sqrt (∑ i ∈ event, (Real.sqrt (P i))^2)*Real.sqrt (∑ i ∈ event, (d i)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt event _ _
    _ ≤ Real.sqrt (eventMass P event)*Real.sqrt (squaredHellinger P Q) := by
      simp only [Real.sq_sqrt (hP.1 _)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_comm (squaredHellinger P Q), Real.sqrt_mul hm]
  calc
    _ = |∑ i ∈ event, (P i-Q i)| := by rw [Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ i ∈ event, |P i-Q i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ event, (2*Real.sqrt (P i)*d i+(d i)^2) := Finset.sum_le_sum fun i _ => hpoint i
    _ = 2*(∑ i ∈ event, Real.sqrt (P i)*d i)+(∑ i ∈ event, (d i)^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp_rw [mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hcs (by norm_num)) hsq

/-- Binary normalized correlations stay in the stated fixed fidelity interval. -/
theorem normalized_edge_correlation {p q theta lo hi : ℝ}
    (positive : 0 < p) (upper : p ≤ 3/4) (child : 0 < q)
    (decreases : q ≤ p) (retained : theta * p ≤ q)
    (lo_pos : 0 < lo) (lo_le : lo ≤ theta) (theta_le : theta ≤ hi) (hi_lt : hi < 1) :
    let correlation := theta * Real.sqrt (p * (1 - p) / (q * (1 - q)))
    lo / 2 ≤ correlation ∧ correlation ≤ Real.sqrt hi := by
  dsimp
  have htheta : 0 < theta := lo_pos.trans_le lo_le
  have hq1 : 0 < 1-q := by linarith
  have hp1 : 0 < 1-p := by linarith
  have hd : 0 < q*(1-q) := mul_pos child hq1
  let ratio := p*(1-p)/(q*(1-q))
  have hratio : 0 ≤ ratio := div_nonneg (mul_nonneg positive.le hp1.le) hd.le
  have hlow : 1/4 ≤ ratio := by
    apply (le_div_iff₀ hd).2
    have h₁ := mul_le_mul_of_nonneg_left (show (1/4:ℝ) ≤ 1-p by linarith) positive.le
    have h₂ : q * (1-q) ≤ p := by nlinarith [sq_nonneg q]
    linarith
  have hmul : theta*(p*(1-p)) ≤ q*(1-q) := calc
    _ = theta*p*(1-p) := by ring
    _ ≤ q*(1-p) := mul_le_mul_of_nonneg_right retained hp1.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) child.le
  have hhigh : ratio ≤ theta⁻¹ := by
    rw [← one_div]
    change p*(1-p)/(q*(1-q)) ≤ 1/theta
    apply (div_le_div_iff₀ hd htheta).2
    simpa [mul_comm, one_mul] using hmul
  constructor
  · have hs := Real.sqrt_le_sqrt hlow
    have he : Real.sqrt (1/4:ℝ) = 1/2 := by
      rw [show (1/4:ℝ) = (1/2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [he] at hs
    exact (div_le_div_of_nonneg_right lo_le (by norm_num)).trans
      (by rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hs htheta.le)
  · have heq : theta * Real.sqrt theta⁻¹ = Real.sqrt theta := by
      calc
        _ = Real.sqrt (theta ^ 2) * Real.sqrt theta⁻¹ := by rw [Real.sqrt_sq htheta.le]
        _ = Real.sqrt theta := by
          rw [← Real.sqrt_mul (sq_nonneg theta)]
          congr 1
          field_simp [htheta.ne']
    calc
      _ ≤ theta * Real.sqrt theta⁻¹ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhigh) htheta.le
      _ = _ := heq
      _ ≤ _ := Real.sqrt_le_sqrt theta_le

end RareStateSelection
