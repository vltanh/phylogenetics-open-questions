module

public import CriticalCensus.Duality

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem density_support {d : ℕ} {V : Channel d} (hV : V.PosDef) (x a z : Vec d) :
    density V (z-x) * (1 + dotProduct a (V⁻¹.mulVec (z-x)) - form V⁻¹ a / 2) ≤
      density V (z-(x+a)) := by
  have hshift : bell V (z - (x + a)) = bell V (z - x) *
      Real.exp (dotProduct a (V⁻¹.mulVec (z - x)) - form V⁻¹ a / 2) := by
    rw [bell, bell, ← Real.exp_add]
    congr 1
    rw [sub_add_eq_sub_sub]
    simp only [form, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      hV.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := z - x) (y := a)]
    ring
  rw [density, density, hshift, mul_div_right_comm]
  apply mul_le_mul_of_nonneg_left
  · rw [add_sub_assoc, add_comm 1]
    exact Real.add_one_le_exp _
  · exact div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)

private theorem dot_bound {d : ℕ} (x y : Vec d) :
    dotProduct x y ≤ (d : ℝ) * ‖x‖ * ‖y‖ := by
  unfold dotProduct
  calc
    _ ≤ ∑ i, ‖x i * y i‖ := (Real.le_norm_self _).trans (norm_sum_le _ _)
    _ ≤ ∑ _i : Fin d, ‖x‖ * ‖y‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem leverage_shift {d r H : ℕ} {B W : Channel d} {K : ℝ} (hk : 0 < K)
    (hl : leverage B W H K) (hs : W.transpose = W) (ho : observed B W H)
    (hr : H ≤ r) (w : Vec d) :
    form (gramian B W r)⁻¹ ((B^r).transpose.mulVec w) ≤
      ((d:ℝ)^2 * K / ((r:ℝ)+1)) * ‖w‖^2 := by
  let G := gramian B W r
  let a := (B ^ r).transpose.mulVec w
  let v := G⁻¹.mulVec a
  let q := form G⁻¹ a
  have hG : G.PosDef := gramian_posDef hs ho hr
  have henergy : energy B W r v = q := by
    have hv : G.mulVec v = a := by
      unfold v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'),
        Matrix.one_mulVec]
    rw [energy_identity]
    change dotProduct v (G.mulVec v) = dotProduct a v
    rw [hv, dotProduct_comm]
  have hpair : q = dotProduct ((B ^ r).mulVec v) w := by
    change dotProduct ((B ^ r).transpose.mulVec w) v = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hlev := hl r hr v
  rw [henergy] at hlev
  have hq₀ : 0 ≤ q := (dual_cauchy B W hs ho hr v a).1
  change q ≤ _
  rcases hq₀.eq_or_lt with hz | hq
  · rw [← hz]
    positivity
  have hdot := hpair.le.trans (dot_bound _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ = ((r : ℝ) + 1) * q ^ 2 := by ring
    _ ≤ ((r : ℝ) + 1) * ((d : ℝ) * ‖(B ^ r).mulVec v‖ * ‖w‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hdot 2) (by positivity)
    _ = (d : ℝ) ^ 2 * ‖w‖ ^ 2 * (((r : ℝ) + 1) * ‖(B ^ r).mulVec v‖ ^ 2) := by ring
    _ ≤ (d : ℝ) ^ 2 * ‖w‖ ^ 2 * (K * q) := mul_le_mul_of_nonneg_left hlev (by positivity)
    _ = _ := by ring

end CriticalCensus
