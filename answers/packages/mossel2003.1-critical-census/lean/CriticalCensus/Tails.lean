module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem tail_bound {R r p q : ℝ} (hR : 1 ≤ R) (hr : R ≤ r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 + r^2) * |p-q| ≤ 2 / R^2 * (r^4 * p + r^4 * q) := by
  have hR' := zero_lt_one.trans_le hR
  have hrr : R^2 ≤ r^2 := pow_le_pow_left₀ hR'.le hr 2
  have hdiff : |p-q| ≤ p+q := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hb : 1 + r^2 ≤ 2 / R^2 * r^4 := by
    calc
      _ ≤ 2 * r^2 := by linarith only [one_le_pow₀ (hR.trans hr) (n := 2)]
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR')]
        calc
          _ ≤ 2 * r^2 * r^2 := mul_le_mul_of_nonneg_left hrr (by positivity)
          _ = _ := by ring
  rw [← mul_add, ← mul_assoc]
  exact mul_le_mul hb hdiff (abs_nonneg _) (by positivity)

theorem cutoff {d : ℕ} {p q : Vec d → ℝ} (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (ip : Integrable p) (iq : Integrable q) {x : Vec d} {R E : ℝ}
    (hR : 1 ≤ R) (hE : ∀ z, |p z - q z| ≤ E)
    (ip₄ : Integrable (fun z => ‖z-x‖^4 * p z))
    (iq₄ : Integrable (fun z => ‖z-x‖^4 * q z)) :
    Integrable (weighted p q x) ∧
      (∫ z, weighted p q x z) ≤
        2 * 2^d * R^(d+2) * E + 2 / R^2 *
          ((∫ z, ‖z-x‖^4 * p z) + ∫ z, ‖z-x‖^4 * q z) := by
  let g := (Metric.closedBall x R).indicator (fun _ => 2 * R^2 * E)
  let f (z : Vec d) := 2 / R^2 * (‖z-x‖^4 * p z + ‖z-x‖^4 * q z)
  have ig : Integrable g := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
    exact integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne
  have hf : Integrable f := (ip₄.fun_add iq₄).const_mul _
  have hb (z : Vec d) : weighted p q x z ≤ g z + f z := by
    by_cases hz : z ∈ Metric.closedBall x R
    · have htail : 0 ≤ f z := by
        have hpz := hp z
        have hqz := hq z
        unfold f
        positivity
      refine le_trans ?_ (le_add_of_nonneg_right htail)
      unfold g weighted
      rw [Set.indicator_of_mem hz]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hsq : ‖z-x‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
      have hr : 1 + ‖z-x‖^2 ≤ 2 * R^2 := by
        linarith only [hsq, one_le_pow₀ hR (n := 2)]
      exact mul_le_mul hr (hE z) (abs_nonneg _) (by positivity)
    · unfold g
      rw [Set.indicator_of_notMem hz, zero_add]
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      exact tail_bound hR hz.le (hp z) (hq z)
  have iw : Integrable (weighted p q x) := by
    refine (ig.fun_add hf).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have hc : Continuous (fun z : Vec d => 1 + ‖z-x‖^2) := by fun_prop
      exact hc.aestronglyMeasurable.mul (ip.sub iq).abs.aestronglyMeasurable
    · have hw : 0 ≤ weighted p q x z := by unfold weighted; positivity
      rw [Real.norm_of_nonneg hw]
      exact hb z
  refine ⟨iw, (integral_mono iw (ig.fun_add hf) hb).trans_eq ?_⟩
  have hvol : volume.real (Metric.closedBall x R) = (2 * R)^d := by
    rw [measureReal_def, Real.volume_pi_closedBall x (zero_le_one.trans hR), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_add ig hf]
  unfold g f
  rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, hvol, smul_eq_mul,
    integral_const_mul, integral_add ip₄ iq₄, mul_pow, pow_add]
  ring

end CriticalCensus
