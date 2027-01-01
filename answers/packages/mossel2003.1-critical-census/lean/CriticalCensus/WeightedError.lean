module

public import CriticalCensus.Tails
public import CriticalCensus.UnitMass
public import CriticalCensus.NormalTails

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem weighted_error {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    {K C : ℝ} (hK : 0 < K) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : Vec d, ∀ p : Vec d → ℝ, (∀ z, 0 ≤ p z) →
      Integrable p → (∫ z, p z) = 1 →
      Integrable (fun z => ‖z-x‖^4 * p z) → (∫ z, ‖z-x‖^4 * p z) ≤ C →
      ∀ R E : ℝ, 1 ≤ R → 0 ≤ E → (∀ z, |p z - K * density V (z-x)| ≤ E) →
      let w := weighted p (fun z => density V (z-x)) x
      Integrable w ∧ (∫ z, w z) ≤ D * (R^(d+2) * E + 1/R^2) := by
  obtain ⟨G,hG,hm⟩ := normal_moments hd hV
  let T := 2 * (2:ℝ)^d + 2 * (C + K*G)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨(1 + G) * T, by positivity, ?_⟩
  intro x p hp ip mp ip₄ hp₄ R E hR hE hb w
  let q := fun z => density V (z-x)
  obtain ⟨hq,_,iq,mq⟩ := density_law hd hV x
  obtain ⟨iq₂,hq₂,iq₄,hq₄⟩ := hm x
  have hscale : (fun z => ‖z-x‖^4 * (K * q z)) = fun z => K * (‖z-x‖^4 * q z) := by
    funext z
    ring
  obtain ⟨iw,hw⟩ := cutoff hp (q := fun z => K * q z)
    (fun z => mul_nonneg hK.le (hq z)) ip (iq.const_mul K) hR hb ip₄
    (by rw [hscale]; exact iq₄.const_mul K)
  obtain ⟨i,h⟩ := unit_mass_error ip iq hq mp mq iw iq₂
  refine ⟨i, h.trans ?_⟩
  rw [mul_assoc (1+G)]
  apply mul_le_mul (add_le_add le_rfl hq₂) _ (integral_nonneg fun _ =>
    mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
  refine hw.trans ?_
  change _ + _ * (_ + ∫ z, ‖z-x‖^4 * (K * q z)) ≤ _
  rw [hscale, integral_const_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hp₄ (mul_le_mul_of_nonneg_left hq₄ hK.le)) (by positivity))).trans ?_
  have hr : 0 < R := zero_lt_one.trans_le hR
  unfold T
  rw [← sub_nonneg]
  ring_nf
  positivity

end CriticalCensus
