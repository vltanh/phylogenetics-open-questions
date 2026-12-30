module

public import FullTripletDP.Continuous
public import FullTripletDP.Stationary

@[expose] public section

namespace FullTripletDP

theorem tight_inequality (p x z t : ℝ) (hp : critical p) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    homogeneous x (1 - x - z) z t ≤ alpha p * ((1 + t)^3 - t^3) ∧
    (homogeneous x (1 - x - z) z t = alpha p * ((1 + t)^3 - t^3) ↔
      x = p ∧ z = (2-p)/4 ∧ t = (slope p - 3 * alpha p) / (6 * alpha p)) := by
  obtain ⟨hl, _, hr, _⟩ := critical_coarse p hp
  have ha : 0 < alpha p := by linarith
  have hq := quotient_pos p x hp h₀ h₁
  have he := square_identity (alpha p) x z t
  rw [gap_identity p x hp] at he
  have hn : 0 ≤ (x - p)^2 * quotient p (alpha p) x := by positivity
  have hz : 0 ≤ 9/2*alpha p*x*(4*z - 2 + x)^2 := by positivity
  have ht := sq_nonneg (6*alpha p*t - (slope x - 3*alpha p))
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right (a := 12 * alpha p) _ (by positivity)
    linarith only [he, hn, hz, ht]
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at he
    have hx : (x - p)^2 * quotient p (alpha p) x = 0 := by linarith
    have hzz : 9/2*alpha p*x*(4*z - 2 + x)^2 = 0 := by linarith
    have htt : (6*alpha p*t - (slope x - 3*alpha p))^2 = 0 := by linarith
    have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_right hq.ne'))
    subst x
    have hp' : 0 < p := by linarith
    have hh : 0 < 9/2 * alpha p * p := by positivity
    have := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzz).resolve_left hh.ne')
    refine ⟨rfl, by linarith, ?_⟩
    rw [eq_div_iff (by positivity)]
    linarith only [sq_eq_zero_iff.mp htt]
  · rintro ⟨rfl, rfl, rfl⟩
    have hv : 6*alpha x*((slope x - 3*alpha x)/(6*alpha x)) -
        (slope x - 3*alpha x) = 0 := by field_simp; ring
    rw [hv, sub_self, show 4*((2-x)/4)-2+x = 0 by ring] at he
    have hq' : 0 < 12 * alpha x := by positivity
    symm
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show 12 * alpha x * _ = 0 from he.trans (by ring))).resolve_left hq'.ne'

theorem sharp_value (p : ℝ) (hp : critical p) : infExcess = alpha p := by
  apply le_antisymm
  · exact normalized_upper _ fun x z t hx hy => (tight_inequality p x z t hp hx hy).1
  let z := (2 - p) / 4
  let t := (slope p - 3 * alpha p) / (6 * alpha p)
  obtain ⟨hl, hu, hr, ht⟩ := critical_coarse p hp
  have h₀ : 0 < p := by linarith
  have h₁ : p ≤ 1 := by linarith
  have h₂ : 0 < alpha p := by linarith
  have h₃ : 0 < t := by
    apply div_pos _ (by positivity)
    unfold slope
    nlinarith [mul_nonneg h₀.le (sub_nonneg.mpr h₁)]
  have he := (tight_inequality p p z t hp h₀.le h₁).2.mpr ⟨rfl, rfl, rfl⟩
  have hv := real_bound p (1 - p - z) z t h₀ (by unfold z; linarith)
    (by unfold z; linarith) h₃
  rw [he, show p + (1 - p - z) + z = 1 by ring] at hv
  exact le_of_mul_le_mul_right hv (by nlinarith [sq_nonneg t])

theorem exact_limit :
    let τ := (1 + infExcess) / 3
    610426439486259105 / 10^18 < τ ∧ τ < 610426439486259106 / 10^18 ∧
    sextic τ = 0 ∧
    (∀ z ∈ Set.Icc (61/100 : ℝ) (62/100), sextic z = 0 → z = τ) ∧
    Filter.Tendsto (fun n => (1 + ratio n) / 3) Filter.atTop (nhds τ) ∧
    ∀ n, τ ≤ (1 + ratio n) / 3 := by
  obtain ⟨p, hp⟩ := critical_exists
  have he := sharp_value p hp
  obtain ⟨hl, hu⟩ := critical_bounds p hp
  have ht : sextic ((1 + infExcess) / 3) = 0 := by rw [he]; exact elimination p hp
  have hm : (1 + infExcess) / 3 ∈ Set.Icc (61/100 : ℝ) (62/100) :=
    ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith, ht,
    fun z hz h => sextic_mono.injOn hz hm (h.trans ht.symm),
    (ratio_limit.1.const_add 1).div_const 3, fun n => by linarith [ratio_limit.2 n]⟩

end FullTripletDP
