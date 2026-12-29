module

public import FullTripletDP.SharpDefs

@[expose] public section

namespace FullTripletDP

theorem critical_exists : ∃ p, critical p := by
  have h := intermediate_value_Icc' (f := poly)
    (by norm_num : (54243390671549121551 : ℝ) / 10^20 ≤ 54243390671549121552 / 10^20)
    (by unfold poly; fun_prop)
  obtain ⟨p, ⟨hl, hu⟩, he⟩ := h (show (0 : ℝ) ∈ _ from
    ⟨by norm_num [poly], by norm_num [poly]⟩)
  exact ⟨p, hl, hu, he⟩

private theorem critical_den (p : ℝ) (hp : critical p) : 0 < den p := by
  unfold den
  nlinarith only [hp.1, sq_nonneg p]

theorem critical_bounds (p : ℝ) (hp : critical p) :
    831279318458777316 / 10^18 < alpha p ∧ alpha p < 831279318458777317 / 10^18 := by
  let l : ℝ := 54243390671549121551 / 10^20
  let u : ℝ := 54243390671549121552 / 10^20
  have h₀ : 0 ≤ l := by norm_num [l]
  have h₁ : l ≤ p := hp.1
  have h₂ : p ≤ u := hp.2.1
  have h₃ : l^2 ≤ p^2 := by gcongr
  have h₄ : p^2 ≤ u^2 := by gcongr
  have he : alpha p = 8 * (2*p - 1) * (1 + 2*p - 2*p^2) / den p := by
    unfold alpha
    ring
  rw [he, lt_div_iff₀ (critical_den p hp), div_lt_iff₀ (critical_den p hp)]
  have hlo : 8 * (2*l - 1) * (1 + 2*l - 2*u^2) ≤
      8 * (2*p - 1) * (1 + 2*p - 2*p^2) := by
    have h₅ : 0 ≤ 1 + 2*l - 2*u^2 := by norm_num [l, u]
    have h₆ : 0 ≤ 2*l - 1 := by norm_num [l]
    have h₇ : 0 ≤ 2*p - 1 := by linarith
    gcongr
  have hhi : 8 * (2*p - 1) * (1 + 2*p - 2*p^2) ≤
      8 * (2*u - 1) * (1 + 2*u - 2*l^2) := by
    have h₅ : 0 ≤ 1 + 2*p - 2*p^2 := by nlinarith [show (0:ℝ) ≤ 1+2*l-2*u^2 by norm_num [l,u]]
    have h₆ : 0 ≤ 2*u - 1 := by norm_num [u]
    gcongr
  unfold den
  dsimp [l, u] at *
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hlo, hhi]

theorem critical_coarse (p : ℝ) (hp : critical p) :
    54 / 100 ≤ p ∧ p ≤ 55 / 100 ∧ 83 / 100 ≤ alpha p ∧ alpha p ≤ 84 / 100 := by
  obtain ⟨hl, hu⟩ := critical_bounds p hp
  exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith, by linarith⟩

theorem square_identity (r x z t : ℝ) :
    12 * r * (r * ((1 + t)^3 - t^3) - homogeneous x (1 - x - z) z t) =
      (6*r*t - (slope x - 3*r))^2 + gap r x + 9/2*r*x*(4*z - 2 + x)^2 := by
  unfold homogeneous gap slope projected
  ring

set_option maxHeartbeats 1200000 in
theorem gap_identity (p x : ℝ) (hp : critical p) :
    gap (alpha p) x = (x - p)^2 * quotient p (alpha p) x := by
  have hd := (critical_den p hp).ne'
  have h : gap (alpha p) x = (x - p)^2 * quotient p (alpha p) x +
      3 * (2*p^2 - 2*p - 1) * poly p / (den p)^2 := by
    unfold gap alpha projected slope quotient poly
    field_simp
    unfold den
    ring
  rw [hp.2.2, mul_zero, zero_div, add_zero] at h
  exact h

theorem quotient_pos (p x : ℝ) (hp : critical p) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    0 < quotient p (alpha p) x := by
  obtain ⟨hl, hu, hr, ht⟩ := critical_coarse p hp
  have h₂ : 28 ≤ -72*p - 9*alpha p/2 + 72 := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ h₀
  have h₄ : p^2 ≤ (55/100 : ℝ)^2 := by nlinarith
  have h₅ : p * alpha p ≤ (55/100 : ℝ) * (84/100) :=
    mul_le_mul hu ht (by linarith) (by norm_num)
  unfold quotient
  nlinarith only [h₃, h₄, h₅, hl, ht, h₁, mul_nonneg h₀ (sub_nonneg.mpr h₁)]


set_option maxHeartbeats 2500000 in
theorem elimination (p : ℝ) (hp : critical p) : sextic ((1 + alpha p) / 3) = 0 := by
  have hd := (critical_den p hp).ne'
  have h : sextic ((1 + alpha p) / 3) = 64 * poly p *
      (75497472*p^12 + 229638144*p^11 - 1519403008*p^10 - 3401540608*p^9 +
       16533609480*p^8 - 10728773616*p^7 - 13278534690*p^6 + 16351120782*p^5 -
       2868953205*p^4 - 2325813888*p^3 + 773687208*p^2 + 71324960*p - 35307472) /
      (den p)^6 := by
    unfold sextic alpha poly
    field_simp
    unfold den
    ring
  rw [hp.2.2, mul_zero, zero_mul, zero_div] at h
  exact h

theorem sextic_mono : StrictMonoOn sextic (Set.Icc (61 / 100) (62 / 100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold sextic; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hl, hu⟩ := hx
  have he : deriv sextic x = 354294*x^5 - 25478550*x^4 + 442097028*x^3 +
      623149848*x^2 - 425861280*x - 6938112 := by
    unfold sextic
    have h := hasDerivAt_id' x
    have hh := (((((((h.pow 6).const_mul 59049).sub ((h.pow 5).const_mul 5095710)).add
      ((h.pow 4).const_mul 110524257)).add ((h.pow 3).const_mul 207716616)).sub
      ((h.pow 2).const_mul 212930640)).sub (h.const_mul 6938112)).add_const 21413824
    exact hh.deriv.trans (by norm_num; ring)
  have h₀ : 0 < x := by linarith
  have h₂ : (61/100 : ℝ)^2 ≤ x^2 := by gcongr
  have h₃ : (61/100 : ℝ)^3 ≤ x^3 := by gcongr
  have h₄ : x^4 ≤ (62/100 : ℝ)^4 := by gcongr
  rw [he]
  linarith only [h₂, h₃, h₄, hu, pow_nonneg h₀.le 5]

end FullTripletDP
