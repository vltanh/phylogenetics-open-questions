module

public import RareTransfer.Defs

public section

open scoped BigOperators

namespace RareTransfer

private theorem expect_mixture {X : Type} [Fintype X] (eta : ℝ) (p q g : X → ℝ) :
    expect (mixture eta p q) g = (1 - eta) * expect p g + eta * expect q g := by
  simp only [expect, mixture, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private theorem adverse_maximizer {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) :
    ∃ x, -g x = adverse g ∧ ∀ y, -g y ≤ -g x := by
  obtain ⟨x, -, h⟩ := Finset.exists_max_image Finset.univ (fun x => -g x) Finset.univ_nonempty
  refine ⟨x, ?_, fun y => h y (Finset.mem_univ _)⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x, rfl⟩, fun _ ⟨y, hy⟩ => hy ▸ h y (Finset.mem_univ _)⟩

/-- An arbitrary alignment law attains the adverse mixture margin at a point mass. -/
theorem worst_margin {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (_hp : IsLaw p) (eta : ℝ) (etaLower : 0 ≤ eta) (_etaUpper : eta ≤ 1) :
    (∀ q : X → ℝ, IsLaw q →
      (1 - eta) * expect p g - eta * adverse g ≤ expect (mixture eta p q) g) ∧
    ∃ q : X → ℝ, IsLaw q ∧
      expect (mixture eta p q) g = (1 - eta) * expect p g - eta * adverse g := by
  classical
  obtain ⟨x, hx, hmax⟩ := adverse_maximizer g
  constructor
  · intro q hq
    have hbound : -adverse g ≤ expect q g := by
      calc
        -adverse g = ∑ y, q y * (-adverse g) := by
          rw [← Finset.sum_mul, hq.2, one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ (hq.1 y)
          linarith [hmax y]
    rw [expect_mixture, sub_eq_add_neg, ← mul_neg]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hbound etaLower) _
  · let q (y : X) : ℝ := if y = x then 1 else 0
    refine ⟨q, ⟨fun y => by simp [q, apply_ite], ?_⟩, ?_⟩
    · simp [q]
    · have he : expect q g = g x := by
        simp [expect, q, ite_mul, Finset.sum_ite_eq']
      rw [expect_mixture, he, ← hx]
      ring

/-- The strict margin holds uniformly over all contaminating laws exactly below the radius. -/
theorem sharp_radius {X T : Type} [Fintype X] [Nonempty X]
    (p : X → ℝ) (hp : IsLaw p) (g : T → X → ℝ) (target : T)
    (positive : ∀ t, t ≠ target → 0 < expect p (g t))
    (adversePositive : ∀ t, t ≠ target → 0 < adverse (g t))
    (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ (q : X → ℝ), IsLaw q → ∀ t, t ≠ target → 0 < expect (mixture eta p q) (g t))
      ↔ ∀ t, t ≠ target → eta < pairRadius p (g t) := by
  constructor
  · intro hall t ht
    obtain ⟨q, hq, hmin⟩ := (worst_margin p (g t) hp eta etaLower etaUpper).2
    have h := hall q hq t ht
    rw [hmin] at h
    rw [pairRadius, lt_div_iff₀ (add_pos (positive t ht) (adversePositive t ht))]
    linarith
  · intro hratio q hq t ht
    have h := hratio t ht
    rw [pairRadius, lt_div_iff₀ (add_pos (positive t ht) (adversePositive t ht))] at h
    exact (show 0 < (1 - eta) * expect p (g t) - eta * adverse (g t) by linarith).trans_le
      ((worst_margin p (g t) hp eta etaLower etaUpper).1 q hq)

/-- The Poisson no-event probability gives the logarithmic sufficient intensity bound. -/
theorem rate_threshold {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (hp : IsLaw p) (positive : 0 < expect p g)
    (adversePositive : 0 < adverse g) (intensity : ℝ) (nonnegative : 0 ≤ intensity)
    (belowThreshold : intensity < Real.log (1 + expect p g / adverse g)) :
    ∀ q : X → ℝ, IsLaw q →
      0 < expect (mixture (transferChance intensity) p q) g := by
  intro q hq
  have hη₀ : 0 ≤ transferChance intensity := by
    unfold transferChance
    have he := Real.exp_le_exp.mpr (show -intensity ≤ 0 by linarith)
    rw [Real.exp_zero] at he
    linarith
  have hη₁ : transferChance intensity ≤ 1 := by
    unfold transferChance
    linarith [Real.exp_pos (-intensity)]
  have hexp := Real.exp_lt_exp.mpr belowThreshold
  rw [Real.exp_log (by positivity)] at hexp
  have hpos := (lt_div_iff₀ adversePositive).mp (show Real.exp intensity - 1 < expect p g / adverse g by linarith)
  have hclean : 0 <
      (1 - transferChance intensity) * expect p g - transferChance intensity * adverse g := by
    unfold transferChance
    rw [Real.exp_neg]
    have hi := Real.exp_pos intensity
    have hid : (1 - (1 - (Real.exp intensity)⁻¹)) * expect p g -
        (1 - (Real.exp intensity)⁻¹) * adverse g =
        (expect p g - (Real.exp intensity - 1) * adverse g) / Real.exp intensity := by
      field_simp
      ring
    rw [hid]
    exact div_pos (sub_pos.mpr hpos) hi
  exact hclean.trans_le ((worst_margin p g hp _ hη₀ hη₁).1 q hq)

end RareTransfer
