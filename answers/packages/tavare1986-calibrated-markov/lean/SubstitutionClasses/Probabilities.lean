module

public import SubstitutionClasses.Defs

@[expose] public section

namespace SubstitutionClasses

theorem classes_partition (w : Base → Base → ℝ) :
    classMass w .transition + classMass w .transversion = offDiagonal w := by
  unfold classMass offDiagonal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · simp [classify, h]
  · by_cases g : i.val % 2 = j.val % 2 <;> simp [classify, h, g]

theorem classes_normalize (w : Base → Base → ℝ) (h : offDiagonal w ≠ 0) :
    amongChanges w .transition + amongChanges w .transversion = 1 := by
  unfold amongChanges
  rw [← add_div, classes_partition, div_self h]

theorem flux_nonnegative (π : Base → ℝ) (Q : Base → Base → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hQ : ∀ i j, i ≠ j → 0 ≤ Q i j) :
    0 ≤ classMass (flux π Q) .transition ∧ 0 ≤ classMass (flux π Q) .transversion := by
  constructor <;> unfold classMass <;> apply Finset.sum_nonneg <;> intro i _ <;>
    apply Finset.sum_nonneg <;> intro j _ <;> split_ifs with h
  all_goals try positivity
  all_goals
    apply mul_nonneg (hπ i)
    apply hQ
    intro he
    simp [classify, he] at h

theorem classMass_scaled (a : ℝ) (w : Base → Base → ℝ) (c : Change) :
    classMass (scaled a w) c = a * classMass w c := by
  unfold classMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [scaled]

theorem amongChanges_scaled (a : ℝ) (ha : a ≠ 0) (w : Base → Base → ℝ) (c : Change) :
    amongChanges (scaled a w) c = amongChanges w c := by
  have hm : offDiagonal (scaled a w) = a * offDiagonal w := by
    rw [← classes_partition (scaled a w), classMass_scaled, classMass_scaled,
      ← mul_add, classes_partition]
  unfold amongChanges
  rw [classMass_scaled, hm, mul_div_mul_left _ _ ha]

/-- Multiplying each stationary jump rate by a shared positive elapsed time
does not change its class probability among expected substitution counts. -/
theorem event_probabilities (π : Base → ℝ) (Q : Base → Base → ℝ) {duration : ℝ}
    (h : 0 < duration) :
    amongChanges (scaled duration (flux π Q)) .transition = amongChanges (flux π Q) .transition ∧
    amongChanges (scaled duration (flux π Q)) .transversion = amongChanges (flux π Q) .transversion :=
  ⟨amongChanges_scaled duration h.ne' _ _, amongChanges_scaled duration h.ne' _ _⟩

theorem reversible_pair (π : Base → ℝ) (P : Base → Base → ℝ) (h : detailedBalance π P) :
    pairTable π P = flux π (twoSteps P) := by
  funext i j
  unfold pairTable flux twoSteps
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [h x i]
  ring

theorem path_scale (t c : ℝ) (h : c ≠ 0) (Q : Base → Base → ℝ) :
    pathArgument (t / c) (scaled c Q) = pathArgument t Q := by
  funext i j
  simp only [pathArgument, scaled]
  field_simp

set_option maxRecDepth 1024 in
/-- At the indicated Kimura spectral values, the endpoint transition
proportion is one half and the event transition proportion is three fifths. -/
theorem kimura_example :
    amongChanges (flux uniform (kimuraRates 3 1)) .transition = 3 / 5 ∧
    amongChanges (flux uniform (kimuraKernel (1 / 2) (1 / 4))) .transition = 1 / 2 := by
  simp only [amongChanges, classMass, offDiagonal, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [flux, uniform, kimuraRates, kimuraKernel, classify, Fin.ext_iff]

theorem kimura_example_at_log_time :
    let duration := Real.log 2 / 4
    amongChanges (flux uniform (kimuraRates 3 1)) .transition = 3 / 5 ∧
    amongChanges (flux uniform (kimuraKernel (Real.exp (-4 * duration)) (Real.exp (-8 * duration))))
      .transition = 1 / 2 := by
  dsimp
  have h₁ : Real.exp (-4 * (Real.log 2 / 4)) = 1 / 2 := by
    rw [show -4 * (Real.log 2 / 4) = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have h₂ : Real.exp (-8 * (Real.log 2 / 4)) = 1 / 4 := by
    rw [show -8 * (Real.log 2 / 4) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  simpa only [h₁, h₂] using kimura_example

end SubstitutionClasses
