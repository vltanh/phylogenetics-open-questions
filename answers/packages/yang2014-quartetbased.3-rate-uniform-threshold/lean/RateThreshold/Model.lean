module

public import RateThreshold.Defs

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RateThreshold

theorem kernel_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (a b : Base) :
    0 ≤ kernel x a b := by
  have hsub : 0 ≤ 1-x := sub_nonneg.mpr hx'
  unfold kernel
  split_ifs <;> positivity

theorem kernel_row (x : ℝ) (a : Base) : ∑ b : Base, kernel x a b = 1 := by
  fin_cases a <;> norm_num [kernel, Fin.sum_univ_succ] <;> ring

theorem joint_swap_left (x y : ℝ) (a b c d : Base) :
    joint x x x x y b a c d = joint x x x x y a b c d := by
  unfold joint
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem joint_swap_right (x y : ℝ) (a b c d : Base) :
    joint x x x x y a b d c = joint x x x x y a b c d := by
  unfold joint
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  ring

theorem kernel_symmetric (x : ℝ) (a b : Base) : kernel x a b = kernel x b a := by
  simp [kernel, eq_comm]

theorem joint_swap_sides (x y : ℝ) (a b c d : Base) :
    joint x x x x y c d a b = joint x x x x y a b c d := by
  unfold joint
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [kernel_symmetric y v u]
  ring

theorem relabeled_joint_eq (i : Fin 4) (x y : ℝ) (a b c d : Base) :
    relabeledJoint i x y a b c d = joint x x x x y a b c d := by
  fin_cases i
  · rfl
  · change joint x x x x y b a c d = joint x x x x y a b c d
    exact joint_swap_left x y a b c d
  · change joint x x x x y c d a b = joint x x x x y a b c d
    exact joint_swap_sides x y a b c d
  · change joint x x x x y c d b a = joint x x x x y a b c d
    exact (joint_swap_sides x y b a c d).trans (joint_swap_left x y a b c d)

theorem marginal_missing_left (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a d b b) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel y u v * kernel x v b * kernel x v b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [joint, kernel, Fin.sum_univ_succ] <;> ring

theorem marginal_missing_right (x y : ℝ) (a b : Base) :
    (∑ d : Base, joint x x x x y a b b d) =
      ∑ u : Base, ∑ v : Base,
        (1 / 4 : ℝ) * kernel x u a * kernel x u b * kernel y u v * kernel x v b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [joint, kernel, Fin.sum_univ_succ] <;> ring

theorem raw_true_formula (x y : ℝ) : rawTrue x y = trueWeight x y := by
  norm_num [rawTrue, joint, kernel, trueWeight, Fin.sum_univ_succ]; ring

theorem raw_false_formula (x y : ℝ) : rawFalse x y = falseWeight x y := by
  norm_num [rawFalse, joint, kernel, falseWeight, Fin.sum_univ_succ]; ring

theorem raw_other_false_formula (x y : ℝ) : rawFalseOther x y = falseWeight x y := by
  norm_num [rawFalseOther, joint, kernel, falseWeight, Fin.sum_univ_succ]; ring

theorem triplet_cross_formula (x y : ℝ) :
    tripletCross x y - rawFalse x y = pendantWeight x y := by
  norm_num [tripletCross, rawFalse, joint, kernel, pendantWeight, Fin.sum_univ_succ]; ring

theorem triplet_same_formula (x y : ℝ) :
    tripletSame x y - rawTrue x y =
      pendantWeight x y + 3*x^2*(1-x^2)*(1-y)/8 := by
  norm_num [tripletSame, rawTrue, joint, kernel, pendantWeight, Fin.sum_univ_succ]; ring

theorem raw_pendant_formula {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    rawPendant x y = pendantWeight x y := by
  have hx2 : 0 ≤ 1-x^2 := by nlinarith
  have hyle : 0 ≤ 1-y := sub_nonneg.mpr hy
  have hδ : 0 ≤ 3*x^2*(1-x^2)*(1-y)/8 := by positivity
  rw [rawPendant, triplet_cross_formula, triplet_same_formula, min_eq_right]
  linarith

theorem actual_pendant_formula (i : Fin 4) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualPendant i x y = pendantWeight x y := by
  unfold actualPendant
  simp_rw [relabeled_joint_eq]
  have hs : (∑ a : Base, ∑ b : Base, if a = b then 0 else
      (∑ d : Base, joint x x x x y a d b b) - joint x x x x y a a b b) =
      pendantWeight x y + 3*x^2*(1-x^2)*(1-y)/8 := by
    norm_num [joint, kernel, pendantWeight, Fin.sum_univ_succ]; ring
  have hc₁ : (∑ a : Base, ∑ b : Base, if a = b then 0 else
      (∑ d : Base, joint x x x x y a b b d) - joint x x x x y a b b a) =
      pendantWeight x y := by
    norm_num [joint, kernel, pendantWeight, Fin.sum_univ_succ]; ring
  have hc₂ : (∑ a : Base, ∑ b : Base, if a = b then 0 else
      (∑ d : Base, joint x x x x y a b d b) - joint x x x x y a b a b) =
      pendantWeight x y := by
    norm_num [joint, kernel, pendantWeight, Fin.sum_univ_succ]; ring
  rw [hs,hc₁,hc₂,min_self]
  apply min_eq_right
  have h₁ : 0 ≤ 1-x^2 := by nlinarith
  have h₂ : 0 ≤ 1-y := sub_nonneg.mpr hy
  have h₃ : 0 ≤ 3*x^2*(1-x^2)*(1-y)/8 := by positivity
  linarith

theorem actual_mean_pendant_formula {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : y ≤ 1) :
    actualMeanPendant x y = pendantWeight x y := by
  unfold actualMeanPendant
  simp_rw [actual_pendant_formula _ hx hx' hy]
  norm_num [Fin.sum_univ_succ]

theorem quartet_gap (x y : ℝ) :
    trueWeight x y - falseWeight x y = 3*x^2*(1+x^2)*(1-y)/8 := by
  unfold trueWeight falseWeight
  ring

theorem pendant_positive {x y : ℝ} (hx : 0 < x) (hx' : x < 1) (hy : 0 ≤ y) :
    0 < pendantWeight x y := by
  have h : 0 < 1-x^2 := by nlinarith
  unfold pendantWeight
  positivity

theorem exact_threshold_interval {p f d θ : ℝ} (hd : 0 < d) :
    Correct p f d θ ↔ f/d < θ ∧ θ ≤ p/d := by
  unfold Correct
  constructor
  · rintro ⟨hf,hp⟩
    exact ⟨(div_lt_iff₀ hd).2 hf, (le_div_iff₀ hd).2 hp⟩
  · rintro ⟨hf,hp⟩
    exact ⟨(div_lt_iff₀ hd).1 hf, (le_div_iff₀ hd).1 hp⟩

/-- An asymmetric JC quartet for which no scalar threshold retains just the true split. -/
theorem unequal_pendant_obstruction :
    let p := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a a b b
    let f := ∑ a : Base, ∑ b : Base, if a = b then 0 else
      joint (1/10) (9/10) (1/10) (9/10) (1/2) a b a b
    p = 27501/640000 ∧ f = 54129/640000 ∧ ∀ d θ : ℝ, ¬Correct p f d θ := by
  norm_num [joint, kernel, Fin.sum_univ_succ]
  intro d θ h
  obtain ⟨hf,hp⟩ := h
  linarith

theorem unequal_geometry_certificate :
    ((1/2 : ℝ)^12 < (1/10)*(9/10)*(1/10)*(9/10)) := by norm_num

theorem unequal_length_certificate :
    (-Real.log (1/10) - Real.log (9/10) - Real.log (1/10) - Real.log (9/10))/12 <
      -Real.log (1/2) := by
  have h := Real.log_lt_log (by norm_num : 0 < (1/2 : ℝ)^12)
    unequal_geometry_certificate
  rw [Real.log_pow] at h
  have hp : Real.log ((1/10 : ℝ)*(9/10)*(1/10)*(9/10)) =
      Real.log (1/10) + Real.log (9/10) + Real.log (1/10) + Real.log (9/10) := by
    rw [Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  rw [hp] at h
  norm_num at h
  linarith

end RateThreshold
