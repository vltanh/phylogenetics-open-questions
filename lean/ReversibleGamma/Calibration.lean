module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

section
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
variable {π : Ω → ℝ} {U : I → Ω → ℝ} {V : J → Ω → ℝ}

private lemma symmetric (π f g : Ω → ℝ) : weight π f g = weight π g f := by
  unfold weight
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma weight_scale (π f g : Ω → ℝ) (a : ℝ) :
    weight π (fun x => a * f x) g = a * weight π f g := by
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma action_mode (hu : Modes π U) (v : I → ℝ) (i : I) :
    action π U v (U i) = fun x => v i * U i x := by
  funext x
  unfold action
  rw [Finset.sum_eq_single i]
  · simp [hu.unit]
  · intro j _ h
    simp [hu.perp j i h]
  · simp

lemma action_formula (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (f g : Ω → ℝ) :
    weight π (action π U v f) g = ∑ i, v i * weight π (U i) f * weight π (U i) g := by
  unfold action weight
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma adjoint (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (f g : Ω → ℝ) :
    weight π (action π U v f) g = weight π f (action π U v g) := by
  rw [symmetric π f, action_formula, action_formula]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem by_overlap (hu : Modes π U) (hz : Modes π V) (v : I → ℝ) (w : J → ℝ)
    (h : ∀ i j, weight π (U i) (V j) ≠ 0 → v i = w j) :
    action π U v = action π V w := by
  have ev (j : J) : action π U v (V j) = fun x => w j * V j x := by
    funext x
    change (∑ i, v i * weight π (U i) (V j) * U i x) = w j * V j x
    conv_rhs => rw [← hu.expand (V j) x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : weight π (U i) (V j) = 0
    · simp [hh]
    · rw [h i j hh, mul_assoc]
  funext f x
  conv_lhs => rw [← hz.expand (action π U v f) x]
  apply Finset.sum_congr rfl
  intro j _
  rw [← adjoint, ev, weight_scale]

private lemma scale_action (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (d : ℝ)
    (f : Ω → ℝ) (x : Ω) :
    action π U (fun i => d * v i) f x = d * action π U v f x := by
  simp [action, Finset.mul_sum, mul_assoc]

private lemma scale_mean [DecidableEq Ω] (π : Ω → ℝ) (U : I → Ω → ℝ) (v : I → ℝ) (d : ℝ) :
    meanDiagonal π (action π U (fun i => d * v i)) = d * meanDiagonal π (action π U v) := by
  unfold meanDiagonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [scale_action]
  ring

end

/-- Any two modes with nonzero overlap have equal pair eigenvalues.  Paper `lem:common`. -/
theorem mode_overlap {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (hu : Modes π U) (hz : Modes π V)
    (obs : action π U v = action π V w) (i : I) (j : J)
    (hn : weight π (U i) (V j) ≠ 0) : v i = w j := by
  have h := adjoint π U v (U i) (V j)
  rw [action_mode hu, obs, action_mode hz, weight_scale, symmetric π (U i) (fun x => w j * V j x),
    weight_scale, symmetric π (V j)] at h
  exact mul_right_cancel₀ hn h

/-- A calibrated pair determines both its scaled distance and the normalized
negative generator, allowing unrelated choices of orthonormal bases.  Paper `lem:invert`. -/
theorem pair_identification {Ω I J : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    (π : Ω → ℝ) (U : I → Ω → ℝ) (V : J → Ω → ℝ) (v : I → ℝ) (w : J → ℝ)
    (r : Rates) (d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (hu : Modes π U) (hz : Modes π V)
    (nv : meanDiagonal π (action π U v) = 1) (nw : meanDiagonal π (action π V w) = 1)
    (obs : pairTransition π U v r d = pairTransition π V w r e) :
    d = e ∧ action π U v = action π V w := by
  have scales : action π U (fun i => d * v i) = action π V (fun j => e * w j) := by
    apply by_overlap hu hz
    intro i j hn
    unfold pairTransition at obs
    have h := mode_overlap _ _ _ _ _ hu hz obs i j hn
    unfold survival at h
    have hp := mul_left_cancel₀ (sub_pos.mpr r.mass_lt_one).ne' (add_left_cancel h)
    have hi := (Real.rpow_left_inj (by linarith [mul_nonneg hd.le (hv i)])
      (by linarith [mul_nonneg he.le (hw j)]) (neg_ne_zero.mpr r.shape_pos.ne')).mp hp
    exact add_left_cancel hi
  have h := congrArg (meanDiagonal π) scales
  rw [scale_mean, scale_mean, nv, nw, mul_one, mul_one] at h
  subst e
  refine ⟨rfl, ?_⟩
  funext f x
  have hx := congrFun (congrFun scales f) x
  rw [scale_action, scale_action] at hx
  exact mul_left_cancel₀ hd.ne' hx

end ReversibleGamma
