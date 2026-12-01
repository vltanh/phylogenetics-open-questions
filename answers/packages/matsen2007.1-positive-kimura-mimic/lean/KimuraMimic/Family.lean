import KimuraMimic.Certificate

/-!
# A positive-dimensional family by a common pendant extension

This is an application of the known fusion/postprocessing principle.
The literal hidden-state marginal and the collapsed edge matrix are
related explicitly below; no tree-extension hypothesis substitutes for
that bridge.
-/

namespace KimuraMimic

noncomputable section
open scoped BigOperators

private theorem rotate_sum (f : State → State → State → ℝ) :
    (∑ h, ∑ k, ∑ z, f h k z) = ∑ z, ∑ h, ∑ k, f h k z := by
  calc
    (∑ h, ∑ k, ∑ z, f h k z) = ∑ h, ∑ z, ∑ k, f h k z := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_comm]
    _ = ∑ z, ∑ h, ∑ k, f h k z := by rw [Finset.sum_comm]

private theorem last_matrix_sum (F : State → State → ℝ) (M C : Kernel)
    (y : State) :
    (∑ h, ∑ k, F h k * (M*C) k y) =
      ∑ z, (∑ h, ∑ k, F h k * M k z) * C z y := by
  simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  exact rotate_sum (fun h k z => F h k * M k z * C z y)

theorem quartet12_extend (M : Edges) (C : Kernel) (x₁ x₂ x₃ y : State) :
    quartet12 (extendLast M C) x₁ x₂ x₃ y =
      ∑ z : State, quartet12 M x₁ x₂ x₃ z * C z y := by
  simpa [quartet12, extendLast] using
    last_matrix_sum (fun h k => (1/4) * M 0 h x₁ * M 1 h x₂ * M 4 h k * M 2 k x₃)
      (M 3) C y

theorem quartet13_extend (M : Edges) (C : Kernel) (x₁ x₂ x₃ y : State) :
    quartet13 (extendLast M C) x₁ x₂ x₃ y =
      ∑ z : State, quartet13 M x₁ x₂ x₃ z * C z y := by
  simpa [quartet13, extendLast] using
    last_matrix_sum (fun h k => (1/4) * M 0 h x₁ * M 2 h x₃ * M 4 h k * M 1 k x₂)
      (M 3) C y

private theorem exchange_mixture (P : Bool → Bool → Bool → State → ℝ)
    (v : State → ℝ) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      classWeight a b c * (∑ z, P a b c z * v z)) =
    ∑ z, (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      classWeight a b c * P a b c z) * v z := by
  simp [Fintype.sum_bool, Fin.sum_univ_succ]
  ring

/-- The exact equality is preserved by any common channel on leaf 4. -/
theorem common_pendant_extension (C : Kernel) (x₁ x₂ x₃ y : State) :
    (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, classWeight a b c *
      quartet12 (extendLast (sourceEdges a b c) C) x₁ x₂ x₃ y) =
      quartet13 (extendLast targetEdges C) x₁ x₂ x₃ y := by
  simp_rw [quartet12_extend]
  rw [exchange_mixture]
  change (∑ z : State, mixture x₁ x₂ x₃ z * C z y) = _
  simp_rw [exact_mimicry]
  exact (quartet13_extend targetEdges C x₁ x₂ x₃ y).symm

private theorem mul_strict {a s : ℝ} (ha : 0 < a ∧ a < 1)
    (hs : 0 < s ∧ s < 1) : 0 < a*s ∧ a*s < 1 := by
  refine ⟨mul_pos ha.1 hs.1, ?_⟩
  have h := mul_lt_mul_of_pos_left hs.2 ha.1
  nlinarith

private theorem square_strict {s : ℝ} (hs : 0 < s ∧ s < 1) :
    0 < s^2 ∧ s^2 < 1 := by
  simpa [pow_two] using mul_strict hs hs

/-- All family source matrices retain strictly positive Kimura rates. -/
theorem family_source_continuous {s : ℝ} (hs : 0 < s ∧ s < 1)
    (a b c : Bool) (e : Edge) : StrictCT (familySource s a b c e) := by
  by_cases he : e = 3
  · subst e
    simp only [familySource, extendLast, if_pos rfl, sourceEdges]
    rw [kimura_mul_jc]
    exact kimura_strictCT (mul_strict (fidelity_strict a 3) hs)
      (mul_strict (fidelity_strict b 3) hs)
      (mul_strict (fidelity_strict c 3) hs)
  · simpa [familySource, extendLast, he] using source_continuous a b c e

theorem family_target_continuous {s : ℝ} (hs : 0 < s ∧ s < 1)
    (e : Edge) : StrictCT (familyTarget s e) := by
  by_cases he : e = 3
  · subst e
    simp only [familyTarget, extendLast, if_pos rfl, targetEdges]
    rw [jc_mul_jc]
    exact jc_strictCT (mul_strict (target_strict 3) (square_strict hs))
  · simpa [familyTarget, extendLast, he] using target_continuous e

theorem family_stochastic {s : ℝ} (hs : 0 < s ∧ s < 1) :
    (∀ a b c e, StochasticPositive (familySource s a b c e)) ∧
    (∀ e, StochasticPositive (familyTarget s e)) := by
  have hC := jc_stochastic (square_strict hs)
  constructor
  · intro a b c e
    by_cases he : e = 3
    · subst e
      simpa [familySource, extendLast] using
        stochastic_mul (source_stochastic a b c 3) hC
    · simpa [familySource, extendLast, he] using source_stochastic a b c e
  · intro e
    by_cases he : e = 3
    · subst e
      simpa [familyTarget, extendLast] using stochastic_mul (target_stochastic 3) hC
    · simpa [familyTarget, extendLast, he] using target_stochastic e

/-- The entire open parameter interval gives exact observed equality. -/
theorem family_exact (s : ℝ) (x₁ x₂ x₃ x₄ : State) :
    familyMixture s x₁ x₂ x₃ x₄ =
      quartet13 (familyTarget s) x₁ x₂ x₃ x₄ := by
  exact common_pendant_extension (jukesCantor (s^2)) x₁ x₂ x₃ x₄

/-- The parameter is nonredundant even at the level of one target
transition entry. The family is not a repeated presentation of one tree. -/
theorem family_parameter_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : familyTarget s 3 0 0 = familyTarget t 3 0 0) : s = t := by
  have hd := (target_strict 3).1
  simp only [familyTarget, extendLast, if_pos rfl, targetEdges, jc_mul_jc,
    jukesCantor, if_pos rfl, ite_true] at h
  have hm : targetFidelity 3 * s^2 = targetFidelity 3 * t^2 := by linarith
  have hsq : s^2 = t^2 := mul_left_cancel₀ (ne_of_gt hd) hm
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with he | he
  · exact he
  · linarith

/-- One original site-pattern probability is already a strictly increasing
function of the positive parameter. -/
theorem family_coordinate (s : ℝ) :
    quartet13 (familyTarget s) 0 0 0 0 =
      163169393183/41231686041600 + (903073583427/27487790694400000) * s^2 := by
  norm_num [quartet13, familyTarget, extendLast, targetEdges, targetFidelity,
    jukesCantor, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem family_observed_injective {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ x₁ x₂ x₃ x₄,
      quartet13 (familyTarget s) x₁ x₂ x₃ x₄ =
      quartet13 (familyTarget t) x₁ x₂ x₃ x₄) : s = t := by
  have h₀ := h 0 0 0 0
  rw [family_coordinate, family_coordinate] at h₀
  have hsq : s^2 = t^2 := by linarith
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with he | he
  · exact he
  · linarith

end
end KimuraMimic
