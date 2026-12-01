import BookMedian.Main

noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian
variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [Fintype I] [DecidableEq K]

theorem coneObjective_at_norm (D : Sample E V I K) (j : K) (x : E) (y : V) :
    coneObjective D j x y ‖y‖ = loss D j x y := rfl

theorem loss_le_coneObjective (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x : E) (y : V) (r : ℝ) (hr : ‖y‖ ≤ r) :
    loss D j x y ≤ coneObjective D j x y r := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases hij : D.page i = j
  · simp [distance, hij]
  · simp only [distance, hij, ↓reduceIte]
    exact pairNorm_mono_scalar _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_le_add hr le_rfl)

theorem exact_cone_lift (D : Sample E V I K) (j : K) (x : E) (y : V) :
    ConeFeasible D j x y ‖y‖ (distance D j x y) ∧
      (∑ i, D.weight i * distance D j x y i) = loss D j x y := by
  exact ⟨⟨le_rfl, fun _ => le_rfl⟩, rfl⟩

theorem cone_feasible_upper (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x : E) (y : V) (r : ℝ) (z : I → ℝ)
    (hf : ConeFeasible D j x y r z) : loss D j x y ≤ ∑ i, D.weight i * z i := by
  apply (loss_le_coneObjective D hw j x y r hf.1).trans
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hf.2 i) (hw i)

theorem cone_program_equivalence (D : Sample E V I K) (hw : NonnegativeWeights D)
    (j : K) (x : E) (y : V) :
    (∀ u v, loss D j x y ≤ loss D j u v) ↔
    (∀ u v r z, ConeFeasible D j u v r z → loss D j x y ≤ ∑ i, D.weight i * z i) := by
  constructor
  · intro hm u v r z hf
    exact (hm u v).trans (cone_feasible_upper D hw j u v r z hf)
  · intro hm u v
    simpa [loss] using hm u v ‖v‖ (distance D j u v) (exact_cone_lift D j u v).1

theorem inner_pair_le_weight (a x : E) (b y : V) {w : ℝ}
    (h : pairNorm a b ≤ w) : ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ ≤ w * pairNorm x y := by
  have hc := real_inner_le_norm (pair a b) (pair x y)
  have hm := mul_le_mul_of_nonneg_right h (pairNorm_nonneg x y)
  have hc' : ⟪a, x⟫_ℝ + ⟪b, y⟫_ℝ ≤ pairNorm a b * pairNorm x y := by
    simpa [pairNorm, pair, WithLp.prod_inner_apply] using hc
  exact hc'.trans hm

/-- A finite conic dual certificate supplies an exact lower bound. -/
theorem weak_duality (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V) :
    dualValue D j α β γ ≤ loss D j x y := by
  let q : I → ℝ := fun i => ⟪α i, x - D.spine i⟫_ℝ +
    if D.page i = j then ⟪β i, y - D.normal i⟫_ℝ
    else γ i * (‖y‖ + ‖D.normal i‖)
  have hq : ∀ i, q i ≤ D.weight i * distance D j x y i := by
    intro i
    have hi := hf.1 i
    by_cases hij : D.page i = j
    · simpa [q, distance, hij] using inner_pair_le_weight
        (α i) (x - D.spine i) (β i) (y - D.normal i) (by simpa [hij] using hi)
    · simpa [q, distance, hij, Real.inner_apply, mul_comm] using inner_pair_le_weight
        (α i) (x - D.spine i) (γ i) (‖y‖ + ‖D.normal i‖) (by simpa [hij] using hi)
  let B : V := ∑ i, if D.page i = j then β i else 0
  let c : ℝ := ∑ i, if D.page i = j then 0 else γ i
  have hsum : (∑ i, q i) = dualValue D j α β γ + ⟪B, y⟫_ℝ + c * ‖y‖ := by
    have hx : (∑ i, ⟪α i, x⟫_ℝ) = 0 := by rw [← sum_inner, hf.2.1]; simp
    have hb : ⟪B, y⟫_ℝ = ∑ i, if D.page i = j then ⟪β i, y⟫_ℝ else 0 := by
      rw [show B = ∑ i, if D.page i = j then β i else 0 from rfl, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : D.page i = j <;> simp [hij]
    have hi : ∀ i, q i = (-⟪α i, D.spine i⟫_ℝ +
        (if D.page i = j then -⟪β i, D.normal i⟫_ℝ else γ i * ‖D.normal i‖)) +
        ⟪α i, x⟫_ℝ + (if D.page i = j then ⟪β i, y⟫_ℝ else 0) +
        (if D.page i = j then 0 else γ i) * ‖y‖ := by
      intro i
      by_cases hij : D.page i = j <;> simp [q, hij, inner_sub_right] <;> ring
    simp_rw [hi]
    rw [hb]
    simp [dualValue, c, Finset.sum_add_distrib, Finset.sum_mul, hx]
  have hc : ‖B‖ ≤ c := hf.2.2
  have hb := neg_le_of_abs_le (abs_real_inner_le_norm B y)
  have hm := mul_le_mul_of_nonneg_right hc (norm_nonneg y)
  have hp : 0 ≤ ⟪B, y⟫_ℝ + c * ‖y‖ := by linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
  rw [hsum] at hs
  exact (le_add_of_nonneg_right hp).trans (by simpa [loss, add_assoc] using hs)

theorem exact_dual_optimum (D : Sample E V I K) (j : K)
    (α : I → E) (β : I → V) (γ : I → ℝ)
    (hf : DualFeasible D j α β γ) (x : E) (y : V)
    (heq : loss D j x y = dualValue D j α β γ) :
    ∀ u v, loss D j x y ≤ loss D j u v := by
  intro u v
  rw [heq]
  exact weak_duality D j α β γ hf u v

end BookMedian
end
