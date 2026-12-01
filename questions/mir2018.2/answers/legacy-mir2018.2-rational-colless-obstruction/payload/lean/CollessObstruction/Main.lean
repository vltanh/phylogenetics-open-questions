import CollessObstruction.Trees

namespace CollessObstruction

open scoped NNRat

/-- Clearing just three denominators; the leaf weight is irrelevant. -/
theorem rational_scale_three (q₂ q₃ q₄ : ℚ≥0) :
    ∃ c : ℝ, ∃ n₂ n₃ n₄ : ℕ,
      (q₂ : ℝ) = c * n₂ ∧ (q₃ : ℝ) = c * n₃ ∧ (q₄ : ℝ) = c * n₄ := by
  let c : ℝ := 1 / ((q₂.den : ℝ) * q₃.den * q₄.den)
  refine ⟨c, q₂.num * q₃.den * q₄.den,
    q₃.num * q₂.den * q₄.den, q₄.num * q₂.den * q₃.den, ?_, ?_, ?_⟩
  all_goals
    have h₂ : (q₂.den : ℝ) ≠ 0 := by exact_mod_cast q₂.den_ne_zero
    have h₃ : (q₃.den : ℝ) ≠ 0 := by exact_mod_cast q₃.den_ne_zero
    have h₄ : (q₄.den : ℝ) ≠ 0 := by exact_mod_cast q₄.den_ne_zero
    have hn₂ : (q₂ : ℝ) * (q₂.den : ℝ) = (q₂.num : ℝ) := by
      exact_mod_cast NNRat.mul_den_eq_num q₂
    have hn₃ : (q₃ : ℝ) * (q₃.den : ℝ) = (q₃.num : ℝ) := by
      exact_mod_cast NNRat.mul_den_eq_num q₃
    have hn₄ : (q₄ : ℝ) * (q₄.den : ℝ) = (q₄.num : ℝ) := by
      exact_mod_cast NNRat.mul_den_eq_num q₄
    dsimp [c]
    push_cast
  · rw [(eq_div_iff h₂).2 hn₂]
    field_simp [h₂, h₃, h₄]
    <;> ring
  · rw [(eq_div_iff h₃).2 hn₃]
    field_simp [h₂, h₃, h₄]
    <;> ring
  · rw [(eq_div_iff h₄).2 hn₄]
    field_simp [h₂, h₃, h₄]
    <;> ring

theorem rational_internal_affine (f : ℕ → ℝ)
    (q₂ q₃ q₄ : ℚ≥0) (h₂ : f 2 = q₂) (h₃ : f 3 = q₃) (h₄ : f 4 = q₄) :
    AffineCommensurable f := by
  obtain ⟨c, n₂, n₃, n₄, hc₂, hc₃, hc₄⟩ := rational_scale_three q₂ q₃ q₄
  let g : ℕ → ℕ := fun k => if k = 2 then n₂ else if k = 3 then n₃ else
    if k = 4 then n₄ else 0
  refine ⟨0, c, g, by simp [g], ?_⟩
  intro k hk
  rcases hk with rfl | rfl | rfl
  · simpa [g] using h₂.trans hc₂
  · simpa [g] using h₃.trans hc₃
  · simpa [g] using h₄.trans hc₄

/-- Rational internal weights at degrees 2,3,4 already force failure. -/
theorem rational_internal_not_sound (D : Dissimilarity) (f : ℕ → ℝ)
    (hD : ZeroOnConstants D) (q₂ q₃ q₄ : ℚ≥0)
    (h₂ : f 2 = q₂) (h₃ : f 3 = q₃) (h₄ : f 4 = q₄) : ¬Sound D f :=
  affine_not_sound D f hD (rational_internal_affine f q₂ q₃ q₄ h₂ h₃ h₄)

theorem rational_not_sound (D : Dissimilarity) (f : ℕ → ℚ≥0)
    (hD : ZeroOnConstants D) : ¬Sound D (fun k => (f k : ℝ)) :=
  rational_internal_not_sound D _ hD (f 2) (f 3) (f 4) rfl rfl rfl

end CollessObstruction
