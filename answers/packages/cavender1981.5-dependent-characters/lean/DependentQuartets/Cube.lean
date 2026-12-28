module
public import DependentQuartets.Defs
@[expose] public noncomputable section
namespace DependentQuartets

theorem cube_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ)
    (aff : ∀ e i, f e = (1-e i)*f (Function.update e i 0) + e i*f (Function.update e i 1))
    (corners : ∀ e : ι → ℝ, (∀ i, e i = 0 ∨ e i = 1) → 0 ≤ f e)
    (e : ι → ℝ) (he : ∀ i, e i ∈ Set.Icc (0:ℝ) 1) : 0 ≤ f e := by
  classical
  have step (S : Finset ι) : ∀ e : ι → ℝ,
      (∀ i, e i ∈ Set.Icc (0:ℝ) 1) →
      (∀ i, i ∉ S → e i = 0 ∨ e i = 1) → 0 ≤ f e := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx hcorn
      exact corners x (fun i => hcorn i (by simp))
    | @insert i S hi ih =>
      intro x hx hcorn
      have ends (t : ℝ) (ht : t = 0 ∨ t = 1) : 0 ≤ f (Function.update x i t) := by
        apply ih
        · intro j
          by_cases hji : j = i
          · subst j; simp only [Function.update_self]; rcases ht with rfl | rfl <;> norm_num
          · simpa [Function.update_of_ne hji] using hx j
        · intro j hj
          by_cases hji : j = i
          · subst j; simpa using ht
          · rw [Function.update_of_ne hji]
            exact hcorn j (by simp [hj,hji])
      rw [aff x i]
      exact add_nonneg (mul_nonneg (by linarith [(hx i).2]) (ends 0 (Or.inl rfl)))
        (mul_nonneg (hx i).1 (ends 1 (Or.inr rfl)))
  exact step Finset.univ e he (by simp)

end DependentQuartets
