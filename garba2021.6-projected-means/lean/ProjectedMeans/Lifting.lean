import ProjectedMeans.Defs

namespace ProjectedMeans

/-- A contractive marginal and an exact lift transfer every global minimizer.
The application is Gaussian marginalization and independent-block padding. -/
theorem lift_global_min {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x : α} (hx : GlobalMin f x) : GlobalMin g (lift x) := by
  intro y
  rw [hexact]
  exact le_trans (hx (restrict y)) (hbound y)

theorem lift_distinct_minima {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hsection : ∀ x, restrict (lift x) = x)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x x' : α} (hx : GlobalMin f x) (hx' : GlobalMin f x') (hne : x ≠ x') :
    GlobalMin g (lift x) ∧ GlobalMin g (lift x') ∧ lift x ≠ lift x' := by
  refine ⟨lift_global_min restrict lift hbound hexact hx,
    lift_global_min restrict lift hbound hexact hx', ?_⟩
  intro he
  apply hne
  simpa only [hsection] using congrArg restrict he

end ProjectedMeans
