module

public import ReversibleGamma.Spectra

@[expose] public noncomputable section

namespace ReversibleGamma

/-- When the zero-cubic space F is repeated, its centered products lie in E.
The pure and mixed fourth moments isolate the two terms with constant middle mode. -/
theorem multiple_separation {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (E F : Submodule ℝ (Ω → ℝ)) (d t u q : ℝ)
    (hπ : ∀ x, 0 < π x)
    (basis : ∃ v ∈ F, ∃ w ∈ F, weight π v v = 1 ∧ weight π w w = 1 ∧ weight π v w = 0)
    (prod : ∀ v ∈ F, ∀ w ∈ F, centered π v w ∈ E)
    (pureEq : ∀ v ∈ F, ∀ w ∈ F, d * weight π v w ^ 2 +
      t * weight π (centered π v w) (centered π v w) = 0)
    (mixedEq : ∀ v ∈ F, ∀ w ∈ F, ∀ x ∈ E, ∀ y ∈ E,
      u * weight π v w * weight π x y + q * weight π (centered π v w) (x * y) = 0) :
    d = 0 ∧ u = 0 := by
  sorry

end ReversibleGamma
