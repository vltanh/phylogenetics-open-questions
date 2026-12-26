import PositiveOLS.Defs

open scoped BigOperators
open PositiveOLS
namespace PositiveOLSChallenge

theorem nearest_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (C : Set E) (hc : IsClosed C) (hne : C.Nonempty) (d : E) :
    ∃ x : E, Nearest C d x := by
  sorry

theorem ray_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x v : E} (hm : Nearest C d x) (hv : LocalRay C x v) :
    inner ℝ (d-x) v ≤ 0 := by
  sorry

theorem balanced_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x v : E} (hm : Nearest C d x) (hv : Balanced C x v) :
    inner ℝ (d-x) v = 0 := by
  sorry

theorem balanced_refinement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {d x : E} (V : Set E)
    (hm : Nearest C d x) (hb : ∀ v ∈ V, Balanced C x v) :
    ∀ u ∈ Submodule.span ℝ V, ‖d-x‖ ≤ ‖d-(x+u)‖ := by
  sorry

theorem pendant_nonnegative (a b c p : ℝ) (ht : c ≤ a+b) (hp : 2*p = a+b-c) : 0 ≤ p := by
  sorry

theorem pendant_positive (a b c p : ℝ) (ht : c < a+b) (hp : 2*p = a+b-c) : 0 < p := by
  sorry

end PositiveOLSChallenge
