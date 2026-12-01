import DatedProjection.Projection
import DatedProjection.Selection
import DatedProjection.Heights

open scoped BigOperators
noncomputable section

namespace DatedProjection

/-- An affine coefficient with a uniform upper bound on the positive ray
cannot be positive. This replaces an unformalized limiting step. -/
theorem bounded_linear_coefficient (K δ : ℝ)
    (h : ∀ c : ℝ, 0 ≤ c → 2*c*δ ≤ K) : δ ≤ 0 := by
  by_contra hδ
  have hd : 0 < δ := lt_of_not_ge hδ
  let c : ℝ := (|K|+1)/(2*δ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hid : 2*c*δ = |K|+1 := by
    dsimp [c]
    field_simp [ne_of_gt hd]
    <;> ring
  have hk := h c hc
  rw [hid] at hk
  linarith [le_abs_self K]

/-- The CAT(0) squared-distance inequality and the exact ray formula
force concavity of the leaf-parent-time coordinate. -/
theorem ray_identity_concavity (s A B C D f g h : ℝ)
    (hray : ∀ c : ℝ, 0 ≤ c →
      A+c^2-2*c*f ≤
        (1-s)*(B+c^2-2*c*g)+s*(C+c^2-2*c*h)-s*(1-s)*D) :
    (1-s)*g+s*h ≤ f := by
  have hc := bounded_linear_coefficient ((1-s)*B+s*C-s*(1-s)*D-A)
      ((1-s)*g+s*h-f) (by
        intro c hc
        have hz := hray c hc
        nlinarith)
  linarith

theorem concave_coordinate_feasibility (s f0 f1 fs l0 l1 : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : (1-s)*f0+s*f1 ≤ fs) (h0 : l0 ≤ f0) (h1 : l1 ≤ f1) :
    (1-s)*l0+s*l1 ≤ fs := by
  have ha := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs1)
  have hb := mul_le_mul_of_nonneg_left h1 hs0
  linarith

theorem product_geodesic_sq (s A B : ℝ) :
    (s*A)^2+(s*B)^2 = s^2*(A^2+B^2) := by
  ring

theorem product_distance_zero_dates (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a^2+0) = a := by
  simpa using Real.sqrt_sq ha

theorem retraction_distance_to_fixed {X : Type*} [PseudoMetricSpace X]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x u : X) (hu : R u = u) : dist (R x) u ≤ dist x u := by
  simpa only [hu] using hR x u

theorem retraction_objective {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (R : X → X) (hR : ∀ x y, dist (R x) (R y) ≤ dist x y)
    (x : X) (u : ι → X) (hu : ∀ i, R (u i) = u i)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Monotone (f i)) :
    (∑ i, f i (dist (R x) (u i))) ≤ ∑ i, f i (dist x (u i)) := by
  exact Finset.sum_le_sum fun i _ => hf i (retraction_distance_to_fixed R hR x (u i) (hu i))

end DatedProjection
