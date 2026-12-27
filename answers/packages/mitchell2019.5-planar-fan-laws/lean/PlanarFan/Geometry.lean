import PlanarFan.Defs

open scoped BigOperators

noncomputable section
open scoped Classical

namespace PlanarFan

lemma sqNorm_nonneg (p : Point) : 0 ≤ sqNorm p := by
  dsimp [sqNorm]
  positivity

lemma projection_completion (p u : Point) (hu : UnitRay u) (a : ℝ) :
    sqDistance p (rayPoint u a) = sqNorm p - (dot p u) ^ 2 + (a - dot p u) ^ 2 := by
  have hu' : sqNorm u = 1 := hu
  calc
    sqDistance p (rayPoint u a) = sqNorm p - 2*a*dot p u + a^2*sqNorm u := by
      dsimp [sqDistance,rayPoint,sqNorm,dot]
      ring
    _ = sqNorm p - (dot p u)^2 + (a-dot p u)^2 := by
      rw [hu']
      ring

lemma projection_lower_bound (p u : Point) (hu : UnitRay u) (a : ℝ) (ha : 0 ≤ a) :
    rayDistanceSq p u ≤ sqDistance p (rayPoint u a) := by
  rw [projection_completion p u hu a]
  dsimp [rayDistanceSq]
  by_cases hd : 0 ≤ dot p u
  · rw [max_eq_left hd]
    nlinarith [sq_nonneg (a - dot p u)]
  · have hd' : dot p u ≤ 0 := le_of_not_ge hd
    rw [max_eq_right hd']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hd', sq_nonneg a]

lemma projection_attained (p u : Point) (hu : UnitRay u) :
    sqDistance p (rayPoint u (max (dot p u) 0)) = rayDistanceSq p u := by
  rw [projection_completion p u hu]
  dsimp [rayDistanceSq]
  by_cases hd : 0 ≤ dot p u
  · rw [max_eq_left hd]
    ring
  · rw [max_eq_right (le_of_not_ge hd)]
    ring

lemma ray_distance_isLeast (p u : Point) (hu : UnitRay u) :
    IsLeast {z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ z = sqDistance p (rayPoint u a)}
      (rayDistanceSq p u) := by
  constructor
  · exact ⟨max (dot p u) 0, le_max_right _ _, (projection_attained p u hu).symm⟩
  · rintro z ⟨a, ha, rfl⟩
    exact projection_lower_bound p u hu a ha

lemma ray_distance_nonneg (p u : Point) (hu : UnitRay u) :
    0 ≤ rayDistanceSq p u := by
  rw [← projection_attained p u hu]
  dsimp [sqDistance]
  positivity

lemma reject_iff_all_ray_points {n : ℕ} (u : Fin n → Point)
    (hu : ∀ i, UnitRay (u i)) (p : Point) (t : ℝ) :
    RejectAll u p t ↔ ∀ i a, 0 ≤ a → t < sqDistance p (rayPoint (u i) a) := by
  constructor
  · intro h i a ha
    exact lt_of_lt_of_le (h i) (projection_lower_bound p (u i) (hu i) a ha)
  · intro h i
    simpa only [projection_attained p (u i) (hu i)] using
      h i (max (dot p (u i)) 0) (le_max_right _ _)

lemma dominant_ray_minimum {n : ℕ} (u : Fin n → Point)
    (hu : ∀ i, UnitRay (u i)) (p : Point) (i : Fin n)
    (hi : 0 ≤ dot p (u i)) (hdom : ∀ j, dot p (u j) ≤ dot p (u i)) :
    ∀ j a, 0 ≤ a → rayDistanceSq p (u i) ≤ sqDistance p (rayPoint (u j) a) := by
  intro j a ha
  apply le_trans _ (projection_lower_bound p (u j) (hu j) a ha)
  dsimp [rayDistanceSq]
  rw [max_eq_left hi]
  have hm : max (dot p (u j)) 0 ≤ dot p (u i) := max_le (hdom j) hi
  have hm0 : 0 ≤ max (dot p (u j)) 0 := le_max_right _ _
  nlinarith

/-- Rational half-angle coordinates for the other boundary of a gap of width at most pi. -/
lemma halfangle_unit (c : ℝ) :
    UnitRay (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) := by
  dsimp [UnitRay, sqNorm]
  have h : c ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h]
  <;> ring

lemma halfangle_bisector (a b c : ℝ) :
    a - dot (a,b) (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) =
      2 * (a - c * b) / (c ^ 2 + 1) := by
  dsimp [dot]
  have h : c^2+1 ≠ 0 := by positivity
  field_simp [h]
  <;> ring

lemma halfangle_edge_cell (a b c : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha : c * b ≤ a) :
    b ^ 2 ≤ rayDistanceSq (a,b)
      (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) := by
  have ha0 : 0 ≤ a := le_trans (mul_nonneg hc hb) ha
  have hd : dot (a,b)
      (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) ≤ a := by
    have hh := halfangle_bisector a b c
    have hnon : 0 ≤ 2 * (a - c*b) / (c^2+1) :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha)) (by positivity)
    linarith
  have hm := max_le hd ha0
  have h0 : 0 ≤ max (dot (a,b)
      (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1)))) 0 := le_max_right _ _
  dsimp [rayDistanceSq, sqNorm]
  nlinarith

end PlanarFan
