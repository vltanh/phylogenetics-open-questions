import ProjectionFailure.Main

/-! Exact same challenge statements, proved from the independent proof library. -/

namespace ProjectionFailureChallenge

open ProjectionFailure

/-- Coordinate geodesic validity. -/
theorem geo_valid (p q : Point) (hp : Valid p) (hq : Valid q)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) : Valid (geo p q s) := by
  exact ProjectionFailure.geo_valid p q hp hq s hs hs1

/-- Equation (3), first identity. -/
theorem geo_distance_left (p q : Point) (s : ℝ) :
    sqDist p (geo p q s) = s ^ 2 * sqDist p q := by
  exact ProjectionFailure.geo_distance_left p q s

/-- Equation (3), second identity. -/
theorem geo_distance_right (p q : Point) (s : ℝ) :
    sqDist (geo p q s) q = (1 - s) ^ 2 * sqDist p q := by
  exact ProjectionFailure.geo_distance_right p q s

/-- Equation (5), permitted initializations. -/
theorem stem_on_perimeter (R q : ℝ) (hq : OnStem R q) :
    OnPerimeter R (stem R q) := by
  exact ProjectionFailure.stem_on_perimeter R q hq

/-- Theorem 1, exact candidate selection. -/
theorem greedy_next_iff (R q s : ℝ) (hq : OnStem R q)
    (hs : 0 < s) (hs1 : s ≤ 1) (y : Point) :
    GreedyNext R (stem R q) s y ↔ y = stem R ((1 - s) * q) := by
  exact ProjectionFailure.greedy_next_iff R q s hq hs hs1 y

/-- Theorem 1, explicit trajectory. -/
theorem run_formula (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    x n = stem R (q / ((n : ℝ) + 1)) := by
  exact ProjectionFailure.run_formula R q hq x hx0 hrun n

/-- Theorem 1, squared distance identity. -/
theorem run_distance (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    sqDist (x n) (vertex R 0) =
      coefficient R * q ^ 2 / ((n : ℝ) + 1) ^ 2 := by
  exact ProjectionFailure.run_distance R q hq x hx0 hrun n

/-- Theorem 1, actual convergence to the wrong limit. -/
theorem run_converges (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) :
    ConvergesSquared x (vertex R 0) := by
  exact ProjectionFailure.run_converges R q hq x hx0 hrun

/-- Theorems 1 and 4, every-iteration error bound. -/
theorem run_error_lower_bound (R q : ℝ) (hq : OnStem R q) (x : ℕ → Point)
    (hx0 : x 0 = stem R q) (hrun : GreedyRun R x) (n : ℕ) :
    R ^ 2 + 1 ≤ sqDist (target R) (x n) := by
  exact ProjectionFailure.run_error_lower_bound R q hq x hx0 hrun n

/-- Lemma 2, witness in the precise Frechet locus. -/
theorem midpoint_in_locus (R : ℝ) : InLocus R (midpoint R) := by
  exact ProjectionFailure.midpoint_in_locus R

/-- Lemma 3, interior mean characterization. -/
theorem mean_page_zero (R : ℝ) (w : Fin 3 → ℝ) (hw : IsWeights w)
    (u r : ℝ) (hr : 0 < r) (hm : IsMean R w ⟨u, r, 0⟩) :
    u = R * (w 1 + w 2) ∧ r = 1 - (R ^ 2 + 1) * (w 1 + w 2) := by
  exact ProjectionFailure.mean_page_zero R w hw u r hr hm

/-- Theorem 4, exact global projection. -/
theorem midpoint_is_projection (R : ℝ) (hR : 2 ≤ R) :
    IsProjection R (midpoint R) := by
  exact ProjectionFailure.midpoint_is_projection R hR

/-- Theorem 4, optimum value. -/
theorem target_midpoint_distance (R : ℝ) :
    sqDist (target R) (midpoint R) = 4 := by
  exact ProjectionFailure.target_midpoint_distance R

/-- Theorem 4, bad limit value. -/
theorem target_vertex_distance (R : ℝ) :
    sqDist (target R) (vertex R 0) = R ^ 2 + 1 := by
  exact ProjectionFailure.target_vertex_distance R

/-- Theorem 4, no constant approximation ratio. -/
theorem arbitrarily_bad_projection (K : ℝ) (hK : 0 ≤ K) :
    ∃ R : ℝ, 2 ≤ R ∧
      GreedyRun R (fun _ => vertex R 0) ∧
      IsProjection R (midpoint R) ∧
      K * sqDist (target R) (midpoint R) < sqDist (target R) (vertex R 0) := by
  exact ProjectionFailure.arbitrarily_bad_projection K hK

end ProjectionFailureChallenge
