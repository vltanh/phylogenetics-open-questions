import ProjectedMeans.Main

noncomputable section

namespace ProjectedMeansChallenge

open ProjectedMeans Set
open scoped Topology

theorem flip₁_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₁ q) := by
  exact ProjectedMeans.flip₁_wald h

theorem flip₂_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₂ q) := by
  exact ProjectedMeans.flip₂_wald h

theorem exchange_wald {q : Quad} (h : WaldQuad q) : WaldQuad (exchange q) := by
  exact ProjectedMeans.exchange_wald h

theorem rotate_wald {q : Quad} (h : WaldQuad q) : WaldQuad (rotate q) := by
  exact ProjectedMeans.rotate_wald h

theorem fixed_form {q : Quad} (h₁ : flip₁ q = q) (h₂ : flip₂ q = q)
    (he : exchange q = q) : q = pattern q.ab q.ab q.ad := by
  exact ProjectedMeans.fixed_form h₁ h₂ he

theorem fixed_pattern_bounds {x z : ℝ} (h : WaldQuad (pattern x x z)) :
    0 ≤ x ∧ x ≤ z ∧ z < 1 := by
  exact ProjectedMeans.fixed_pattern_bounds h

theorem pattern_wald {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    WaldQuad (pattern x y y) := by
  exact ProjectedMeans.pattern_wald hy hyx hx

theorem equal_pendants (p s : ℝ) :
    quartetMap p p p p s = pattern (p * p) (p * p * s) (p * p * s) := by
  exact ProjectedMeans.equal_pendants p s

theorem positive_edge_parameters {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1) :
    0 < p * p * s ∧ p * p * s < p * p ∧ p * p < 1 := by
  exact ProjectedMeans.positive_edge_parameters hp hp₁ hs hs₁

theorem rearrangement_identity (u v w x z : ℝ) :
    spectralScore u v w x x z - spectralScore u v w z x x =
      2 * (Real.log (1 - 2 * x + z) - Real.log (1 - z)) * (v - w) := by
  exact ProjectedMeans.rearrangement_identity u v w x z

theorem opposite_branch_strict {score : Quad → ℝ} {u v w x z : ℝ}
    (hc : CompatibleScore score u v w) (hgap : w < v)
    (hx : 0 ≤ x) (hxz : x < z) (hz : z < 1) :
    score (pattern z x x) < score (pattern x x z) := by
  exact ProjectedMeans.opposite_branch_strict hc hgap hx hxz hz

theorem hasDerivAt_star {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (starScore u v w) (starDerivative u v w t) t := by
  exact ProjectedMeans.hasDerivAt_star ht ht₁

theorem hasDerivAt_split {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (splitScore u v w t) (splitDerivative u v w t) 0 := by
  exact ProjectedMeans.hasDerivAt_split ht ht₁

theorem right_derivative_nonneg {f : ℝ → ℝ} {d δ : ℝ}
    (hd : HasDerivAt f d 0) (hδ : 0 < δ)
    (hm : ∀ e ∈ Icc (0 : ℝ) δ, f 0 ≤ f e) : 0 ≤ d := by
  exact ProjectedMeans.right_derivative_nonneg hd hδ hm

theorem derivative_relation (u v w t : ℝ) :
    3 * splitDerivative u v w t - starDerivative u v w t =
      4 * (w - v) / (1 - t) := by
  exact ProjectedMeans.derivative_relation u v w t

theorem star_no_minimum {score : Quad → ℝ} {u v w t : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    (ht : 0 ≤ t) (ht₁ : t < 1) : ¬ IsMinimizer score (pattern t t t) := by
  exact ProjectedMeans.star_no_minimum hc hgap hzero ht ht₁

theorem distinct_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  exact ProjectedMeans.distinct_minimizer hc hgap hzero hm

theorem no_unique_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u) :
    ¬ ∃! q, IsMinimizer score q := by
  exact ProjectedMeans.no_unique_minimizer hc hgap hzero

theorem selection_breaks_symmetry {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    flip₁ q ≠ q ∨ flip₂ q ≠ q ∨ exchange q ≠ q := by
  exact ProjectedMeans.selection_breaks_symmetry hc hgap hzero hm

theorem sample_log_conditions {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    sampleW a < sampleV a b ∧ 2 * sampleV a b + sampleW a < 3 * sampleU a b := by
  exact ProjectedMeans.sample_log_conditions hb hba ha

theorem sample_membership {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    WaldQuad (pattern a b b) ∧ WaldQuad (pattern b a b) := by
  exact ProjectedMeans.sample_membership hb hba ha

theorem sample_no_unique {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a)) :
    ¬ ∃! q, IsMinimizer score q := by
  exact ProjectedMeans.sample_no_unique hb hba ha hc

theorem sample_distinct_minimizer {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  exact ProjectedMeans.sample_distinct_minimizer hb hba ha hc hq

theorem resolved_positive_family {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1)
    {score : Quad → ℝ}
    (hc : CompatibleScore score (sampleU (p * p) (p * p * s))
      (sampleV (p * p) (p * p * s)) (sampleW (p * p))) :
    ¬ ∃! q, IsMinimizer score q := by
  exact ProjectedMeans.resolved_positive_family hp hp₁ hs hs₁ hc

theorem hadamard_orthogonal : hadamard.transpose * hadamard = 1 := by
  exact ProjectedMeans.hadamard_orthogonal

theorem pattern_diagonalization (x y z : ℝ) :
    hadamard.transpose * covariance (pattern x y z) * hadamard =
      Matrix.diagonal ![1 + x + y + z, 1 + x - y - z,
        1 - x + y - z, 1 - x - y + z] := by
  exact ProjectedMeans.pattern_diagonalization x y z

theorem sample_one_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern a b b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 + a - 2 * b, 1 - a, 1 - a] := by
  exact ProjectedMeans.sample_one_diagonalization a b

theorem sample_two_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern b a b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 - a, 1 + a - 2 * b, 1 - a] := by
  exact ProjectedMeans.sample_two_diagonalization a b

theorem lift_global_min {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x : α} (hx : GlobalMin f x) : GlobalMin g (lift x) := by
  exact ProjectedMeans.lift_global_min restrict lift hbound hexact hx

theorem lift_distinct_minima {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hsection : ∀ x, restrict (lift x) = x)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x x' : α} (hx : GlobalMin f x) (hx' : GlobalMin f x') (hne : x ≠ x') :
    GlobalMin g (lift x) ∧ GlobalMin g (lift x') ∧ lift x ≠ lift x' := by
  exact ProjectedMeans.lift_distinct_minima restrict lift hsection hbound hexact hx hx' hne

theorem distinct_relabelled_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  exact ProjectedMeans.distinct_relabelled_minimizer hc hgap hzero hm

theorem sample_distinct_relabelled_minimizer {a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  exact ProjectedMeans.sample_distinct_relabelled_minimizer hb hba ha hc hq

end ProjectedMeansChallenge
