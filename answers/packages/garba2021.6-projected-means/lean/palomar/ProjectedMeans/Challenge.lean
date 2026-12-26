import Mathlib

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ProjectedMeans

@[ext] structure Quad where
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  cd : ℝ

def pattern (x y z : ℝ) : Quad := ⟨x, y, z, z, y, x⟩

def bounds (q : Quad) : Prop :=
  0 ≤ q.ab ∧ q.ab < 1 ∧ 0 ≤ q.ac ∧ q.ac < 1 ∧
  0 ≤ q.ad ∧ q.ad < 1 ∧ 0 ≤ q.bc ∧ q.bc < 1 ∧
  0 ≤ q.bd ∧ q.bd < 1 ∧ 0 ≤ q.cd ∧ q.cd < 1

def triple (x y z : ℝ) : Prop := x * y ≤ z ∧ x * z ≤ y ∧ y * z ≤ x

def triangles (q : Quad) : Prop :=
  triple q.ab q.ac q.bc ∧ triple q.ab q.ad q.bd ∧
  triple q.ac q.ad q.cd ∧ triple q.bc q.bd q.cd

def minTwice (p q r : ℝ) : Prop :=
  (p = q ∧ p ≤ r) ∨ (p = r ∧ p ≤ q) ∨ (q = r ∧ q ≤ p)

def fourPoint (q : Quad) : Prop :=
  minTwice (q.ab * q.cd) (q.ac * q.bd) (q.ad * q.bc)

def WaldQuad (q : Quad) : Prop := bounds q ∧ triangles q ∧ fourPoint q

/-- Relabelling by (a b)(c d). -/
def flip₁ (q : Quad) : Quad := ⟨q.ab, q.bd, q.bc, q.ad, q.ac, q.cd⟩

/-- Relabelling by (a c)(b d). -/
def flip₂ (q : Quad) : Quad := ⟨q.cd, q.ac, q.bc, q.ad, q.bd, q.ab⟩

/-- Relabelling by (b c), which exchanges the two observations. -/
def exchange (q : Quad) : Quad := ⟨q.ac, q.ab, q.ad, q.bc, q.cd, q.bd⟩

/-- Relabelling by (b d). This preserves the forest domain, not the target. -/
def rotate (q : Quad) : Quad := ⟨q.ad, q.ac, q.ab, q.cd, q.bd, q.bc⟩

def spectralScore (u v w x y z : ℝ) : ℝ :=
  (Real.log (1 + x + y + z) - u) ^ 2 +
  (Real.log (1 + x - y - z) - v) ^ 2 +
  (Real.log (1 - x + y - z) - v) ^ 2 +
  (Real.log (1 - x - y + z) - w) ^ 2

def starScore (u v w t : ℝ) : ℝ :=
  (Real.log (1 + 3 * t) - u) ^ 2 +
  2 * (Real.log (1 - t) - v) ^ 2 + (Real.log (1 - t) - w) ^ 2

def splitScore (u v w t e : ℝ) : ℝ :=
  (Real.log (1 + 3 * t + e) - u) ^ 2 +
  (Real.log (1 - t + e) - v) ^ 2 +
  (Real.log (1 - t - e) - v) ^ 2 +
  (Real.log (1 - t - e) - w) ^ 2

def starDerivative (u v w t : ℝ) : ℝ :=
  6 * (Real.log (1 + 3 * t) - u) / (1 + 3 * t) -
  4 * (Real.log (1 - t) - v) / (1 - t) -
  2 * (Real.log (1 - t) - w) / (1 - t)

def splitDerivative (u v w t : ℝ) : ℝ :=
  2 * (Real.log (1 + 3 * t) - u) / (1 + 3 * t) -
  2 * (Real.log (1 - t) - w) / (1 - t)

structure CompatibleScore (score : Quad → ℝ) (u v w : ℝ) : Prop where
  flip₁_eq : ∀ q, score (flip₁ q) = score q
  flip₂_eq : ∀ q, score (flip₂ q) = score q
  exchange_eq : ∀ q, score (exchange q) = score q
  spectral_eq : ∀ x y z, WaldQuad (pattern x y z) →
    score (pattern x y z) = spectralScore u v w x y z

def IsMinimizer (score : Quad → ℝ) (q : Quad) : Prop :=
  WaldQuad q ∧ ∀ r, WaldQuad r → score q ≤ score r

def sampleU (a b : ℝ) : ℝ := Real.log (1 + a + 2 * b)
def sampleV (a b : ℝ) : ℝ :=
  (Real.log (1 + a - 2 * b) + Real.log (1 - a)) / 2
def sampleW (a : ℝ) : ℝ := Real.log (1 - a)

/-- Four pendant edge correlations and one internal edge correlation, split ab|cd. -/
def quartetMap (p₁ p₂ p₃ p₄ s : ℝ) : Quad :=
  ⟨p₁ * p₂, p₁ * s * p₃, p₁ * s * p₄,
    p₂ * s * p₃, p₂ * s * p₄, p₃ * p₄⟩

def GlobalMin {α : Type*} (f : α → ℝ) (x : α) : Prop := ∀ y, f x ≤ f y

def covariance (q : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, q.ab, q.ac, q.ad;
     q.ab, 1, q.bc, q.bd;
     q.ac, q.bc, 1, q.cd;
     q.ad, q.bd, q.cd, 1]

def hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

end ProjectedMeans
-- END SHARED DEFINITIONS

namespace ProjectedMeansChallenge

open ProjectedMeans Set
open scoped Topology

theorem flip₁_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₁ q) := by
  sorry

theorem flip₂_wald {q : Quad} (h : WaldQuad q) : WaldQuad (flip₂ q) := by
  sorry

theorem exchange_wald {q : Quad} (h : WaldQuad q) : WaldQuad (exchange q) := by
  sorry

theorem rotate_wald {q : Quad} (h : WaldQuad q) : WaldQuad (rotate q) := by
  sorry

theorem fixed_form {q : Quad} (h₁ : flip₁ q = q) (h₂ : flip₂ q = q)
    (he : exchange q = q) : q = pattern q.ab q.ab q.ad := by
  sorry

theorem fixed_pattern_bounds {x z : ℝ} (h : WaldQuad (pattern x x z)) :
    0 ≤ x ∧ x ≤ z ∧ z < 1 := by
  sorry

theorem pattern_wald {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x < 1) :
    WaldQuad (pattern x y y) := by
  sorry

theorem equal_pendants (p s : ℝ) :
    quartetMap p p p p s = pattern (p * p) (p * p * s) (p * p * s) := by
  sorry

theorem positive_edge_parameters {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1) :
    0 < p * p * s ∧ p * p * s < p * p ∧ p * p < 1 := by
  sorry

theorem rearrangement_identity (u v w x z : ℝ) :
    spectralScore u v w x x z - spectralScore u v w z x x =
      2 * (Real.log (1 - 2 * x + z) - Real.log (1 - z)) * (v - w) := by
  sorry

theorem opposite_branch_strict {score : Quad → ℝ} {u v w x z : ℝ}
    (hc : CompatibleScore score u v w) (hgap : w < v)
    (hx : 0 ≤ x) (hxz : x < z) (hz : z < 1) :
    score (pattern z x x) < score (pattern x x z) := by
  sorry

theorem hasDerivAt_star {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (starScore u v w) (starDerivative u v w t) t := by
  sorry

theorem hasDerivAt_split {u v w t : ℝ} (ht : 0 ≤ t) (ht₁ : t < 1) :
    HasDerivAt (splitScore u v w t) (splitDerivative u v w t) 0 := by
  sorry

theorem right_derivative_nonneg {f : ℝ → ℝ} {d δ : ℝ}
    (hd : HasDerivAt f d 0) (hδ : 0 < δ)
    (hm : ∀ e ∈ Icc (0 : ℝ) δ, f 0 ≤ f e) : 0 ≤ d := by
  sorry

theorem derivative_relation (u v w t : ℝ) :
    3 * splitDerivative u v w t - starDerivative u v w t =
      4 * (w - v) / (1 - t) := by
  sorry

theorem star_no_minimum {score : Quad → ℝ} {u v w t : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    (ht : 0 ≤ t) (ht₁ : t < 1) : ¬ IsMinimizer score (pattern t t t) := by
  sorry

theorem distinct_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  sorry

theorem no_unique_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u) :
    ¬ ∃! q, IsMinimizer score q := by
  sorry

theorem selection_breaks_symmetry {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    flip₁ q ≠ q ∨ flip₂ q ≠ q ∨ exchange q ≠ q := by
  sorry

theorem sample_log_conditions {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    sampleW a < sampleV a b ∧ 2 * sampleV a b + sampleW a < 3 * sampleU a b := by
  sorry

theorem sample_membership {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1) :
    WaldQuad (pattern a b b) ∧ WaldQuad (pattern b a b) := by
  sorry

theorem sample_no_unique {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a)) :
    ¬ ∃! q, IsMinimizer score q := by
  sorry

theorem sample_distinct_minimizer {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q := by
  sorry

theorem resolved_positive_family {p s : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hs : 0 < s) (hs₁ : s < 1)
    {score : Quad → ℝ}
    (hc : CompatibleScore score (sampleU (p * p) (p * p * s))
      (sampleV (p * p) (p * p * s)) (sampleW (p * p))) :
    ¬ ∃! q, IsMinimizer score q := by
  sorry

theorem hadamard_orthogonal : hadamard.transpose * hadamard = 1 := by
  sorry

theorem pattern_diagonalization (x y z : ℝ) :
    hadamard.transpose * covariance (pattern x y z) * hadamard =
      Matrix.diagonal ![1 + x + y + z, 1 + x - y - z,
        1 - x + y - z, 1 - x - y + z] := by
  sorry

theorem sample_one_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern a b b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 + a - 2 * b, 1 - a, 1 - a] := by
  sorry

theorem sample_two_diagonalization (a b : ℝ) :
    hadamard.transpose * covariance (pattern b a b) * hadamard =
      Matrix.diagonal ![1 + a + 2 * b, 1 - a, 1 + a - 2 * b, 1 - a] := by
  sorry

theorem lift_global_min {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x : α} (hx : GlobalMin f x) : GlobalMin g (lift x) := by
  sorry

theorem lift_distinct_minima {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (restrict : β → α) (lift : α → β)
    (hsection : ∀ x, restrict (lift x) = x)
    (hbound : ∀ y, f (restrict y) ≤ g y)
    (hexact : ∀ x, g (lift x) = f x)
    {x x' : α} (hx : GlobalMin f x) (hx' : GlobalMin f x') (hne : x ≠ x') :
    GlobalMin g (lift x) ∧ GlobalMin g (lift x') ∧ lift x ≠ lift x' := by
  sorry

theorem distinct_relabelled_minimizer {score : Quad → ℝ} {u v w : ℝ}
    (hc : CompatibleScore score u v w)
    (hgap : w < v) (hzero : 2 * v + w < 3 * u)
    {q : Quad} (hm : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  sorry

theorem sample_distinct_relabelled_minimizer {a b : ℝ}
    (hb : 0 ≤ b) (hba : b < a) (ha : a < 1)
    {score : Quad → ℝ} (hc : CompatibleScore score (sampleU a b) (sampleV a b) (sampleW a))
    {q : Quad} (hq : IsMinimizer score q) :
    ∃ r, IsMinimizer score r ∧ r ≠ q ∧
      (r = flip₁ q ∨ r = flip₂ q ∨ r = exchange q) := by
  sorry

end ProjectedMeansChallenge
