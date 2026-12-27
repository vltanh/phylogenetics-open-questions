import PlanarFan.Main

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter

noncomputable section
open scoped Classical

namespace PlanarFanChallenge

abbrev Point := ℝ × ℝ

def sqNorm (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def dot (p u : Point) : ℝ := p.1 * u.1 + p.2 * u.2

def UnitRay (u : Point) : Prop := sqNorm u = 1

def rayPoint (u : Point) (a : ℝ) : Point := (a * u.1, a * u.2)

def sqDistance (p q : Point) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

def rayDistanceSq (p u : Point) : ℝ := sqNorm p - (max (dot p u) 0) ^ 2

def RejectAll {n : ℕ} (u : Fin n → Point) (p : Point) (t : ℝ) : Prop :=
  ∀ i, t < rayDistanceSq p (u i)

def normalizer : ℝ := Real.sqrt (2 * Real.pi)

def normalPdf (x : ℝ) : ℝ := Real.exp (-(x ^ 2) / 2) / normalizer

def normalTail (x : ℝ) : ℝ := (1 : ℝ) / 2 - ∫ s in (0 : ℝ)..x, normalPdf s

def edgePrimitive (c A B r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, normalPdf (s - B) * normalTail (c * s - A)

def edgeSquaredCDF (c A B t : ℝ) : ℝ := edgePrimitive c A B (Real.sqrt t)

def edgeDensity (c A B t : ℝ) : ℝ :=
  normalPdf (Real.sqrt t - B) * normalTail (c * Real.sqrt t - A) /
    (2 * Real.sqrt t)

def tailProfile {n : ℕ} (c w : Fin n → ℝ) (A D x : ℝ) : ℝ :=
  A + D * x + ∑ i, w i * normalTail (c i * x)

def profileSlope {n : ℕ} (c w : Fin n → ℝ) (D x : ℝ) : ℝ :=
  D - ∑ i, w i * c i * normalPdf (c i * x)

def samplePoint (k : ℕ) : ℝ := Real.sqrt (2 * ((k : ℝ) + 1))

def gaussianWeight (mu p : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (normalPdf (p.1 - mu.1) * normalPdf (p.2 - mu.2))

def rejectionWeight {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ)
    (p : Point) : ℝ≥0∞ :=
  if RejectAll u p t then gaussianWeight mu p else 0

def gaussianRayTail {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p, rejectionWeight u mu t p

def polarRayTail {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in polarCoord.target,
    ENNReal.ofReal p.1 • rejectionWeight u mu t (polarCoord.symm p)

theorem projection_completion (p u : Point) (hu : UnitRay u) (a : ℝ) :
    sqDistance p (rayPoint u a) = sqNorm p - (dot p u) ^ 2 + (a - dot p u) ^ 2 := by
  exact PlanarFan.projection_completion p u hu a

theorem projection_lower_bound (p u : Point) (hu : UnitRay u) (a : ℝ) (ha : 0 ≤ a) :
    rayDistanceSq p u ≤ sqDistance p (rayPoint u a) := by
  exact PlanarFan.projection_lower_bound p u hu a ha

theorem projection_attained (p u : Point) (hu : UnitRay u) :
    sqDistance p (rayPoint u (max (dot p u) 0)) = rayDistanceSq p u := by
  exact PlanarFan.projection_attained p u hu

theorem ray_distance_isLeast (p u : Point) (hu : UnitRay u) :
    IsLeast {z : ℝ | ∃ a : ℝ, 0 ≤ a ∧ z = sqDistance p (rayPoint u a)}
      (rayDistanceSq p u) := by
  exact PlanarFan.ray_distance_isLeast p u hu

theorem reject_iff_all_ray_points {n : ℕ} (u : Fin n → Point)
    (hu : ∀ i, UnitRay (u i)) (p : Point) (t : ℝ) :
    RejectAll u p t ↔ ∀ i a, 0 ≤ a → t < sqDistance p (rayPoint (u i) a) := by
  exact PlanarFan.reject_iff_all_ray_points u hu p t

theorem dominant_ray_minimum {n : ℕ} (u : Fin n → Point)
    (hu : ∀ i, UnitRay (u i)) (p : Point) (i : Fin n)
    (hi : 0 ≤ dot p (u i)) (hdom : ∀ j, dot p (u j) ≤ dot p (u i)) :
    ∀ j a, 0 ≤ a → rayDistanceSq p (u i) ≤ sqDistance p (rayPoint (u j) a) := by
  exact PlanarFan.dominant_ray_minimum u hu p i hi hdom

theorem halfangle_unit (c : ℝ) :
    UnitRay (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) := by
  exact PlanarFan.halfangle_unit c

theorem halfangle_bisector (a b c : ℝ) :
    a - dot (a,b) (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) =
      2 * (a - c * b) / (c ^ 2 + 1) := by
  exact PlanarFan.halfangle_bisector a b c

theorem halfangle_edge_cell (a b c : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha : c * b ≤ a) :
    b ^ 2 ≤ rayDistanceSq (a,b)
      (((c ^ 2 - 1) / (c ^ 2 + 1)), (2 * c / (c ^ 2 + 1))) := by
  exact PlanarFan.halfangle_edge_cell a b c hc hb ha

theorem normalTail_hasDerivAt (x : ℝ) : HasDerivAt normalTail (-normalPdf x) x := by
  exact PlanarFan.normalTail_hasDerivAt x

theorem edgeSquaredCDF_hasDerivAt (c A B t : ℝ) (ht : 0 < t) :
    HasDerivAt (edgeSquaredCDF c A B) (edgeDensity c A B t) t := by
  exact PlanarFan.edgeSquaredCDF_hasDerivAt c A B t ht

theorem tailProfile_hasDerivAt {n : ℕ} (c w : Fin n → ℝ) (A D x : ℝ) :
    HasDerivAt (tailProfile c w A D) (profileSlope c w D x) x := by
  exact PlanarFan.tailProfile_hasDerivAt c w A D x

theorem gaussianRayTail_eq_polar {n : ℕ} (u : Fin n → Point) (mu : Point) (t : ℝ) :
    gaussianRayTail u mu t = polarRayTail u mu t := by
  exact PlanarFan.gaussianRayTail_eq_polar u mu t

theorem gaussian_polar_factor (r theta mx my : ℝ) :
    normalPdf (r * Real.cos theta - mx) * normalPdf (r * Real.sin theta - my) =
      Real.exp (-(r^2 + mx^2 + my^2 -
        2*r*(mx*Real.cos theta + my*Real.sin theta))/2) / (2*Real.pi) := by
  exact PlanarFan.gaussian_polar_factor r theta mx my

theorem exponential_samples_identify {n : ℕ} (rates weights : Fin n → ℝ)
    (hr : Function.Injective rates)
    (h : ∀ k : Fin n,
      (∑ j, weights j * Real.exp (-rates j * ((k.val : ℝ)+1))) = 0) :
    weights = 0 := by
  exact PlanarFan.exponential_samples_identify rates weights hr h

theorem finite_profile_certificate {n : ℕ} (c w : Fin n → ℝ) (A D : ℝ)
    (hc : ∀ i, 0 < c i) (hinj : Function.Injective c)
    (hs : ∀ k : Fin (n+1), profileSlope c w D (samplePoint k.val) = 0)
    (hv : tailProfile c w A D 1 = 0) :
    w = 0 ∧ D = 0 ∧ A = 0 := by
  exact PlanarFan.finite_profile_certificate c w A D hc hinj hs hv

theorem normal_tail_profile_unique {n : ℕ} (c w : Fin n → ℝ) (A D : ℝ)
    (hc : ∀ i, 0 < c i) (hinj : Function.Injective c)
    (hzero : ∀ x : ℝ, 0 < x → tailProfile c w A D x = 0) :
    w = 0 ∧ D = 0 ∧ A = 0 := by
  exact PlanarFan.normal_tail_profile_unique c w A D hc hinj hzero

theorem normal_tail_profiles_equal_iff {n : ℕ} (c w v : Fin n → ℝ)
    (A D B E : ℝ) (hc : ∀ i, 0 < c i) (hinj : Function.Injective c) :
    (∀ x : ℝ, 0 < x → tailProfile c w A D x = tailProfile c v B E x) ↔
      w = v ∧ D = E ∧ A = B := by
  exact PlanarFan.normal_tail_profiles_equal_iff c w v A D B E hc hinj

end PlanarFanChallenge
