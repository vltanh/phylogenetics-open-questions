import Mathlib

noncomputable section

namespace CertifiedStopping
open scoped BigOperators
open Filter Topology

/-! Independent statement file. The only intentional holes in this package. -/

-- BEGIN SHARED DEFINITIONS
structure Geometry (X : Type*) where
  dist : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ dist x y
  self : ∀ x, dist x x = 0
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  mix : X → X → ℝ → X
  convexSq : ∀ x y z t, 0 ≤ t → t ≤ 1 →
    dist (mix x y t) z ^ 2 ≤
      (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
        t * (1 - t) * dist x y ^ 2
  fourPoint : ∀ x b p q,
    dist b q ^ 2 - dist x q ^ 2 - dist b p ^ 2 + dist x p ^ 2 ≤
      2 * dist x b * dist p q

structure Law (X I : Type*) where
  point : I → X
  weight : I → ℝ

def IsLaw {X I : Type*} [Fintype I] (P : Law X I) : Prop :=
  (∀ i, 0 ≤ P.weight i) ∧ ∑ i, P.weight i = 1

def risk {X I : Type*} [Fintype I] (d : X → X → ℝ) (P : Law X I) (z : X) : ℝ :=
  ∑ i, P.weight i * d z (P.point i) ^ 2

def IsMean {X I : Type*} [Fintype I] (d : X → X → ℝ)
    (P : Law X I) (b : X) : Prop := ∀ z, risk d P b ≤ risk d P z

def IsCoupling {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧
    (∀ i, ∑ j, π i j = P.weight i) ∧ (∀ j, ∑ i, π i j = Q.weight j)

def transportCost {X I J : Type*} [Fintype I] [Fintype J]
    (d : X → X → ℝ) (P : Law X I) (Q : Law X J) (π : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, π i j * d (P.point i) (Q.point j)

def UnitWeight := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

inductive Blend (I : Type*) where
  | leaf (i : I)
  | node (t : UnitWeight) (left right : Blend I)

def coefficient {I : Type*} [DecidableEq I] : Blend I → I → ℝ
  | .leaf j, i => if j = i then 1 else 0
  | .node t l r, i => (1 - t.val) * coefficient l i + t.val * coefficient r i

def blendLaw {X I : Type*} [DecidableEq I] (p : I → X) (B : Blend I) : Law X I :=
  ⟨p, coefficient B⟩

def center {X I : Type*} (G : Geometry X) (p : I → X) : Blend I → X
  | .leaf i => p i
  | .node t l r => G.mix (center G p l) (center G p r) t.val

def credit {X I : Type*} (G : Geometry X) (p : I → X) : Blend I → ℝ
  | .leaf _ => 0
  | .node t l r => (1 - t.val) * credit G p l + t.val * credit G p r +
      t.val * (1 - t.val) * G.dist (center G p l) (center G p r) ^ 2

def gap {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) : ℝ :=
  risk G.dist (blendLaw p B) (center G p B) - credit G p B

def certificateRadius (g w : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 + 2 * g)) / 2

def reciprocalWeight (n : ℕ) : UnitWeight :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).2
      linarith [Nat.cast_nonneg (α := ℝ) n]⟩

def sturmBlend {I : Type*} (y : ℕ → I) : ℕ → Blend I
  | 0 => .leaf (y 0)
  | n + 1 => .node (reciprocalWeight n) (sturmBlend y n) (.leaf (y (n + 1)))

def accumulatedCredit {X I : Type*} (G : Geometry X) (p : I → X) (y : ℕ → I) : ℕ → ℝ
  | 0 => 0
  | n + 1 => accumulatedCredit G p y n +
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) *
        G.dist (center G p (sturmBlend y n)) (p (y (n + 1))) ^ 2

inductive Ray where
  | a | b | c
  deriving DecidableEq, Fintype

/-- Coordinates on a tripod; only points with nonnegative second coordinate are used.
All three zero-radius coordinates represent the same metric point. -/
abbrev StarPoint := Ray × ℝ

def starDist (x y : StarPoint) : ℝ :=
  if x.1 = y.1 then |x.2 - y.2| else x.2 + y.2

def starOrigin : StarPoint := (.a, 0)
def starNodes (a c : ℝ) : Fin 4 → StarPoint :=
  ![(.a, a), (.b, a), (.c, c), starOrigin]
def starP (a c : ℝ) : Law StarPoint (Fin 4) :=
  ⟨starNodes a c, ![1 / 3, 1 / 3, 2 * a / (3 * c), (c - 2 * a) / (3 * c)]⟩
def starQ (a c : ℝ) : Law StarPoint (Fin 4) :=
  ⟨starNodes a c, ![1 / 3, 1 / 3, 1 / 3, 0]⟩
def starPlan (a c : ℝ) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then 1 / 3
  else if i = 1 ∧ j = 1 then 1 / 3
  else if i = 2 ∧ j = 2 then 2 * a / (3 * c)
  else if i = 3 ∧ j = 2 then (c - 2 * a) / (3 * c)
  else 0

def starL (a c : ℝ) : ℝ := 2 * a ^ 2 / 3 + 2 * c ^ 2 / 9
/-- Constant-speed interpolation in raw tripod coordinates. -/
def starMix (x y : StarPoint) (t : ℝ) : StarPoint :=
  if x.1 = y.1 then (x.1, (1 - t) * x.2 + t * y.2)
  else if 0 ≤ (1 - t) * x.2 - t * y.2 then
    (x.1, (1 - t) * x.2 - t * y.2)
  else (y.1, t * y.2 - (1 - t) * x.2)

def lineP (w : ℝ) : Law ℝ (Fin 2) := ⟨![w, -w], ![1 / 2, 1 / 2]⟩
def lineQ (w : ℝ) : Law ℝ (Fin 1) := ⟨![w], ![1]⟩
def linePlan (_w : ℝ) (_i : Fin 2) (_j : Fin 1) : ℝ := 1 / 2
-- END SHARED DEFINITIONS

theorem blend_minorant {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) (z : X) :
    G.dist (center G p B) z ^ 2 + credit G p B ≤ risk G.dist (blendLaw p B) z := by
  sorry

theorem gap_nonneg {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) : 0 ≤ gap G p B := by
  sorry

theorem risk_convex_sq {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b x : X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    risk G.dist P (G.mix b x t) ≤
      (1 - t) * risk G.dist P b + t * risk G.dist P x -
        t * (1 - t) * G.dist b x ^ 2 := by
  sorry

theorem mean_variance {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b : X)
    (hb : IsMean G.dist P b) (x : X) :
    G.dist x b ^ 2 ≤ risk G.dist P x - risk G.dist P b := by
  sorry

theorem coupled_contrast {X I J : Type*} [Fintype I] [Fintype J]
    (G : Geometry X) (P : Law X I) (Q : Law X J)
    (π : I → J → ℝ) (hπ : IsCoupling P Q π) (x b : X) :
    risk G.dist Q b - risk G.dist Q x - risk G.dist P b + risk G.dist P x ≤
      2 * G.dist x b * transportCost G.dist P Q π := by
  sorry

theorem coupling_potential_lower {X I J : Type*} [Fintype I] [Fintype J]
    (d : X → X → ℝ) (P : Law X I) (Q : Law X J) (π : I → J → ℝ)
    (hπ : IsCoupling P Q π) (f : X → ℝ)
    (hf : ∀ i j, f (Q.point j) - f (P.point i) ≤ d (P.point i) (Q.point j)) :
    (∑ j, Q.weight j * f (Q.point j)) - (∑ i, P.weight i * f (P.point i)) ≤
      transportCost d P Q π := by
  sorry

theorem certificate_quadratic {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) :
    2 * G.dist (center G p B) b ^ 2 ≤ gap G p B +
      2 * G.dist (center G p B) b * transportCost G.dist P (blendLaw p B) π := by
  sorry

theorem quadratic_implies_radius {r g w : ℝ} (hg : 0 ≤ g)
    (h : 2 * r ^ 2 ≤ g + 2 * r * w) : r ≤ certificateRadius g w := by
  sorry

theorem radius_quadratic {g w : ℝ} (hg : 0 ≤ g) :
    2 * certificateRadius g w ^ 2 = g + 2 * certificateRadius g w * w := by
  sorry

theorem radius_ge_transport {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    w ≤ certificateRadius g w := by
  sorry

theorem radius_le_iff {g w e : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ e ↔ w ≤ e ∧ g ≤ 2 * e * (e - w) := by
  sorry

theorem radius_better_than_triangle {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ w + Real.sqrt (g / 2) := by
  sorry

theorem certified_distance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius (gap G p B) W := by
  sorry

theorem certified_tolerance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W e : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W)
    (he : W ≤ e) (hg : gap G p B ≤ 2 * e * (e - W)) :
    G.dist (center G p B) b ≤ e := by
  sorry

theorem certified_enclosure {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (U W : ℝ)
    (hU : gap G p B ≤ U) (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius U W := by
  sorry

theorem sturm_weights {I : Type*} [DecidableEq I] (y : ℕ → I) (n : ℕ) (i : I) :
    ((n : ℝ) + 1) * coefficient (sturmBlend y n) i =
      ∑ k ∈ Finset.range (n + 1), (if y k = i then (1 : ℝ) else 0) := by
  sorry

theorem sturm_credit {X I : Type*} (G : Geometry X) (p : I → X) (y : ℕ → I) (n : ℕ) :
    ((n : ℝ) + 1) * credit G p (sturmBlend y n) = accumulatedCredit G p y n := by
  sorry

theorem sturm_certified_distance {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (y : ℕ → I) (n : ℕ)
    (π : I → I → ℝ) (hπ : IsCoupling P (blendLaw P.point (sturmBlend y n)) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw P.point (sturmBlend y n)) π ≤ W) :
    G.dist (center G P.point (sturmBlend y n)) b ≤
      certificateRadius (gap G P.point (sturmBlend y n)) W := by
  sorry

theorem star_path_center (a c : ℝ) (hc : 0 < c) :
    starMix (starMix (.a, a) (.b, a) (1 / 2)) (.c, c) (1 / 3) = (.c, c / 3) := by
  sorry

theorem star_path_credit (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ((1 / 2 : ℝ) * starDist (.a, a) (.b, a) ^ 2 +
        (2 / 3 : ℝ) * starDist starOrigin (.c, c) ^ 2) / 3 = starL a c := by
  sorry

theorem star_risk_increment (a c r : ℝ) (hc : c ≠ 0) :
    risk starDist (starP a c) (.a, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.b, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.c, r) - risk starDist (starP a c) starOrigin = r ^ 2 := by
  sorry

theorem star_population_minimum (a c : ℝ) (ha : 0 ≤ a) (hc : c ≠ 0)
    (z : StarPoint) (hz : 0 ≤ z.2) :
    risk starDist (starP a c) starOrigin ≤ risk starDist (starP a c) z := by
  sorry

theorem star_law (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsLaw (starP a c) ∧ IsLaw (starQ a c) := by
  sorry

theorem star_plan_coupling (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsCoupling (starP a c) (starQ a c) (starPlan a c) := by
  sorry

theorem star_transport_cost (a c : ℝ) (hc : c ≠ 0) :
    transportCost starDist (starP a c) (starQ a c) (starPlan a c) = (c - 2 * a) / 3 := by
  sorry

theorem star_radial_lipschitz (x y : StarPoint) (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    y.2 - x.2 ≤ starDist x y := by
  sorry

theorem star_transport_optimal (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (π : Fin 4 → Fin 4 → ℝ) (hπ : IsCoupling (starP a c) (starQ a c) π) :
    (c - 2 * a) / 3 ≤ transportCost starDist (starP a c) (starQ a c) π := by
  sorry

theorem star_gap_value (a c : ℝ) :
    risk starDist (starQ a c) (.c, c / 3) - starL a c = 4 * a * c / 9 := by
  sorry

theorem star_sharp_radius (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    certificateRadius (4 * a * c / 9) ((c - 2 * a) / 3) = c / 3 := by
  sorry

theorem star_positive_path_mass (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < (starP a c).weight 0 * (starP a c).weight 1 * (starP a c).weight 2 := by
  sorry

theorem all_pairs_attained (g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2 * a ≤ c ∧
      4 * a * c / 9 = g ∧ (c - 2 * a) / 3 = w ∧ c / 3 = certificateRadius g w := by
  sorry

theorem line_risk_identity (w z : ℝ) :
    risk (fun x y : ℝ => |x - y|) (lineP w) z = z ^ 2 + w ^ 2 := by
  sorry

theorem line_mean (w : ℝ) : IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 := by
  sorry

theorem line_plan (w : ℝ) : IsCoupling (lineP w) (lineQ w) (linePlan w) := by
  sorry

theorem line_cost (w : ℝ) (hw : 0 ≤ w) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) (linePlan w) = w := by
  sorry

theorem radius_zero_gap (w : ℝ) (hw : 0 ≤ w) : certificateRadius 0 w = w := by
  sorry

theorem positive_gap_sharp_example (g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2 * a ≤ c ∧
      IsLaw (starP a c) ∧ IsLaw (starQ a c) ∧
      (∀ z : StarPoint, 0 ≤ z.2 →
        risk starDist (starP a c) starOrigin ≤ risk starDist (starP a c) z) ∧
      IsCoupling (starP a c) (starQ a c) (starPlan a c) ∧
      transportCost starDist (starP a c) (starQ a c) (starPlan a c) = w ∧
      (∀ π : Fin 4 → Fin 4 → ℝ, IsCoupling (starP a c) (starQ a c) π →
        w ≤ transportCost starDist (starP a c) (starQ a c) π) ∧
      starMix (starMix (.a, a) (.b, a) (1 / 2)) (.c, c) (1 / 3) = (.c, c / 3) ∧
      risk starDist (starQ a c) (.c, c / 3) - starL a c = g ∧
      starDist (.c, c / 3) starOrigin = certificateRadius g w ∧
      0 < (starP a c).weight 0 * (starP a c).weight 1 * (starP a c).weight 2 := by
  sorry

theorem line_law (w : ℝ) : IsLaw (lineP w) ∧ IsLaw (lineQ w) := by
  sorry

theorem line_all_coupling_cost (w : ℝ) (hw : 0 ≤ w)
    (π : Fin 2 → Fin 1 → ℝ) (hπ : IsCoupling (lineP w) (lineQ w) π) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w := by
  sorry

theorem zero_gap_sharp_example (w : ℝ) (hw : 0 ≤ w) :
    IsLaw (lineP w) ∧ IsLaw (lineQ w) ∧
    IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 ∧
    IsCoupling (lineP w) (lineQ w) (linePlan w) ∧
    (∀ π : Fin 2 → Fin 1 → ℝ, IsCoupling (lineP w) (lineQ w) π →
      transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w) ∧
    risk (fun x y : ℝ => |x - y|) (lineQ w) w - 0 = 0 ∧
    |w - 0| = certificateRadius 0 w ∧ 0 < (lineP w).weight 0 := by
  sorry

theorem radius_tendsto_zero {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (g n) (w n)) atTop (𝓝 0) := by
  sorry

theorem risk_credit_radius_tendsto_zero {f l w : ℕ → ℝ} {v : ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (hl : Tendsto l atTop (𝓝 v))
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (f n - l n) (w n)) atTop (𝓝 0) := by
  sorry

theorem eventual_tolerance {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, certificateRadius (g n) (w n) ≤ e := by
  sorry

end CertifiedStopping
