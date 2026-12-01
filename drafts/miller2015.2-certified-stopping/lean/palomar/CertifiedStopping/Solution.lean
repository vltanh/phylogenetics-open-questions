import Mathlib

noncomputable section

namespace CertifiedStopping

/-! Standalone proof replay; imports no Challenge or canonical project module. -/

-- Canonical replay: Defs.lean
open scoped BigOperators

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

-- Canonical replay: Core.lean
open scoped BigOperators

/-- The finite normalized weights really are the weights of the merge computation. -/
theorem coefficient_nonneg {I : Type*} [DecidableEq I] (B : Blend I) (i : I) :
    0 ≤ coefficient B i := by
  induction B with
  | leaf j => by_cases h : j = i <;> simp [coefficient, h]
  | node t l r hl hr =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hl)
      (mul_nonneg t.property.1 hr)

theorem coefficient_total {I : Type*} [Fintype I] [DecidableEq I] (B : Blend I) :
    ∑ i, coefficient B i = 1 := by
  induction B with
  | leaf j => simp [coefficient, eq_comm]
  | node t l r hl hr =>
    simp only [coefficient, Finset.sum_add_distrib, ← Finset.mul_sum, hl, hr]
    ring

theorem blend_is_law {X I : Type*} [Fintype I] [DecidableEq I]
    (p : I → X) (B : Blend I) : IsLaw (blendLaw p B) :=
  ⟨coefficient_nonneg B, coefficient_total B⟩

theorem risk_node {X I : Type*} [Fintype I] [DecidableEq I]
    (d : X → X → ℝ) (p : I → X) (t : UnitWeight) (l r : Blend I) (z : X) :
    risk d (blendLaw p (.node t l r)) z =
      (1 - t.val) * risk d (blendLaw p l) z + t.val * risk d (blendLaw p r) z := by
  simp [risk, blendLaw, coefficient, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- The scalar credit is a lower quadratic model of the actual finite empirical objective. -/
theorem blend_minorant {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) (z : X) :
    G.dist (center G p B) z ^ 2 + credit G p B ≤ risk G.dist (blendLaw p B) z := by
  induction B with
  | leaf i =>
    simp [center, credit, risk, blendLaw, coefficient, G.symm (p i) z]
  | node t l r hl hr =>
    rw [risk_node]
    simp only [center, credit]
    have hc := G.convexSq (center G p l) (center G p r) z t.val
      t.property.1 t.property.2
    have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr t.property.2)
    have hr' := mul_le_mul_of_nonneg_left hr t.property.1
    linarith

theorem gap_nonneg {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (p : I → X) (B : Blend I) : 0 ≤ gap G p B := by
  have h := blend_minorant G p B (center G p B)
  simpa [gap, G.self] using sub_nonneg.mpr h

theorem weighted_affine_sum {I : Type*} [Fintype I]
    (w f g : I → ℝ) (s t c : ℝ) :
    (∑ i, w i * (s * f i + t * g i - c)) =
      s * (∑ i, w i * f i) + t * (∑ i, w i * g i) - c * (∑ i, w i) := by
  calc
    _ = ∑ i, (s * (w i * f i) + t * (w i * g i) - c * w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem risk_convex_sq {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b x : X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    risk G.dist P (G.mix b x t) ≤
      (1 - t) * risk G.dist P b + t * risk G.dist P x -
        t * (1 - t) * G.dist b x ^ 2 := by
  calc
    _ ≤ ∑ i, P.weight i * ((1 - t) * G.dist b (P.point i) ^ 2 +
        t * G.dist x (P.point i) ^ 2 - t * (1 - t) * G.dist b x ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (G.convexSq b x (P.point i) t ht0 ht1) (hP.1 i)
    _ = _ := by rw [weighted_affine_sum, hP.2]; simp [risk]

/-- Derives the classical variance inequality from minimization and CAT convexity. -/
theorem mean_variance {X I : Type*} [Fintype I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (b : X)
    (hb : IsMean G.dist P b) (x : X) :
    G.dist x b ^ 2 ≤ risk G.dist P x - risk G.dist P b := by
  rw [G.symm x b]
  let v := G.dist b x ^ 2
  let e := risk G.dist P x - risk G.dist P b
  have he : 0 ≤ e := sub_nonneg.mpr (hb x)
  change v ≤ e
  by_contra h
  have hev : e < v := lt_of_not_ge h
  have hv : 0 < v := lt_of_le_of_lt he hev
  let t := (v - e) / (2 * v)
  have ht : 0 < t := div_pos (sub_pos.mpr hev) (by positivity)
  have ht1 : t ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * v)).2
    linarith
  have htEq : t * (2 * v) = v - e := by
    dsimp [t]
    field_simp [ne_of_gt hv]
  have hc := risk_convex_sq G P hP b x t ht.le ht1
  have hm := hb (G.mix b x t)
  have hbad : t * (v - e - t * v) ≤ 0 := by
    dsimp [v, e] at *
    nlinarith
  have hpositive : 0 < v - e - t * v := by nlinarith
  have := mul_pos ht hpositive
  linarith

theorem coupling_left {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : I → ℝ) : (∑ i, ∑ j, π i j * f i) = ∑ i, P.weight i * f i := by
  simp_rw [← Finset.sum_mul, hπ.2.1]

theorem coupling_right {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : J → ℝ) : (∑ i, ∑ j, π i j * f j) = ∑ j, Q.weight j * f j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hπ.2.2]

theorem coupling_difference {X I J : Type*} [Fintype I] [Fintype J]
    (P : Law X I) (Q : Law X J) (π : I → J → ℝ) (hπ : IsCoupling P Q π)
    (f : I → ℝ) (g : J → ℝ) :
    (∑ i, ∑ j, π i j * (g j - f i)) =
      (∑ j, Q.weight j * g j) - (∑ i, P.weight i * f i) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [coupling_right P Q π hπ g, coupling_left P Q π hπ f]

theorem transport_nonneg {X I J : Type*} [Fintype I] [Fintype J]
    (G : Geometry X) (P : Law X I) (Q : Law X J)
    (π : I → J → ℝ) (hπ : IsCoupling P Q π) :
    0 ≤ transportCost G.dist P Q π := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hπ.1 i j) (G.nonneg _ _)

/-- A concrete coupling transports loss contrasts, without assuming a mean of Q. -/
theorem coupled_contrast {X I J : Type*} [Fintype I] [Fintype J]
    (G : Geometry X) (P : Law X I) (Q : Law X J)
    (π : I → J → ℝ) (hπ : IsCoupling P Q π) (x b : X) :
    risk G.dist Q b - risk G.dist Q x - risk G.dist P b + risk G.dist P x ≤
      2 * G.dist x b * transportCost G.dist P Q π := by
  calc
    _ = ∑ i, ∑ j, π i j * ((G.dist b (Q.point j) ^ 2 - G.dist x (Q.point j) ^ 2) -
        (G.dist b (P.point i) ^ 2 - G.dist x (P.point i) ^ 2)) := by
      rw [coupling_difference P Q π hπ]
      simp only [risk, mul_sub, Finset.sum_sub_distrib]
      ring
    _ ≤ ∑ i, ∑ j, (2 * G.dist x b) * (π i j * G.dist (P.point i) (Q.point j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left (G.fourPoint x b (P.point i) (Q.point j))
        (hπ.1 i j)
      convert h using 1 <;> ring
    _ = _ := by simp [transportCost, Finset.mul_sum, mul_assoc]

/-- Finite Kantorovich weak duality; used to certify exact transport in the sharp example. -/
theorem coupling_potential_lower {X I J : Type*} [Fintype I] [Fintype J]
    (d : X → X → ℝ) (P : Law X I) (Q : Law X J) (π : I → J → ℝ)
    (hπ : IsCoupling P Q π) (f : X → ℝ)
    (hf : ∀ i j, f (Q.point j) - f (P.point i) ≤ d (P.point i) (Q.point j)) :
    (∑ j, Q.weight j * f (Q.point j)) - (∑ i, P.weight i * f (P.point i)) ≤
      transportCost d P Q π := by
  rw [← coupling_difference P Q π hπ (fun i => f (P.point i)) (fun j => f (Q.point j))]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hf i j) (hπ.1 i j)

/-- The essential joint inequality; the factor two uses both lower quadratic models. -/
theorem certificate_quadratic {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) :
    2 * G.dist (center G p B) b ^ 2 ≤ gap G p B +
      2 * G.dist (center G p B) b * transportCost G.dist P (blendLaw p B) π := by
  have hm := blend_minorant G p B b
  have hv := mean_variance G P hP b hb (center G p B)
  have ht := coupled_contrast G P (blendLaw p B) π hπ (center G p B) b
  dsimp [gap]
  linarith

-- Canonical replay: Radius.lean
open scoped BigOperators

theorem radius_nonneg {g w : ℝ} (hw : 0 ≤ w) : 0 ≤ certificateRadius g w := by
  unfold certificateRadius
  positivity

/-- The algebraic radius is the largest nonnegative root allowed by the joint inequality. -/
theorem quadratic_implies_radius {r g w : ℝ} (hg : 0 ≤ g)
    (h : 2 * r ^ 2 ≤ g + 2 * r * w) : r ≤ certificateRadius g w := by
  have hd : 0 ≤ w ^ 2 + 2 * g := by positivity
  have hs := Real.sq_sqrt hd
  have hn := Real.sqrt_nonneg (w ^ 2 + 2 * g)
  by_contra hnot
  have ht : Real.sqrt (w ^ 2 + 2 * g) < 2 * r - w := by
    dsimp [certificateRadius] at hnot
    linarith
  have hp : 0 < (2 * r - w - Real.sqrt (w ^ 2 + 2 * g)) *
      (2 * r - w + Real.sqrt (w ^ 2 + 2 * g)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem radius_quadratic {g w : ℝ} (hg : 0 ≤ g) :
    2 * certificateRadius g w ^ 2 = g + 2 * certificateRadius g w * w := by
  have hs := Real.sq_sqrt (show 0 ≤ w ^ 2 + 2 * g by positivity)
  unfold certificateRadius
  nlinarith

theorem radius_ge_transport {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    w ≤ certificateRadius g w := by
  have hs := Real.sq_sqrt (show 0 ≤ w ^ 2 + 2 * g by positivity)
  have hn := Real.sqrt_nonneg (w ^ 2 + 2 * g)
  unfold certificateRadius
  nlinarith

/-- A square-root-free exact predicate for a requested error tolerance. -/
theorem radius_le_iff {g w e : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ e ↔ w ≤ e ∧ g ≤ 2 * e * (e - w) := by
  constructor
  · intro h
    have he := le_trans (radius_ge_transport hg hw) h
    have hr := radius_nonneg (g := g) hw
    have hq := radius_quadratic (w := w) hg
    constructor
    · exact he
    · have hp : 0 ≤ (e - certificateRadius g w) * (e + certificateRadius g w - w) :=
        mul_nonneg (sub_nonneg.mpr h) (by linarith)
      nlinarith
  · rintro ⟨he, hbound⟩
    have hr := radius_nonneg (g := g) hw
    have hq := radius_quadratic (w := w) hg
    by_contra hnot
    have hp : 0 < (certificateRadius g w - e) * (certificateRadius g w + e - w) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

theorem radius_better_than_triangle {g w : ℝ} (hg : 0 ≤ g) (hw : 0 ≤ w) :
    certificateRadius g w ≤ w + Real.sqrt (g / 2) := by
  apply (radius_le_iff hg hw).2
  have hs := Real.sq_sqrt (show 0 ≤ g / 2 by positivity)
  have hn := Real.sqrt_nonneg (g / 2)
  constructor
  · linarith
  · have := mul_nonneg hw hn
    nlinarith

/-- Valid for every realized computation, hence at every data-dependent stopping time. -/
theorem certified_distance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius (gap G p B) W := by
  have hq := certificate_quadratic G P hP p B π hπ b hb
  have he := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (G.nonneg (center G p B) b))
  apply quadratic_implies_radius (gap_nonneg G p B)
  linarith

theorem certified_tolerance {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (W e : ℝ)
    (hW : transportCost G.dist P (blendLaw p B) π ≤ W)
    (he : W ≤ e) (hg : gap G p B ≤ 2 * e * (e - W)) :
    G.dist (center G p B) b ≤ e := by
  have hw := le_trans (transport_nonneg G P (blendLaw p B) π hπ) hW
  exact le_trans (certified_distance G P hP p B π hπ b hb W hW)
    ((radius_le_iff (gap_nonneg G p B) hw).2 ⟨he, hg⟩)

/-- Outward enclosures may replace exact gap and transport values. -/
theorem certified_enclosure {X I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (p : J → X) (B : Blend J)
    (π : I → J → ℝ) (hπ : IsCoupling P (blendLaw p B) π)
    (b : X) (hb : IsMean G.dist P b) (U W : ℝ)
    (hU : gap G p B ≤ U) (hW : transportCost G.dist P (blendLaw p B) π ≤ W) :
    G.dist (center G p B) b ≤ certificateRadius U W := by
  have hq := certificate_quadratic G P hP p B π hπ b hb
  have he := mul_le_mul_of_nonneg_left hW
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (G.nonneg (center G p B) b))
  apply quadratic_implies_radius (le_trans (gap_nonneg G p B) hU)
  linarith

-- Canonical replay: Sequential.lean
open scoped BigOperators

/-- The nth recursive object contains exactly n+1 sampled observations, with repetitions. -/
theorem sturm_weights {I : Type*} [DecidableEq I] (y : ℕ → I) (n : ℕ) (i : I) :
    ((n : ℝ) + 1) * coefficient (sturmBlend y n) i =
      ∑ k ∈ Finset.range (n + 1), (if y k = i then (1 : ℝ) else 0) := by
  induction n with
  | zero =>
    simp only [sturmBlend, coefficient, Nat.cast_zero, zero_add, one_mul,
      Finset.range_one, Finset.sum_singleton]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [sturmBlend, coefficient, reciprocalWeight, Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have halg (A B : ℝ) :
        (((n : ℝ) + 1) + 1) * ((1 - 1 / ((n : ℝ) + 2)) * A +
          (1 / ((n : ℝ) + 2)) * B) = ((n : ℝ) + 1) * A + B := by
      field_simp [hn]
      <;> ring
    rw [halg, ih]

/-- Normalized credits agree with the online scalar bookkeeping, without retaining the path. -/
theorem sturm_credit {X I : Type*} (G : Geometry X) (p : I → X) (y : ℕ → I) (n : ℕ) :
    ((n : ℝ) + 1) * credit G p (sturmBlend y n) = accumulatedCredit G p y n := by
  induction n with
  | zero => simp [sturmBlend, credit, accumulatedCredit]
  | succ n ih =>
    simp only [sturmBlend, credit, center, reciprocalWeight, accumulatedCredit,
      Nat.cast_add, Nat.cast_one]
    have hn : (n : ℝ) + 2 ≠ 0 := by positivity
    have halg (A D : ℝ) :
        (((n : ℝ) + 1) + 1) * ((1 - 1 / ((n : ℝ) + 2)) * A +
          (1 / ((n : ℝ) + 2)) * 0 +
          (1 / ((n : ℝ) + 2)) * (1 - 1 / ((n : ℝ) + 2)) * D) =
        ((n : ℝ) + 1) * A + (((n : ℝ) + 1) / ((n : ℝ) + 2)) * D := by
      field_simp [hn]
      <;> ring
    rw [halg, ih]

/-- The certificate specializes to the actual inductive-mean recursion for any finite path. -/
theorem sturm_certified_distance {X I : Type*} [Fintype I] [DecidableEq I]
    (G : Geometry X) (P : Law X I) (hP : IsLaw P) (y : ℕ → I) (n : ℕ)
    (π : I → I → ℝ) (hπ : IsCoupling P (blendLaw P.point (sturmBlend y n)) π)
    (b : X) (hb : IsMean G.dist P b) (W : ℝ)
    (hW : transportCost G.dist P (blendLaw P.point (sturmBlend y n)) π ≤ W) :
    G.dist (center G P.point (sturmBlend y n)) b ≤
      certificateRadius (gap G P.point (sturmBlend y n)) W := by
  exact certified_distance G P hP P.point (sturmBlend y n) π hπ b hb W hW

-- Canonical replay: Sharp.lean
open scoped BigOperators

theorem star_path_center (a c : ℝ) (hc : 0 < c) :
    starMix (starMix (.a, a) (.b, a) (1 / 2)) (.c, c) (1 / 3) = (.c, c / 3) := by
  have hzero : (1 - (1 / 2 : ℝ)) * a - (1 / 2 : ℝ) * a = 0 := by ring
  have hneg : ¬0 ≤ (1 - (1 / 3 : ℝ)) * 0 - (1 / 3 : ℝ) * c := by linarith
  have hinner : starMix (.a, a) (.b, a) (1 / 2) = (.a, 0) := by
    simp only [starMix, show Ray.a ≠ Ray.b by decide, ite_false, hzero, le_refl, ite_true]
  rw [hinner]
  simp only [starMix, show Ray.a ≠ Ray.c by decide, ite_false, hneg]
  congr 1
  ring

theorem star_path_credit (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ((1 / 2 : ℝ) * starDist (.a, a) (.b, a) ^ 2 +
        (2 / 3 : ℝ) * starDist starOrigin (.c, c) ^ 2) / 3 = starL a c := by
  simp [starDist, starOrigin, starL]
  <;> ring

/-- The target objective is minimized at the actual tripod origin, including the boundary ray. -/
theorem star_risk_increment (a c r : ℝ) (hc : c ≠ 0) :
    risk starDist (starP a c) (.a, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.b, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.c, r) - risk starDist (starP a c) starOrigin = r ^ 2 := by
  constructor
  · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
    <;> field_simp [hc]
    <;> ring
  · constructor
    · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
      <;> field_simp [hc]
      <;> ring
    · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
      <;> field_simp [hc]
      <;> ring

theorem star_population_minimum (a c : ℝ) (ha : 0 ≤ a) (hc : c ≠ 0)
    (z : StarPoint) (hz : 0 ≤ z.2) :
    risk starDist (starP a c) starOrigin ≤ risk starDist (starP a c) z := by
  rcases z with ⟨page, r⟩
  have h := star_risk_increment a c r hc
  have hprod : 0 ≤ a * r := mul_nonneg ha hz
  cases page <;> dsimp at * <;> nlinarith [sq_nonneg r]

theorem star_law (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsLaw (starP a c) ∧ IsLaw (starQ a c) := by
  have hn : 0 ≤ c - 2 * a := by linarith
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [starP] <;> positivity
    · simp [starP, Fin.sum_univ_succ]
      <;> field_simp [ne_of_gt hc]
      <;> ring
  · constructor
    · intro i
      fin_cases i <;> norm_num [starQ]
    · norm_num [starQ, Fin.sum_univ_succ]

theorem star_plan_coupling (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsCoupling (starP a c) (starQ a c) (starPlan a c) := by
  have hn : 0 ≤ c - 2 * a := by linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [starPlan] <;> positivity
  · constructor
    · intro i
      fin_cases i <;> norm_num [starPlan, starP, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [starPlan, starQ, Fin.sum_univ_succ]
      <;> field_simp [ne_of_gt hc]
      <;> ring

theorem star_transport_cost (a c : ℝ) (hc : c ≠ 0) :
    transportCost starDist (starP a c) (starQ a c) (starPlan a c) = (c - 2 * a) / 3 := by
  simp [transportCost, starPlan, starP, starQ, starNodes, starDist,
    starOrigin, Fin.sum_univ_succ]
  <;> field_simp [hc]
  <;> ring

theorem star_radial_lipschitz (x y : StarPoint) (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    y.2 - x.2 ≤ starDist x y := by
  by_cases h : x.1 = y.1
  · simp only [starDist, if_pos h]
    simpa only [abs_sub_comm] using (le_abs_self (y.2 - x.2))
  · simp only [starDist, if_neg h]
    linarith

theorem star_nodes_valid (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (i : Fin 4) :
    0 ≤ (starNodes a c i).2 := by
  fin_cases i <;> simp [starNodes, starOrigin] <;> assumption

/-- No other coupling has smaller cost: the radial coordinate is an explicit dual witness. -/
theorem star_transport_optimal (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (π : Fin 4 → Fin 4 → ℝ) (hπ : IsCoupling (starP a c) (starQ a c) π) :
    (c - 2 * a) / 3 ≤ transportCost starDist (starP a c) (starQ a c) π := by
  have h := coupling_potential_lower starDist (starP a c) (starQ a c) π hπ
    (fun z : StarPoint => z.2) (by
      intro i j
      exact star_radial_lipschitz _ _ (star_nodes_valid a c ha hc.le i)
        (star_nodes_valid a c ha hc.le j))
  convert h using 1
  simp [starP, starQ, starNodes, starOrigin, Fin.sum_univ_succ]
  <;> field_simp [ne_of_gt hc]
  <;> ring

theorem star_gap_value (a c : ℝ) :
    risk starDist (starQ a c) (.c, c / 3) - starL a c = 4 * a * c / 9 := by
  simp [risk, starQ, starNodes, starDist, starOrigin, starL, Fin.sum_univ_succ, sq_abs]
  <;> ring

theorem star_sharp_radius (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    certificateRadius (4 * a * c / 9) ((c - 2 * a) / 3) = c / 3 := by
  have he : ((c - 2 * a) / 3) ^ 2 + 2 * (4 * a * c / 9) = ((c + 2 * a) / 3) ^ 2 := by ring
  unfold certificateRadius
  rw [he, Real.sqrt_sq (show 0 ≤ (c + 2 * a) / 3 by positivity)]
  ring

theorem star_positive_path_mass (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < (starP a c).weight 0 * (starP a c).weight 1 * (starP a c).weight 2 := by
  norm_num [starP]
  positivity

/-- Every strictly positive gap and nonnegative transport value is attained by this family. -/
theorem all_pairs_attained (g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2 * a ≤ c ∧
      4 * a * c / 9 = g ∧ (c - 2 * a) / 3 = w ∧ c / 3 = certificateRadius g w := by
  let r := certificateRadius g w
  have hr : 0 ≤ r := radius_nonneg hw
  have hge : w ≤ r := radius_ge_transport hg.le hw
  have hq : 2 * r ^ 2 = g + 2 * r * w := radius_quadratic hg.le
  have hgt : w < r := by
    by_contra h
    have : r = w := le_antisymm (le_of_not_gt h) hge
    rw [this] at hq
    nlinarith
  refine ⟨3 * (r - w) / 2, 3 * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · nlinarith
  · ring
  · ring

/-- Boundary gap zero: the two-point law is sharp and its sampled atom has positive mass. -/
theorem line_risk_identity (w z : ℝ) :
    risk (fun x y : ℝ => |x - y|) (lineP w) z = z ^ 2 + w ^ 2 := by
  simp [risk, lineP, Fin.sum_univ_succ, sq_abs]
  <;> ring

theorem line_mean (w : ℝ) : IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 := by
  intro z
  rw [line_risk_identity, line_risk_identity]
  nlinarith [sq_nonneg z]

theorem line_plan (w : ℝ) : IsCoupling (lineP w) (lineQ w) (linePlan w) := by
  constructor
  · intro i j
    norm_num [linePlan]
  · constructor
    · intro i
      fin_cases i <;> norm_num [linePlan, lineP, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [linePlan, lineQ, Fin.sum_univ_succ]

theorem line_cost (w : ℝ) (hw : 0 ≤ w) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) (linePlan w) = w := by
  have hneg : -w - w ≤ 0 := by linarith
  simp [transportCost, lineP, lineQ, linePlan, Fin.sum_univ_succ, abs_of_nonpos hneg]
  <;> ring

theorem radius_zero_gap (w : ℝ) (hw : 0 ≤ w) : certificateRadius 0 w = w := by
  simp [certificateRadius, Real.sqrt_sq hw]
  <;> ring

/-- The positive-gap extremizer, including its actual objective, distance and optimal transport. -/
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
  rcases all_pairs_attained g w hg hw with ⟨a, c, ha, hc, hac, hgap, hcost, herr⟩
  have hlaw := star_law a c ha.le hc hac
  refine ⟨a, c, ha, hc, hac, hlaw.1, hlaw.2, ?_,
    star_plan_coupling a c ha.le hc hac, ?_, ?_, star_path_center a c hc, ?_, ?_,
    star_positive_path_mass a c ha hc⟩
  · intro z hz
    exact star_population_minimum a c ha.le (ne_of_gt hc) z hz
  · exact (star_transport_cost a c (ne_of_gt hc)).trans hcost
  · intro π hπ
    rw [← hcost]
    exact star_transport_optimal a c ha.le hc π hπ
  · exact (star_gap_value a c).trans hgap
  · simpa [starDist, starOrigin] using herr

theorem line_law (w : ℝ) : IsLaw (lineP w) ∧ IsLaw (lineQ w) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [lineP]
    · norm_num [lineP, Fin.sum_univ_succ]
  · constructor
    · intro i
      fin_cases i <;> norm_num [lineQ]
    · norm_num [lineQ, Fin.sum_univ_succ]

/-- A singleton empirical law forces the entire transport plan. -/
theorem line_all_coupling_cost (w : ℝ) (hw : 0 ≤ w)
    (π : Fin 2 → Fin 1 → ℝ) (hπ : IsCoupling (lineP w) (lineQ w) π) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w := by
  have hplan : π = linePlan w := by
    funext i j
    have hrow := hπ.2.1 i
    fin_cases j
    fin_cases i <;> simpa [lineP, linePlan, Fin.sum_univ_succ] using hrow
  rw [hplan]
  exact line_cost w hw

/-- The zero-gap boundary has an actual mean, unique optimal transport and a possible sample. -/
theorem zero_gap_sharp_example (w : ℝ) (hw : 0 ≤ w) :
    IsLaw (lineP w) ∧ IsLaw (lineQ w) ∧
    IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 ∧
    IsCoupling (lineP w) (lineQ w) (linePlan w) ∧
    (∀ π : Fin 2 → Fin 1 → ℝ, IsCoupling (lineP w) (lineQ w) π →
      transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w) ∧
    risk (fun x y : ℝ => |x - y|) (lineQ w) w - 0 = 0 ∧
    |w - 0| = certificateRadius 0 w ∧ 0 < (lineP w).weight 0 := by
  refine ⟨(line_law w).1, (line_law w).2, line_mean w, line_plan w,
    line_all_coupling_cost w hw, ?_, ?_, ?_⟩
  · simp [risk, lineQ, Fin.sum_univ_succ]
  · simp [radius_zero_gap w hw, abs_of_nonneg hw]
  · norm_num [lineP]

-- Canonical replay: Limits.lean
open Filter Topology

/-- The deterministic limiting calculation used after the cited finite-input laws of large numbers. -/
theorem radius_tendsto_zero {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (g n) (w n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => w n ^ 2 + 2 * g n) atTop (𝓝 0) := by
    simpa using (hw.pow 2).add (hg.const_mul 2)
  have hs := hd.sqrt
  simpa [certificateRadius] using (hw.add hs).div_const 2

theorem risk_credit_radius_tendsto_zero {f l w : ℕ → ℝ} {v : ℝ}
    (hf : Tendsto f atTop (𝓝 v)) (hl : Tendsto l atTop (𝓝 v))
    (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n => certificateRadius (f n - l n) (w n)) atTop (𝓝 0) := by
  exact radius_tendsto_zero (by simpa using hf.sub hl) hw

theorem eventual_tolerance {g w : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (e : ℝ) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, certificateRadius (g n) (w n) ≤ e := by
  have h := (radius_tendsto_zero hg hw).eventually (Iio_mem_nhds he)
  rcases Filter.eventually_atTop.1 h with ⟨N, hN⟩
  exact ⟨N, fun n hn => (hN n hn).le⟩

end CertifiedStopping
