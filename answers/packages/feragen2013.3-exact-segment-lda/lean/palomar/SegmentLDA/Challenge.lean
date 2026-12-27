import Mathlib

noncomputable section
namespace SegmentLDAChallenge
open scoped BigOperators

abbrev V3 := Fin 3 → ℝ

def dot3 (u v : V3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def clip (a b t : ℝ) : ℝ := min (max t a) b

def mean {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  (∑ i, x i) / Fintype.card ι

def scatter {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, (x i - mean x) ^ 2

def contrast {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : ℝ := mean x - mean y

def fisher {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  contrast x y ^ 2 / (scatter x + scatter y)

/-- Only positive-scatter values belong to the original real-ratio domain. -/
def StrictDomain {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : Prop := 0 < scatter x + scatter y

/-- An infinite-score certificate; this is not Lean's real division by zero. -/
def PerfectSeparation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  scatter x + scatter y = 0 ∧ contrast x y ≠ 0

def quadratic {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) : ℝ :=
  ∑ i, dot3 (rows i) w ^ 2

def derivative {ι : Type*} [Fintype ι] (rows : ι → V3) (w h : V3) : ℝ :=
  2 * ∑ i, dot3 (rows i) w * dot3 (rows i) h

def Cone {κ : Type*} (guards : κ → V3) (w : V3) : Prop :=
  ∀ k, 0 ≤ dot3 (guards k) w

/-- A KKT certificate stated as a linear-functional identity. Checking this
identity on the three coordinate basis vectors is equivalent. -/
structure Certificate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell : V3) (s : ℝ)
    (w : V3) (mu : κ → ℝ) (nu : ℝ) : Prop where
  feasible : Cone guards w
  normalized : dot3 ell w = s
  dual_nonneg : ∀ k, 0 ≤ mu k
  complementary : ∀ k, mu k * dot3 (guards k) w = 0
  stationary : ∀ h : V3, derivative rows w h =
    (∑ k, mu k * dot3 (guards k) h) + nu * dot3 ell h

structure Cell (al ah bl bh : ℝ) (w : V3) : Prop where
  scale_nonneg : 0 ≤ w 2
  lower_left : al * w 2 ≤ w 0
  upper_left : w 0 ≤ ah * w 2
  lower_right : bl * w 2 ≤ w 1
  upper_right : w 1 ≤ bh * w 2
  ordered : w 0 ≤ w 1

def scaled (t : ℝ) (w : V3) : V3 := fun j => t * w j

def leftRow : V3 := ![1, 0, 0]
def middleRow (t : ℝ) : V3 := ![0, 0, t]
def rightRow : V3 := ![0, 1, 0]
def endpointVector (a b : ℝ) : V3 := ![a, b, 1]

def rowMean {ι : Type*} [Fintype ι] (rows : ι → V3) : V3 :=
  fun j => mean (fun i => rows i j)

def residualRows {ι : Type*} [Fintype ι] (rows : ι → V3) : ι → V3 :=
  fun i j => rows i j - rowMean rows j

def combinedRows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) : Sum ι κ → V3 :=
  Sum.elim (residualRows a) (residualRows b)

def differenceRow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) : V3 :=
  fun k => rowMean a k - rowMean b k

inductive Role where
  | left | middle | right
  deriving DecidableEq, Fintype

def roleOf (a b t : ℝ) : Role :=
  if t ≤ a then .left else if b ≤ t then .right else .middle

def roleRow (t : ℝ) : Role → V3
  | .left => leftRow
  | .middle => middleRow t
  | .right => rightRow

def Compatible (a b t : ℝ) : Role → Prop
  | .left => t ≤ a
  | .middle => a ≤ t ∧ t ≤ b
  | .right => b ≤ t

def starDistance (ray ray' : ℕ) (r r' : ℝ) : ℝ :=
  if ray = ray' then |r - r'| else r + r'

/-- The polynomial path formula is minimized over all its chain witnesses. -/
def DistanceGraph {X : Type*} (path : X → X → ℝ → Prop)
    (a b : X) (r : ℝ) : Prop :=
  path a b r ∧ ∀ s, path a b s → r ≤ s

def OnMetricSegment {X : Type*} (d : X → X → ℝ) (a b z : X) : Prop :=
  d a z + d z b = d a b

def MetricProjection {X : Type*} (d : X → X → ℝ) (a b x z : X) : Prop :=
  OnMetricSegment d a b z ∧
    ∀ w, OnMetricSegment d a b w → d x z ≤ d x w

/-- The actual distance/minimum formula used by the global compiler. -/
def ProjectionGraph {X : Type*} (path : X → X → ℝ → Prop)
    (a b x z : X) : Prop :=
  ∃ L t u r : ℝ,
    DistanceGraph path a b L ∧ DistanceGraph path a z t ∧
    DistanceGraph path z b u ∧ DistanceGraph path x z r ∧ t + u = L ∧
    ¬ ∃ (w : X) (e f h : ℝ), DistanceGraph path a w e ∧
      DistanceGraph path w b f ∧ DistanceGraph path x w h ∧
      e + f = L ∧ h < r

/-- First-order characterization of a finite supremum, including nonattainment. -/
def SupremumFormula (S : ℝ → Prop) (u : ℝ) : Prop :=
  (∀ r, S r → r ≤ u) ∧
    ∀ ε, 0 < ε → ∃ r, S r ∧ u - ε < r

def EmptyScore (S : ℝ → Prop) : Prop := ∀ r, ¬ S r
def UnboundedScore (S : ℝ → Prop) : Prop := ∀ b, ∃ r, S r ∧ b < r
def AttainedScore (S : ℝ → Prop) : Prop := ∃ u, SupremumFormula S u ∧ S u
def UnattainedScore (S : ℝ → Prop) : Prop := ∃ u, SupremumFormula S u ∧ ¬ S u

theorem clip_left (a b t : ℝ) (hab : a ≤ b) (ht : t ≤ a) :
    clip a b t = a := by
  sorry

theorem clip_middle (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    clip a b t = t := by
  sorry

theorem clip_right (a b t : ℝ) (hab : a ≤ b) (ht : b ≤ t) :
    clip a b t = b := by
  sorry

theorem clip_degenerate (a t : ℝ) : clip a a t = a := by
  sorry

theorem quadratic_nonneg {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    0 ≤ quadratic rows w := by
  sorry

theorem quadratic_scaled {ι : Type*} [Fintype ι]
    (rows : ι → V3) (w : V3) (t : ℝ) :
    quadratic rows (scaled t w) = t ^ 2 * quadratic rows w := by
  sorry

theorem cone_scaled {κ : Type*} (guards : κ → V3) (w : V3)
    (t : ℝ) (ht : 0 ≤ t) (hw : Cone guards w) : Cone guards (scaled t w) := by
  sorry

theorem quadratic_expansion {ι : Type*} [Fintype ι]
    (rows : ι → V3) (x y : V3) :
    quadratic rows y = quadratic rows x +
      quadratic rows (fun j => y j - x j) +
      derivative rows x (fun j => y j - x j) := by
  sorry

theorem scatter_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ scatter x := by
  sorry

theorem mean_rows {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    mean (fun i => dot3 (rows i) w) = dot3 (rowMean rows) w := by
  sorry

theorem scatter_rows {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    scatter (fun i => dot3 (rows i) w) = quadratic (residualRows rows) w := by
  sorry

theorem contrast_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) (w : V3) :
    contrast (fun i => dot3 (a i) w) (fun j => dot3 (b j) w) =
      dot3 (fun k => rowMean a k - rowMean b k) w := by
  sorry

theorem left_row_exact (a b t : ℝ) (hab : a ≤ b) (ht : t ≤ a) :
    clip a b t = dot3 leftRow (endpointVector a b) := by
  sorry

theorem middle_row_exact (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    clip a b t = dot3 (middleRow t) (endpointVector a b) := by
  sorry

theorem right_row_exact (a b t : ℝ) (hab : a ≤ b) (ht : b ≤ t) :
    clip a b t = dot3 rightRow (endpointVector a b) := by
  sorry

theorem gate_coordinate (du dv length t height : ℝ)
    (hu : du = t + height) (hv : dv = length - t + height) :
    t = (du + length - dv) / 2 := by
  sorry

theorem stationarity_of_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell x : V3)
    (mu : κ → ℝ) (nu : ℝ)
    (hs : ∀ j, 2 * (∑ i, dot3 (rows i) x * rows i j) =
      (∑ k, mu k * guards k j) + nu * ell j) (h : V3) :
    derivative rows x h = (∑ k, mu k * dot3 (guards k) h) + nu * dot3 ell h := by
  sorry

theorem certificate_minimizes {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell : V3) (s : ℝ)
    (x : V3) (mu : κ → ℝ) (nu : ℝ)
    (cert : Certificate rows guards ell s x mu nu)
    (y : V3) (hy : Cone guards y) (hn : dot3 ell y = s) :
    quadratic rows x ≤ quadratic rows y := by
  sorry

theorem cell_scale_positive (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) : 0 < w 2 := by
  sorry

theorem recover_cell (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) :
    al ≤ w 0 / w 2 ∧ w 0 / w 2 ≤ ah ∧
    bl ≤ w 1 / w 2 ∧ w 1 / w 2 ≤ bh ∧ w 0 / w 2 ≤ w 1 / w 2 := by
  sorry

theorem normalized_ratio_bound (C D q t : ℝ) (hD : 0 < D)
    (hnorm : (t * C) ^ 2 = 1) (hmin : q ≤ t ^ 2 * D) (hq : 0 < q) :
    C ^ 2 / D ≤ 1 / q := by
  sorry

theorem perfect_separation_of_normalized_zero (C D t : ℝ)
    (hnorm : (t * C) ^ 2 = 1) (hq : t ^ 2 * D = 0) : D = 0 ∧ C ≠ 0 := by
  sorry

theorem residual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (k : ι) (hsum : ∑ i, r i = 0) :
    (Fintype.card ι : ℝ) * r k ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * ∑ i, r i ^ 2 := by
  sorry

theorem centered_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (x i - mean x) = 0 := by
  sorry

theorem witness_scatter_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℝ) (k : ι) (c : ℝ) (hc : mean x ≤ c) (hk : c ≤ x k) :
    (c - mean x) ^ 2 ≤
      (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) * scatter x := by
  sorry

theorem combine_scatter_bounds (r s u v A B : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 ≤ r * A) (hv : v ^ 2 ≤ s * B) :
    (u + v) ^ 2 ≤ (r + s) * (A + B) := by
  sorry

theorem overlap_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i : ι) (j : κ) (c : ℝ)
    (hx : mean x ≤ c) (hy : c ≤ mean y) (hi : c ≤ x i) (hj : y j ≤ c)
    (hD : StrictDomain x y) :
    fisher x y ≤ 2 - 1 / Fintype.card ι - 1 / Fintype.card κ := by
  sorry

theorem overlap_bound_lt_two (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    2 - 1 / m - 1 / n < 2 := by
  sorry

theorem sharp_moment_identity (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsize : 1 < m ∨ 1 < n) :
    ((1 / m - (2 - 1 / n)) ^ 2) /
      ((1 - 1 / m) + (1 - 1 / n)) = 2 - 1 / m - 1 / n := by
  sorry

theorem scatter_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) : scatter x = 0 ↔ ∀ i, x i = mean x := by
  sorry

theorem perfect_iff_constants {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    PerfectSeparation x y ↔ ∃ a b : ℝ, a ≠ b ∧ (∀ i, x i = a) ∧ (∀ j, y j = b) := by
  sorry

theorem separating_cut {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ) (hab : a < b)
    (hx : ∀ i, x i ≤ a) (hy : ∀ j, b ≤ y j) :
    PerfectSeparation (fun i => clip a b (x i)) (fun j => clip a b (y j)) := by
  sorry

theorem overlap_forbids_perfect {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i₀ i₁ : ι) (j₀ j₁ : κ) (c : ℝ)
    (hx₀ : x i₀ ≤ c) (hx₁ : c ≤ x i₁) (hy₀ : y j₀ ≤ c) (hy₁ : c ≤ y j₁) :
    ¬ PerfectSeparation x y := by
  sorry

theorem regime_coverage (a b t : ℝ) : Compatible a b t (roleOf a b t) := by
  sorry

theorem regime_exact (a b t : ℝ) (hab : a ≤ b) (r : Role)
    (hr : Compatible a b t r) :
    clip a b t = dot3 (roleRow t r) (endpointVector a b) := by
  sorry

theorem combined_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) (w : V3) :
    quadratic (combinedRows a b) w =
      scatter (fun i => dot3 (a i) w) + scatter (fun j => dot3 (b j) w) := by
  sorry

theorem clipped_sample_certificate {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (rx : ι → Role) (ry : κ → Role)
    (hx : ∀ i, Compatible a b (x i) (rx i))
    (hy : ∀ j, Compatible a b (y j) (ry j))
    (guards : γ → V3) (t s : ℝ) (opt : V3) (mu : γ → ℝ) (nu : ℝ)
    (ht : 0 ≤ t)
    (hfeas : Cone guards (endpointVector a b))
    (hnorm : dot3 (differenceRow (fun i => roleRow (x i) (rx i))
        (fun j => roleRow (y j) (ry j))) (scaled t (endpointVector a b)) = s)
    (hs : s ^ 2 = 1)
    (cert : Certificate
      (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j)))
      guards (differenceRow (fun i => roleRow (x i) (rx i))
        (fun j => roleRow (y j) (ry j))) s opt mu nu)
    (hq : 0 < quadratic
      (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j))) opt)
    (hD : StrictDomain (fun i => clip a b (x i)) (fun j => clip a b (y j))) :
    fisher (fun i => clip a b (x i)) (fun j => clip a b (y j)) ≤
      1 / quadratic
        (combinedRows (fun i => roleRow (x i) (rx i)) (fun j => roleRow (y j) (ry j))) opt := by
  sorry

theorem fixture_moments :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let X := fun i => clip (23/3) 9 (A i)
    let Y := fun i => clip (23/3) 9 (B i)
    mean X = 74/9 ∧ mean Y = 70/9 ∧
      contrast X Y ^ 2 = 16/81 ∧ scatter X + scatter Y = 28/27 ∧
      fisher X Y = 4/21 := by
  sorry

theorem fixture_observed_endpoints :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let points : Fin 5 → ℝ := ![2,4,5,8,9]
    ∀ i j : Fin 5, i < j →
      fisher (fun k => clip (points i) (points j) (A k))
        (fun k => clip (points i) (points j) (B k)) ≤ 1/6 := by
  sorry

theorem finite_cover_certificate {ι κ η γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype η] [Fintype γ]
    (x : ι → ℝ) (y : κ → ℝ) (L U K : ℝ) (hK : 0 ≤ K)
    (rolesA : η → ι → Role) (rolesB : η → κ → Role)
    (guards : η → γ → V3)
    (cover : ∀ a b : ℝ, L ≤ a → b ≤ U → a ≤ b →
      ∃ r : η, Cone (guards r) (endpointVector a b) ∧
        (∀ i, Compatible a b (x i) (rolesA r i)) ∧
        (∀ j, Compatible a b (y j) (rolesB r j)))
    (certificates : ∀ (r : η) (s : ℝ), s ^ 2 = 1 →
      (∀ w : V3, Cone (guards r) w →
        dot3 (differenceRow (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) w ≠ s) ∨
      ∃ (opt : V3) (mu : γ → ℝ) (nu : ℝ),
        Certificate
          (combinedRows (fun i => roleRow (x i) (rolesA r i))
            (fun j => roleRow (y j) (rolesB r j)))
          (guards r) (differenceRow (fun i => roleRow (x i) (rolesA r i))
            (fun j => roleRow (y j) (rolesB r j))) s opt mu nu ∧
        0 < quadratic (combinedRows (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) opt ∧
        1 / quadratic (combinedRows (fun i => roleRow (x i) (rolesA r i))
          (fun j => roleRow (y j) (rolesB r j))) opt ≤ K)
    (a b : ℝ) (ha : L ≤ a) (hb : b ≤ U) (hab : a ≤ b)
    (hD : StrictDomain (fun i => clip a b (x i)) (fun j => clip a b (y j))) :
    fisher (fun i => clip a b (x i)) (fun j => clip a b (y j)) ≤ K := by
  sorry

theorem selector_binary (s : ℝ) : s * (s - 1) = 0 ↔ s = 0 ∨ s = 1 := by
  sorry

theorem selector_exists {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hb : ∀ i, s i * (s i - 1) = 0) (hs : ∑ i, s i = 1) :
    ∃ i, s i = 1 := by
  sorry

theorem chain_length_lower_bound {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n : ℕ) (lengths : ℕ → ℝ)
    (hnonneg : ∀ i < n, 0 ≤ lengths i)
    (hsquare : ∀ i < n, lengths i ^ 2 = dist (p i) (p (i+1)) ^ 2) :
    dist (p 0) (p n) ≤ ∑ i ∈ Finset.range n, lengths i := by
  sorry

theorem distance_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b : X) (r : ℝ) :
    DistanceGraph path a b r ↔ r = d a b := by
  sorry

theorem projection_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b x z : X) :
    ProjectionGraph path a b x z ↔ MetricProjection d a b x z := by
  sorry

theorem strict_ratio_equation (N D r : ℝ) (hD : 0 < D) :
    r * D = N ↔ r = N / D := by
  sorry

theorem projection_restriction {X : Type*} (d : X → X → ℝ)
    (S T : Set X) (x z : X) (hST : S ⊆ T) (hz : z ∈ S)
    (hmin : ∀ w ∈ T, d x z ≤ d x w) :
    z ∈ S ∧ ∀ w ∈ S, d x z ≤ d x w := by
  sorry

theorem projected_sample_radius {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (o : X) (sample projected : ι → X) (R C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ i, dist o (sample i) ≤ R)
    (hloss : (∑ i, dist (sample i) (projected i) ^ 2) ≤ C ^ 2) :
    ∀ i, dist o (projected i) ≤ R + C := by
  sorry

theorem compact_reduction_minimizer {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (baseline : X) (hbase : baseline ∈ K)
    (trim : ∀ x, f x ≤ f baseline → ∃ y ∈ K, f y = f x) :
    ∃ z ∈ K, ∀ x, f z ≤ f x := by
  sorry

theorem supremum_formula_iff (S : ℝ → Prop) (u : ℝ) :
    SupremumFormula S u ↔ IsLUB {r | S r} u := by
  sorry

theorem score_outcomes_exhaustive (S : ℝ → Prop) :
    EmptyScore S ∨ UnboundedScore S ∨ AttainedScore S ∨ UnattainedScore S := by
  sorry

theorem supremum_unique (S : ℝ → Prop) (u v : ℝ)
    (hu : SupremumFormula S u) (hv : SupremumFormula S v) : u = v := by
  sorry

theorem attained_unattained_disjoint (S : ℝ → Prop)
    (ha : AttainedScore S) : ¬ UnattainedScore S := by
  sorry

theorem finite_unbounded_disjoint (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ UnboundedScore S := by
  sorry

theorem finite_nonempty (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ EmptyScore S := by
  sorry

theorem weighted_scatter_expansion {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (m : ℝ) :
    (∑ i, w i * (f i - m)^2) =
      (∑ i, w i * f i^2) - 2*m*(∑ i, w i*f i) + m^2*(∑ i, w i) := by
  sorry

theorem balanced_scatter_decomposition {ι : Type*} [Fintype ι]
    (a b f : ι → ℝ) (N mA mB : ℝ)
    (ha : ∑ i, a i = N) (hb : ∑ i, b i = N)
    (haF : ∑ i, a i*f i = N*mA) (hbF : ∑ i, b i*f i = N*mB) :
    (∑ i, (a i+b i)*(f i-(mA+mB)/2)^2) =
      (∑ i, a i*(f i-mA)^2) + (∑ i, b i*(f i-mB)^2) +
        (N/2)*(mA-mB)^2 := by
  sorry

theorem regression_energy_identity {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (t : ℝ) :
    (∑ i, (g i-t*s i)^2) =
      (∑ i, g i^2) - 2*t*(∑ i, s i*g i) + t^2*(∑ i, s i^2) := by
  sorry

theorem regression_equality_rigid {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (R : ℝ) (hR : 0 < R)
    (hs : ∑ i, s i^2 = R)
    (heq : (∑ i, s i*g i)^2 = R*(∑ i, g i^2)) :
    ∀ i, g i = ((∑ j, s j*g j)/R)*s i := by
  sorry

theorem pooled_fisher_bound (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hcs : 135*d*C^2 ≤ T) (hpool : T = D+30*d*C^2) :
    C^2/D ≤ 1/(105*d) := by
  sorry

theorem pooled_fisher_equality (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hpool : T = D+30*d*C^2) (heq : C^2/D = 1/(105*d)) :
    T = 135*d*C^2 ∧ C ≠ 0 := by
  sorry

theorem radius_fisher_bound {ι : Type*} [Fintype ι]
    (r f : ι → ℝ) (d mA mB : ℝ) (hd : 0 < d)
    (ha : ∑ i, r i = 60*d) (hb : ∑ i, (6-r i) = 60*d)
    (hcenter : ∑ i, (r i-3) = 0) (hsquare : ∑ i, (r i-3)^2 = 40*d)
    (haF : ∑ i, r i*f i = (60*d)*mA)
    (hbF : ∑ i, (6-r i)*f i = (60*d)*mB)
    (hD : 0 < (∑ i, r i*(f i-mA)^2) + (∑ i, (6-r i)*(f i-mB)^2)) :
    (mA-mB)^2 / ((∑ i, r i*(f i-mA)^2) +
      (∑ i, (6-r i)*(f i-mB)^2)) ≤ 1/(105*d) := by
  sorry

theorem fixture_radius_moments (d : ℕ) :
    (∑ i : Fin 5 × Fin (4*d), ((i.1.val : ℝ)+1)) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (6-((i.1.val : ℝ)+1))) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)) = 0 ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)^2) = 40*(d:ℝ) := by
  sorry

theorem escaping_projection_parameter (r z ε : ℝ)
    (hr : 1 ≤ r) (hr5 : r ≤ 5) (hz : -1 ≤ z) (hz1 : z ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    0 < (r+ε*z)/(1+ε^2) ∧ (r+ε*z)/(1+ε^2) < 6/(1+ε^2) ∧
      4 < 10-6/(1+ε^2) := by
  sorry

theorem escaping_score_identity (d ε : ℝ) (hd : 0 < d) :
    ((4/3:ℝ)^2) / (560*d/3+120*ε^2) = 16/(1680*d+1080*ε^2) := by
  sorry

theorem escaping_score_gap (d ε : ℝ) (hd : 0 < d) :
    1/(105*d)-16/(1680*d+1080*ε^2) =
      (1080*ε^2)/((105*d)*(1680*d+1080*ε^2)) := by
  sorry

theorem escaping_score_tendsto (d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun ε : ℝ => 16/(1680*d+1080*ε^2))
      (nhds 0) (nhds (1/(105*d))) := by
  sorry

theorem opposite_noise_forces_zero_velocity (v a c : ℝ)
    (hplus : 2*(a-v)+c = 0) (hminus : 2*(a+v)+c = 0) : v = 0 := by
  sorry

end SegmentLDAChallenge
