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

open scoped BigOperators

 theorem clip_left (a b t : ℝ) (hab : a ≤ b) (ht : t ≤ a) :
    clip a b t = a := by
  simp [clip, max_eq_right ht, min_eq_left hab]

 theorem clip_middle (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    clip a b t = t := by
  simp [clip, max_eq_left hat, min_eq_left htb]

 theorem clip_right (a b t : ℝ) (hab : a ≤ b) (ht : b ≤ t) :
    clip a b t = b := by
  simp [clip, max_eq_left (hab.trans ht), min_eq_right ht]

 theorem clip_degenerate (a t : ℝ) : clip a a t = a := by
  exact min_eq_right (le_max_right t a)

 theorem dot3_scaled (u w : V3) (t : ℝ) :
    dot3 u (scaled t w) = t * dot3 u w := by
  simp only [dot3, scaled]
  ring

 theorem dot3_sub (u x y : V3) :
    dot3 u (fun j => y j - x j) = dot3 u y - dot3 u x := by
  simp only [dot3]
  ring

 theorem quadratic_nonneg {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    0 ≤ quadratic rows w := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

 theorem quadratic_scaled {ι : Type*} [Fintype ι]
    (rows : ι → V3) (w : V3) (t : ℝ) :
    quadratic rows (scaled t w) = t ^ 2 * quadratic rows w := by
  simp only [quadratic, dot3_scaled, mul_pow, Finset.mul_sum]

 theorem cone_scaled {κ : Type*} (guards : κ → V3) (w : V3)
    (t : ℝ) (ht : 0 ≤ t) (hw : Cone guards w) : Cone guards (scaled t w) := by
  intro k
  rw [dot3_scaled]
  exact mul_nonneg ht (hw k)

 theorem quadratic_expansion {ι : Type*} [Fintype ι]
    (rows : ι → V3) (x y : V3) :
    quadratic rows y = quadratic rows x +
      quadratic rows (fun j => y j - x j) +
      derivative rows x (fun j => y j - x j) := by
  calc
    quadratic rows y = ∑ i, (dot3 (rows i) x ^ 2 +
        dot3 (rows i) (fun j => y j - x j) ^ 2 +
        2 * (dot3 (rows i) x * dot3 (rows i) (fun j => y j - x j))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [dot3_sub]
      ring
    _ = _ := by
      simp only [quadratic, derivative, Finset.sum_add_distrib, Finset.mul_sum]

 theorem mean_scaled {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) :
    mean (fun i => t * x i) = t * mean x := by
  simp only [mean, ← Finset.mul_sum]
  ring

 theorem scatter_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ scatter x := by
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

 theorem scatter_scaled {ι : Type*} [Fintype ι] (x : ι → ℝ) (t : ℝ) :
    scatter (fun i => t * x i) = t ^ 2 * scatter x := by
  simp only [scatter, mean_scaled, ← mul_sub, mul_pow, Finset.mul_sum]

 theorem mean_rows {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    mean (fun i => dot3 (rows i) w) = dot3 (rowMean rows) w := by
  simp only [mean, dot3, rowMean, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

 theorem scatter_rows {ι : Type*} [Fintype ι] (rows : ι → V3) (w : V3) :
    scatter (fun i => dot3 (rows i) w) = quadratic (residualRows rows) w := by
  unfold scatter quadratic
  rw [mean_rows]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [dot3, residualRows]
  ring

 theorem contrast_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) (w : V3) :
    contrast (fun i => dot3 (a i) w) (fun j => dot3 (b j) w) =
      dot3 (fun k => rowMean a k - rowMean b k) w := by
  unfold contrast
  rw [mean_rows, mean_rows]
  simp only [dot3]
  ring

 theorem left_row_exact (a b t : ℝ) (hab : a ≤ b) (ht : t ≤ a) :
    clip a b t = dot3 leftRow (endpointVector a b) := by
  rw [clip_left a b t hab ht]
  simp [dot3, leftRow, endpointVector]

 theorem middle_row_exact (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    clip a b t = dot3 (middleRow t) (endpointVector a b) := by
  rw [clip_middle a b t hat htb]
  simp [dot3, middleRow, endpointVector]

 theorem right_row_exact (a b t : ℝ) (hab : a ≤ b) (ht : b ≤ t) :
    clip a b t = dot3 rightRow (endpointVector a b) := by
  rw [clip_right a b t hab ht]
  simp [dot3, rightRow, endpointVector]

/-- Tripod distances determine a path projection coordinate. -/
 theorem gate_coordinate (du dv length t height : ℝ)
    (hu : du = t + height) (hv : dv = length - t + height) :
    t = (du + length - dv) / 2 := by
  linarith

open scoped BigOperators

 theorem linear_split {ι : Type*} [Fintype ι]
    (rows : ι → V3) (coeff : ι → ℝ) (w : V3) :
    (∑ i, coeff i * dot3 (rows i) w) =
      (∑ i, coeff i * rows i 0) * w 0 +
      (∑ i, coeff i * rows i 1) * w 1 +
      (∑ i, coeff i * rows i 2) * w 2 := by
  simp only [dot3, mul_add, ← mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul] <;> ring

 theorem stationarity_of_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell x : V3)
    (mu : κ → ℝ) (nu : ℝ)
    (hs : ∀ j, 2 * (∑ i, dot3 (rows i) x * rows i j) =
      (∑ k, mu k * guards k j) + nu * ell j) (h : V3) :
    derivative rows x h = (∑ k, mu k * dot3 (guards k) h) + nu * dot3 ell h := by
  unfold derivative
  rw [linear_split rows (fun i => dot3 (rows i) x) h, linear_split guards mu h]
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  simp only [dot3] at hs0 hs1 hs2 ⊢
  linear_combination h 0 * hs0 + h 1 * hs1 + h 2 * hs2

 theorem certificate_minimizes {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : ι → V3) (guards : κ → V3) (ell : V3) (s : ℝ)
    (x : V3) (mu : κ → ℝ) (nu : ℝ)
    (cert : Certificate rows guards ell s x mu nu)
    (y : V3) (hy : Cone guards y) (hn : dot3 ell y = s) :
    quadratic rows x ≤ quadratic rows y := by
  have hsum : 0 ≤ ∑ k, mu k * dot3 (guards k) (fun j => y j - x j) := by
    apply Finset.sum_nonneg
    intro k _
    rw [dot3_sub]
    have h1 := mul_nonneg (cert.dual_nonneg k) (hy k)
    have h2 := cert.complementary k
    nlinarith
  have heq : dot3 ell (fun j => y j - x j) = 0 := by
    rw [dot3_sub, hn, cert.normalized]
    ring
  have hd : 0 ≤ derivative rows x (fun j => y j - x j) := by
    rw [cert.stationary, heq, mul_zero, add_zero]
    exact hsum
  have hq := quadratic_nonneg rows (fun j => y j - x j)
  have hexp := quadratic_expansion rows x y
  linarith

 theorem cell_scale_positive (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) : 0 < w 2 := by
  have hne : w 2 ≠ 0 := by
    intro hz
    have h0 : w 0 = 0 := by
      have h1 := hc.lower_left
      have h2 := hc.upper_left
      rw [hz] at h1 h2
      nlinarith
    have h1 : w 1 = 0 := by
      have h2 := hc.lower_right
      have h3 := hc.upper_right
      rw [hz] at h2 h3
      nlinarith
    apply hn
    simp [dot3, h0, h1, hz]
  exact lt_of_le_of_ne hc.scale_nonneg (Ne.symm hne)

 theorem recover_cell (al ah bl bh : ℝ) (w ell : V3)
    (hc : Cell al ah bl bh w) (hn : dot3 ell w ≠ 0) :
    al ≤ w 0 / w 2 ∧ w 0 / w 2 ≤ ah ∧
    bl ≤ w 1 / w 2 ∧ w 1 / w 2 ≤ bh ∧ w 0 / w 2 ≤ w 1 / w 2 := by
  have hz := cell_scale_positive al ah bl bh w ell hc hn
  refine ⟨(le_div_iff₀ hz).2 hc.lower_left, (div_le_iff₀ hz).2 hc.upper_left,
    (le_div_iff₀ hz).2 hc.lower_right, (div_le_iff₀ hz).2 hc.upper_right, ?_⟩
  exact (div_le_div_iff_of_pos_right hz).2 hc.ordered

/-- The normalized quadratic minimum is a uniform Fisher upper bound.
The statement uses the original positive-scatter ratio domain. -/
 theorem normalized_ratio_bound (C D q t : ℝ) (hD : 0 < D)
    (hnorm : (t * C) ^ 2 = 1) (hmin : q ≤ t ^ 2 * D) (hq : 0 < q) :
    C ^ 2 / D ≤ 1 / q := by
  have hc : C ^ 2 * t ^ 2 = 1 := by nlinarith [hnorm]
  have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg C)
  have hbound : q * C ^ 2 ≤ D := by
    calc
      q * C ^ 2 ≤ (t ^ 2 * D) * C ^ 2 := hmul
      _ = (C ^ 2 * t ^ 2) * D := by ring
      _ = D := by rw [hc, one_mul]
  apply (div_le_div_iff₀ hD hq).2
  nlinarith

 theorem positive_normalization (C : ℝ) (hC : 0 < C) : (1 / C) * C = 1 := by
  field_simp [ne_of_gt hC]

 theorem negative_normalization (C : ℝ) (hC : C < 0) : (1 / (-C)) * C = -1 := by
  have hne : C ≠ 0 := ne_of_lt hC
  field_simp [hne]

 theorem perfect_separation_of_normalized_zero (C D t : ℝ)
    (hnorm : (t * C) ^ 2 = 1) (hq : t ^ 2 * D = 0) : D = 0 ∧ C ≠ 0 := by
  have ht : t ≠ 0 := by intro h; simp [h] at hnorm
  have hC : C ≠ 0 := by intro h; simp [h] at hnorm
  exact ⟨(mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ ht), hC⟩

/-- A strict improvement on every observed-endpoint fit in the six-observation
fixture is separated from the general optimization theorem. -/
 theorem interior_endpoint_improvement : (1 : ℝ) / 6 < 4 / 21 := by norm_num

open scoped BigOperators

/-- An empirical residual cannot exceed the sharp finite-sample variance bound. -/
 theorem residual_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (k : ι) (hsum : ∑ i, r i = 0) :
    (Fintype.card ι : ℝ) * r k ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * ∑ i, r i ^ 2 := by
  let e : Finset ι := Finset.univ.erase k
  have hs : (∑ i ∈ e, r i) + r k = 0 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    exact hsum
  have hq : (∑ i ∈ e, r i ^ 2) + r k ^ 2 = ∑ i, r i ^ 2 := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ k)
  have hc : (e.card : ℝ) + 1 = Fintype.card ι := by
    have hn := Finset.card_erase_add_one (s := Finset.univ) (Finset.mem_univ k)
    exact_mod_cast hn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq e (fun _ : ι => (1 : ℝ)) r
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [← hc, ← hq]
  rw [show (∑ i ∈ e, r i) = -r k by linarith, neg_sq] at hcs
  nlinarith

 theorem centered_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (x i - mean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold mean
  field_simp [hn] <;> ring

 theorem witness_scatter_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (x : ι → ℝ) (k : ι) (c : ℝ) (hc : mean x ≤ c) (hk : c ≤ x k) :
    (c - mean x) ^ 2 ≤
      (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) * scatter x := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := residual_bound (fun i => x i - mean x) k (centered_sum x)
  have hs : (c - mean x) ^ 2 ≤ (x k - mean x) ^ 2 := by nlinarith
  have hb : (Fintype.card ι : ℝ) * (c - mean x) ^ 2 ≤
      ((Fintype.card ι : ℝ) - 1) * scatter x := by
    have hscaled := mul_le_mul_of_nonneg_left hs hn.le
    dsimp [scatter] at *
    nlinarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn).2
  convert hb using 1 <;> ring

/-- Weighted two-term Cauchy--Schwarz, including zero weights. -/
 theorem combine_scatter_bounds (r s u v A B : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : u ^ 2 ≤ r * A) (hv : v ^ 2 ≤ s * B) :
    (u + v) ^ 2 ≤ (r + s) * (A + B) := by
  rcases eq_or_lt_of_le hr with hr0 | hrp
  · have hu0 : u = 0 := by nlinarith [sq_nonneg u]
    subst u
    nlinarith [mul_nonneg hs hA]
  rcases eq_or_lt_of_le hs with hs0 | hsp
  · have hv0 : v = 0 := by nlinarith [sq_nonneg v]
    subst v
    nlinarith [mul_nonneg hr hB]
  have h1 := mul_le_mul_of_nonneg_left hu (show 0 ≤ s * (r + s) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ r * (r + s) by positivity)
  have hsq := sq_nonneg (s * u - r * v)
  have hmul : r * s * (u + v) ^ 2 ≤ r * s * ((r + s) * (A + B)) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ (mul_pos hrp hsp)).mp hmul

/-- Actual empirical scores with an overlap witness satisfy the sharp bound.
A real-tree hull intersection supplies such a witness after any projection. -/
 theorem overlap_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i : ι) (j : κ) (c : ℝ)
    (hx : mean x ≤ c) (hy : c ≤ mean y) (hi : c ≤ x i) (hj : y j ≤ c)
    (hD : StrictDomain x y) :
    fisher x y ≤ 2 - 1 / Fintype.card ι - 1 / Fintype.card κ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  let r : ℝ := ((Fintype.card ι : ℝ) - 1) / Fintype.card ι
  let s : ℝ := ((Fintype.card κ : ℝ) - 1) / Fintype.card κ
  have hr : 0 ≤ r := by
    have h : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card ι))
    exact div_nonneg (sub_nonneg.mpr h) hn.le
  have hs : 0 ≤ s := by
    have h : (1 : ℝ) ≤ Fintype.card κ := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card κ))
    exact div_nonneg (sub_nonneg.mpr h) hm.le
  have hleft : (c - mean x) ^ 2 ≤ r * scatter x :=
    witness_scatter_bound x i c hx hi
  have hright : (mean y - c) ^ 2 ≤ s * scatter y := by
    have hres := residual_bound (fun k => y k - mean y) j (centered_sum y)
    have hsq : (mean y - c) ^ 2 ≤ (y j - mean y) ^ 2 := by nlinarith
    have hbound : (Fintype.card κ : ℝ) * (mean y - c) ^ 2 ≤
        ((Fintype.card κ : ℝ) - 1) * scatter y := by
      have hscaled := mul_le_mul_of_nonneg_left hsq hm.le
      dsimp [scatter] at *; nlinarith
    dsimp [s]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).2
    convert hbound using 1 <;> ring
  have h := combine_scatter_bounds r s (c - mean x) (mean y - c)
    (scatter x) (scatter y) hr hs (scatter_nonneg x) (scatter_nonneg y) hleft hright
  have hconst : r + s = 2 - 1 / Fintype.card ι - 1 / Fintype.card κ := by
    dsimp [r, s]
    field_simp [ne_of_gt hn, ne_of_gt hm]
    ring
  unfold fisher contrast
  apply (div_le_iff₀ hD).2
  rw [← hconst]
  nlinarith

 theorem overlap_bound_lt_two (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    2 - 1 / m - 1 / n < 2 := by
  have h1 := one_div_pos.mpr hm
  have h2 := one_div_pos.mpr hn
  linarith

/-- The moments of the sharp repeated-point family yield equality. -/
 theorem sharp_moment_identity (m n : ℝ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsize : 1 < m ∨ 1 < n) :
    ((1 / m - (2 - 1 / n)) ^ 2) /
      ((1 - 1 / m) + (1 - 1 / n)) = 2 - 1 / m - 1 / n := by
  have hmp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hnp : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hden : 0 < (1 - 1 / m) + (1 - 1 / n) := by
    have ha : 1 / m ≤ 1 := (div_le_one hmp).2 hm
    have hb : 1 / n ≤ 1 := (div_le_one hnp).2 hn
    rcases hsize with h | h
    · have hlt : 1 / m < 1 := (div_lt_one hmp).2 h; linarith
    · have hlt : 1 / n < 1 := (div_lt_one hnp).2 h; linarith
  apply (div_eq_iff (ne_of_gt hden)).2
  ring

open scoped BigOperators

 theorem mean_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    mean (fun _ : ι => c) = c := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]

 theorem scatter_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    scatter (fun _ : ι => c) = 0 := by
  simp [scatter, mean_const]

 theorem scatter_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) : scatter x = 0 ↔ ∀ i, x i = mean x := by
  constructor
  · intro h i
    have ht : (x i - mean x) ^ 2 ≤ scatter x := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j - mean x)) (Finset.mem_univ i)
    rw [h] at ht
    nlinarith [sq_nonneg (x i - mean x)]
  · intro h
    unfold scatter
    simp [h]

 theorem perfect_iff_constants {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) :
    PerfectSeparation x y ↔ ∃ a b : ℝ, a ≠ b ∧ (∀ i, x i = a) ∧ (∀ j, y j = b) := by
  constructor
  · intro h
    have hx := scatter_nonneg x
    have hy := scatter_nonneg y
    have h0 := h.1
    have sx : scatter x = 0 := by linarith
    have sy : scatter y = 0 := by linarith
    refine ⟨mean x, mean y, ?_, (scatter_zero_iff x).mp sx, (scatter_zero_iff y).mp sy⟩
    intro heq
    exact h.2 (by simp [contrast, heq])
  · rintro ⟨a,b,hab,hx,hy⟩
    have ex : x = fun _ => a := funext hx
    have ey : y = fun _ => b := funext hy
    rw [ex, ey]
    constructor
    · simp [scatter_const]
    · simpa [contrast, mean_const, sub_ne_zero] using hab

 theorem separating_cut {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (a b : ℝ) (hab : a < b)
    (hx : ∀ i, x i ≤ a) (hy : ∀ j, b ≤ y j) :
    PerfectSeparation (fun i => clip a b (x i)) (fun j => clip a b (y j)) := by
  apply (perfect_iff_constants _ _).2
  exact ⟨a,b,ne_of_lt hab,fun i => clip_left a b (x i) hab.le (hx i),
    fun j => clip_right a b (y j) hab.le (hy j)⟩

 theorem overlap_forbids_perfect {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (x : ι → ℝ) (y : κ → ℝ) (i₀ i₁ : ι) (j₀ j₁ : κ) (c : ℝ)
    (hx₀ : x i₀ ≤ c) (hx₁ : c ≤ x i₁) (hy₀ : y j₀ ≤ c) (hy₁ : c ≤ y j₁) :
    ¬ PerfectSeparation x y := by
  intro h
  obtain ⟨a,b,hab,hx,hy⟩ := (perfect_iff_constants x y).mp h
  apply hab
  rw [hx i₀] at hx₀
  rw [hx i₁] at hx₁
  rw [hy j₀] at hy₀
  rw [hy j₁] at hy₁
  linarith

open scoped BigOperators

 theorem regime_coverage (a b t : ℝ) : Compatible a b t (roleOf a b t) := by
  unfold roleOf
  split_ifs with hleft hright
  · exact hleft
  · exact hright
  · exact ⟨(lt_of_not_ge hleft).le, (lt_of_not_ge hright).le⟩

 theorem regime_exact (a b t : ℝ) (hab : a ≤ b) (r : Role)
    (hr : Compatible a b t r) :
    clip a b t = dot3 (roleRow t r) (endpointVector a b) := by
  cases r with
  | left => exact left_row_exact a b t hab hr
  | middle => exact middle_row_exact a b t hr.1 hr.2
  | right => exact right_row_exact a b t hab hr

 theorem combined_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → V3) (b : κ → V3) (w : V3) :
    quadratic (combinedRows a b) w =
      scatter (fun i => dot3 (a i) w) + scatter (fun j => dot3 (b j) w) := by
  rw [scatter_rows, scatter_rows]
  simp only [quadratic, combinedRows, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- The certificate is checked against the actual means and scatters of clipped
observations, not an unrelated quadratic objective. -/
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
  let A : ι → V3 := fun i => roleRow (x i) (rx i)
  let B : κ → V3 := fun j => roleRow (y j) (ry j)
  let w := endpointVector a b
  let R := combinedRows A B
  have ex : (fun i => clip a b (x i)) = (fun i => dot3 (A i) w) := by
    funext i
    exact regime_exact a b (x i) hab (rx i) (hx i)
  have ey : (fun j => clip a b (y j)) = (fun j => dot3 (B j) w) := by
    funext j
    exact regime_exact a b (y j) hab (ry j) (hy j)
  have hmin := certificate_minimizes R guards (differenceRow A B) s opt mu nu cert
    (scaled t w) (cone_scaled guards w t ht hfeas) hnorm
  rw [quadratic_scaled] at hmin
  have hquadratic : quadratic R w = scatter (fun i => clip a b (x i)) +
      scatter (fun j => clip a b (y j)) := by
    rw [ex, ey]
    exact combined_quadratic A B w
  have hcontrast : dot3 (differenceRow A B) w =
      contrast (fun i => clip a b (x i)) (fun j => clip a b (y j)) := by
    rw [ex, ey]
    exact (contrast_rows A B w).symm
  have hc : (t * contrast (fun i => clip a b (x i))
      (fun j => clip a b (y j))) ^ 2 = 1 := by
    rw [dot3_scaled, hcontrast] at hnorm
    rw [hnorm]
    exact hs
  rw [hquadratic] at hmin
  exact normalized_ratio_bound _ _ _ _ hD hc hmin hq

open scoped BigOperators

 theorem fixture_moments :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let X := fun i => clip (23/3) 9 (A i)
    let Y := fun i => clip (23/3) 9 (B i)
    mean X = 74/9 ∧ mean Y = 70/9 ∧
      contrast X Y ^ 2 = 16/81 ∧ scatter X + scatter Y = 28/27 ∧
      fisher X Y = 4/21 := by
  norm_num [mean, scatter, contrast, fisher, clip, Fin.sum_univ_succ]

/-- Every possible pair of distinct observed coordinates in the fixture is
checked exactly. The continuous optimum exceeds their common upper bound. -/
 theorem fixture_observed_endpoints :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let points : Fin 5 → ℝ := ![2,4,5,8,9]
    ∀ i j : Fin 5, i < j →
      fisher (fun k => clip (points i) (points j) (A k))
        (fun k => clip (points i) (points j) (B k)) ≤ 1/6 := by
  intro A B points i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, points, mean, scatter, contrast, fisher, clip, Fin.sum_univ_succ] at *

open scoped BigOperators

 theorem exists_normalization (C : ℝ) (hC : C ≠ 0) :
    ∃ t s : ℝ, 0 ≤ t ∧ s ^ 2 = 1 ∧ t * C = s := by
  rcases lt_or_gt_of_ne hC with hn | hp
  · exact ⟨1 / (-C), -1, (one_div_pos.mpr (neg_pos.mpr hn)).le,
      by norm_num, negative_normalization C hn⟩
  · exact ⟨1 / C, 1, (one_div_pos.mpr hp).le,
      by norm_num, positive_normalization C hp⟩

/-- Finite-family certification transfers local KKT certificates to every actual
clipped sample. The cover is an explicit input contract, realized by the sorted
clipping cells in the paper. Infeasible sign slices are allowed. This proves
soundness of a global certificate; it does not assume global optimality. -/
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
  let X := fun i => clip a b (x i)
  let Y := fun j => clip a b (y j)
  by_cases hzero : contrast X Y = 0
  · change fisher X Y ≤ K
    simpa only [fisher, hzero, zero_pow (by decide : 2 ≠ 0), zero_div] using hK
  obtain ⟨r,hfeas,hx,hy⟩ := cover a b ha hb hab
  obtain ⟨t,s,ht,hs,hts⟩ := exists_normalization (contrast X Y) hzero
  let A := fun i => roleRow (x i) (rolesA r i)
  let B := fun j => roleRow (y j) (rolesB r j)
  have ex : X = fun i => dot3 (A i) (endpointVector a b) := by
    funext i; exact regime_exact a b (x i) hab (rolesA r i) (hx i)
  have ey : Y = fun j => dot3 (B j) (endpointVector a b) := by
    funext j; exact regime_exact a b (y j) hab (rolesB r j) (hy j)
  have hc : dot3 (differenceRow A B) (endpointVector a b) = contrast X Y := by
    rw [ex,ey]
    exact (contrast_rows A B (endpointVector a b)).symm
  have hn : dot3 (differenceRow A B) (scaled t (endpointVector a b)) = s := by
    rw [dot3_scaled, hc, hts]
  rcases certificates r s hs with hempty | hexists
  · exact False.elim ((hempty _ (cone_scaled (guards r) (endpointVector a b) t ht hfeas)) hn)
  · obtain ⟨opt,mu,nu,hcert,hq,hbound⟩ := hexists
    have hlocal := clipped_sample_certificate x y a b hab (rolesA r) (rolesB r)
      hx hy (guards r) t s opt mu nu ht hfeas hn hs hcert hq hD
    exact hlocal.trans hbound

open scoped BigOperators

/-- Binary cell selectors really select zero or one. -/
 theorem selector_binary (s : ℝ) : s * (s - 1) = 0 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

/-- A normalized family of binary selectors selects an actual listed cell. -/
 theorem selector_exists {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (hb : ∀ i, s i * (s i - 1) = 0) (hs : ∑ i, s i = 1) :
    ∃ i, s i = 1 := by
  by_contra h
  push_neg at h
  have hz : ∀ i, s i = 0 := fun i => ((selector_binary (s i)).mp (hb i)).resolve_right (h i)
  have he : ∑ i, s i = 0 := Finset.sum_eq_zero (fun i _ => hz i)
  linarith

/-- Square-root length constraints and the polygon inequality give path soundness.
The source-space cell isometry substitutes its Euclidean squared norm here. -/
 theorem chain_length_lower_bound {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (n : ℕ) (lengths : ℕ → ℝ)
    (hnonneg : ∀ i < n, 0 ≤ lengths i)
    (hsquare : ∀ i < n, lengths i ^ 2 = dist (p i) (p (i+1)) ^ 2) :
    dist (p 0) (p n) ≤ ∑ i ∈ Finset.range n, lengths i := by
  apply dist_le_range_sum_of_dist_le n
  intro k hk
  have hp := hnonneg k hk
  have hq := hsquare k hk
  have hd := dist_nonneg (x := p k) (y := p (k+1))
  exact (sq_le_sq₀ hd hp).mp hq.symm.le

/-- This is the exact interface supplied by finite geodesic itineraries:
all chains are no shorter than the metric and one chain realizes it. -/
 theorem distance_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b : X) (r : ℝ) :
    DistanceGraph path a b r ↔ r = d a b := by
  constructor
  · rintro ⟨hp,hm⟩
    exact le_antisymm (hm _ (realized a b)) (lower a b r hp)
  · rintro rfl
    exact ⟨realized a b, fun s hs => lower a b s hs⟩

/-- No local stationarity condition is substituted for the actual global
projection in the polynomial reduction. -/
 theorem projection_graph_iff {X : Type*} (path : X → X → ℝ → Prop)
    (d : X → X → ℝ)
    (lower : ∀ a b r, path a b r → d a b ≤ r)
    (realized : ∀ a b, path a b (d a b)) (a b x z : X) :
    ProjectionGraph path a b x z ↔ MetricProjection d a b x z := by
  have hd := distance_graph_iff path d lower realized
  constructor
  · rintro ⟨L,t,u,r,hL,ht,hu,hr,hs,hmin⟩
    have eL := (hd a b L).mp hL
    have et := (hd a z t).mp ht
    have eu := (hd z b u).mp hu
    have er := (hd x z r).mp hr
    rw [et, eu, eL] at hs
    rw [eL, er] at hmin
    refine ⟨hs, ?_⟩
    intro w hw
    by_contra h
    apply hmin
    exact ⟨w, d a w, d w b, d x w, (hd a w _).mpr rfl,
      (hd w b _).mpr rfl, (hd x w _).mpr rfl, hw, lt_of_not_ge h⟩
  · rintro ⟨hs,hmin⟩
    refine ⟨d a b, d a z, d z b, d x z, (hd a b _).mpr rfl,
      (hd a z _).mpr rfl, (hd z b _).mpr rfl, (hd x z _).mpr rfl, hs, ?_⟩
    rintro ⟨w,e,f,h,he,hf,hh,hw,hlen⟩
    have ee := (hd a w e).mp he
    have ef := (hd w b f).mp hf
    have eh := (hd x w h).mp hh
    subst e f h
    exact (not_lt_of_ge (hmin w hw)) hlen

/-- The degree-three score equation preserves the strict denominator convention. -/
 theorem strict_ratio_equation (N D r : ℝ) (hD : 0 < D) :
    r * D = N ↔ r = N / D := by
  exact (eq_div_iff (ne_of_gt hD)).symm

/-- Trimming to a smaller set containing the old projection preserves it. -/
 theorem projection_restriction {X : Type*} (d : X → X → ℝ)
    (S T : Set X) (x z : X) (hST : S ⊆ T) (hz : z ∈ S)
    (hmin : ∀ w ∈ T, d x z ≤ d x w) :
    z ∈ S ∧ ∀ w ∈ S, d x z ≤ d x w := by
  exact ⟨hz, fun w hw => hmin w (hST hw)⟩

/-- The compact PCA reduction uses an explicit residual bound; it does not
assume that projected observations remain inside the original data ball. -/
 theorem projected_sample_radius {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (o : X) (sample projected : ι → X) (R C : ℝ) (hC : 0 ≤ C)
    (hR : ∀ i, dist o (sample i) ≤ R)
    (hloss : (∑ i, dist (sample i) (projected i) ^ 2) ≤ C ^ 2) :
    ∀ i, dist o (projected i) ≤ R + C := by
  intro i
  have hs : dist (sample i) (projected i) ^ 2 ≤
      ∑ j, dist (sample j) (projected j) ^ 2 :=
    Finset.single_le_sum (f := fun j => dist (sample j) (projected j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hn := dist_nonneg (x := sample i) (y := projected i)
  have hr : dist (sample i) (projected i) ≤ C :=
    (sq_le_sq₀ hn hC).mp (hs.trans hloss)
  exact (dist_triangle o (sample i) (projected i)).trans (add_le_add (hR i) hr)

/-- Compact minimization becomes global once low-loss candidates have
score-preserving representatives in the compact set. -/
 theorem compact_reduction_minimizer {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (K : Set X) (hK : IsCompact K) (hf : ContinuousOn f K)
    (baseline : X) (hbase : baseline ∈ K)
    (trim : ∀ x, f x ≤ f baseline → ∃ y ∈ K, f y = f x) :
    ∃ z ∈ K, ∀ x, f z ≤ f x := by
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨baseline,hbase⟩ hf
  have hmin : ∀ y ∈ K, f z ≤ f y := hm
  refine ⟨z,hz,?_⟩
  intro x
  by_cases hx : f x ≤ f baseline
  · obtain ⟨y,hy,he⟩ := trim x hx
    rw [← he]
    exact hmin y hy
  · exact (hmin baseline hbase).trans (le_of_lt (lt_of_not_ge hx))

/-- The first-order supremum query is exactly the usual least-upper-bound notion. -/
 theorem supremum_formula_iff (S : ℝ → Prop) (u : ℝ) :
    SupremumFormula S u ↔ IsLUB {r | S r} u := by
  constructor
  · rintro ⟨hupper,hnear⟩
    refine ⟨hupper,?_⟩
    intro b hb
    by_contra h
    have hbu : b < u := lt_of_not_ge h
    obtain ⟨r,hr,hrb⟩ := hnear (u-b) (sub_pos.mpr hbu)
    have hh := hb hr
    linarith
  · intro h
    refine ⟨h.1,?_⟩
    intro ε hε
    by_contra hnone
    push_neg at hnone
    have hu : u ≤ u-ε := h.2 hnone
    linarith

/-- These are the four exhaustive outputs used by the exact global algorithm.
Quantifier elimination decides their polynomial instances; it is not assumed here. -/
 theorem score_outcomes_exhaustive (S : ℝ → Prop) :
    EmptyScore S ∨ UnboundedScore S ∨ AttainedScore S ∨ UnattainedScore S := by
  classical
  by_cases hne : Set.Nonempty {r | S r}
  · by_cases hb : BddAbove {r | S r}
    · have hlu := isLUB_csSup hne hb
      have hsup := (supremum_formula_iff S (sSup {r | S r})).mpr hlu
      by_cases ha : S (sSup {r | S r})
      · exact Or.inr (Or.inr (Or.inl ⟨_,hsup,ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_,hsup,ha⟩))
    · right; left
      intro b
      by_contra h
      push_neg at h
      exact hb ⟨b,h⟩
  · left
    intro r hr
    exact hne ⟨r,hr⟩

 theorem supremum_unique (S : ℝ → Prop) (u v : ℝ)
    (hu : SupremumFormula S u) (hv : SupremumFormula S v) : u = v := by
  exact ((supremum_formula_iff S u).mp hu).unique ((supremum_formula_iff S v).mp hv)

 theorem attained_unattained_disjoint (S : ℝ → Prop)
    (ha : AttainedScore S) : ¬ UnattainedScore S := by
  rintro ⟨v,hv,hn⟩
  obtain ⟨u,hu,hs⟩ := ha
  have he := supremum_unique S u v hu hv
  exact hn (he ▸ hs)

 theorem finite_unbounded_disjoint (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ UnboundedScore S := by
  intro hb
  obtain ⟨r,hr,hgt⟩ := hb u
  exact (not_lt_of_ge (h.1 r hr)) hgt

 theorem finite_nonempty (S : ℝ → Prop) (u : ℝ)
    (h : SupremumFormula S u) : ¬ EmptyScore S := by
  intro he
  obtain ⟨r,hr,_⟩ := h.2 1 (by norm_num)
  exact he r hr

open scoped BigOperators

theorem weighted_scatter_expansion {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (m : ℝ) :
    (∑ i, w i * (f i - m)^2) =
      (∑ i, w i * f i^2) - 2*m*(∑ i, w i*f i) + m^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*f i^2 - (2*m)*(w i*f i) + m^2*w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem balanced_scatter_decomposition {ι : Type*} [Fintype ι]
    (a b f : ι → ℝ) (N mA mB : ℝ)
    (ha : ∑ i, a i = N) (hb : ∑ i, b i = N)
    (haF : ∑ i, a i*f i = N*mA) (hbF : ∑ i, b i*f i = N*mB) :
    (∑ i, (a i+b i)*(f i-(mA+mB)/2)^2) =
      (∑ i, a i*(f i-mA)^2) + (∑ i, b i*(f i-mB)^2) +
        (N/2)*(mA-mB)^2 := by
  rw [weighted_scatter_expansion, weighted_scatter_expansion,
    weighted_scatter_expansion]
  simp only [add_mul, Finset.sum_add_distrib, ha, hb, haF, hbF]
  ring

theorem regression_energy_identity {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (t : ℝ) :
    (∑ i, (g i-t*s i)^2) =
      (∑ i, g i^2) - 2*t*(∑ i, s i*g i) + t^2*(∑ i, s i^2) := by
  calc
    _ = ∑ i, (g i^2 - (2*t)*(s i*g i) + t^2*s i^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Equality in the exact Cauchy bound forces an affine-radius statistic. -/
theorem regression_equality_rigid {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (R : ℝ) (hR : 0 < R)
    (hs : ∑ i, s i^2 = R)
    (heq : (∑ i, s i*g i)^2 = R*(∑ i, g i^2)) :
    ∀ i, g i = ((∑ j, s j*g j)/R)*s i := by
  let S := ∑ i, s i*g i
  let t := S/R
  have henergy := regression_energy_identity s g t
  rw [hs] at henergy
  have hscaled : R*(∑ i, (g i-t*s i)^2) =
      R*(∑ i, g i^2)-S^2 := by
    rw [henergy]
    dsimp [t, S]
    field_simp [ne_of_gt hR]
    ring
  have hzero : (∑ i, (g i-t*s i)^2) = 0 := by
    have hh : S^2 = R*(∑ i, g i^2) := heq
    rw [hh] at hscaled
    exact (mul_eq_zero.mp (by simpa using hscaled)).resolve_left (ne_of_gt hR)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => sq_nonneg (g i-t*s i))).mp hzero
  intro i
  have hi := hz i (Finset.mem_univ i)
  have hlin : g i-t*s i = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hi
  dsimp [t, S] at hlin
  linarith

/-- This algebraic implication is used with the actual pooled-scatter identity. -/
theorem pooled_fisher_bound (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hcs : 135*d*C^2 ≤ T) (hpool : T = D+30*d*C^2) :
    C^2/D ≤ 1/(105*d) := by
  have hden : 0 < 105*d := by positivity
  apply (div_le_div_iff₀ hD hden).2
  nlinarith

theorem pooled_fisher_equality (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hpool : T = D+30*d*C^2) (heq : C^2/D = 1/(105*d)) :
    T = 135*d*C^2 ∧ C ≠ 0 := by
  have hden : 0 < 105*d := by positivity
  have hc : C^2*(105*d) = D := by
    have h := (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hden)).mp heq
    simpa only [one_mul] using h
  constructor
  · nlinarith
  · intro hz
    rw [hz] at hc
    norm_num at hc
    linarith

/-- Universal bound for the actual two weighted class scatters. The moment
conditions are verified for every dimension by fixture_radius_moments below. -/
theorem radius_fisher_bound {ι : Type*} [Fintype ι]
    (r f : ι → ℝ) (d mA mB : ℝ) (hd : 0 < d)
    (ha : ∑ i, r i = 60*d) (hb : ∑ i, (6-r i) = 60*d)
    (hcenter : ∑ i, (r i-3) = 0) (hsquare : ∑ i, (r i-3)^2 = 40*d)
    (haF : ∑ i, r i*f i = (60*d)*mA)
    (hbF : ∑ i, (6-r i)*f i = (60*d)*mB)
    (hD : 0 < (∑ i, r i*(f i-mA)^2) + (∑ i, (6-r i)*(f i-mB)^2)) :
    (mA-mB)^2 / ((∑ i, r i*(f i-mA)^2) +
      (∑ i, (6-r i)*(f i-mB)^2)) ≤ 1/(105*d) := by
  let μ := (mA+mB)/2
  let S := ∑ i, (r i-3)*(f i-μ)
  let Q := ∑ i, (f i-μ)^2
  have hS : S = (30*d)*(mA-mB) := by
    have hi : ∀ i, (r i-3)*(f i-μ) =
        (r i*f i - (6-r i)*f i)/2 - μ*(r i-3) := by
      intro i
      ring
    calc
      S = ∑ i, ((r i*f i - (6-r i)*f i)/2 - μ*(r i-3)) := by
        exact Finset.sum_congr rfl (fun i _ => hi i)
      _ = ((∑ i, r i*f i)-(∑ i, (6-r i)*f i))/2 - μ*(∑ i, (r i-3)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_sub_distrib]
      _ = (30*d)*(mA-mB) := by rw [haF, hbF, hcenter]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => r i-3) (fun i => f i-μ)
  change S^2 ≤ (∑ i, (r i-3)^2)*Q at hcs
  rw [hsquare, hS] at hcs
  have hcs' : 135*d*(mA-mB)^2 ≤ 6*Q := by
    have hp : 0 < (20*d/3) := by positivity
    have hm : (20*d/3)*(135*d*(mA-mB)^2) ≤ (20*d/3)*(6*Q) := by
      nlinarith
    exact (mul_le_mul_iff_right₀ hp).mp hm
  have hpool := balanced_scatter_decomposition r (fun i => 6-r i) f
    (60*d) mA mB ha hb haF hbF
  have hleft : (∑ i, (r i+(6-r i))*(f i-(mA+mB)/2)^2) = 6*Q := by
    dsimp [Q, μ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hleft] at hpool
  apply pooled_fisher_bound d (mA-mB) (6*Q) _ hd hD hcs'
  convert hpool using 1 <;> ring

/-- The actual finite support has four d locations at each of five radii. -/
theorem fixture_radius_moments (d : ℕ) :
    (∑ i : Fin 5 × Fin (4*d), ((i.1.val : ℝ)+1)) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (6-((i.1.val : ℝ)+1))) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)) = 0 ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)^2) = 40*(d:ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Fintype.sum_prod_type] <;>
    norm_num [Fin.sum_univ_succ, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul] <;> ring

/-- Explicit interior-projection certificate on the unused page. -/
theorem escaping_projection_parameter (r z ε : ℝ)
    (hr : 1 ≤ r) (hr5 : r ≤ 5) (hz : -1 ≤ z) (hz1 : z ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    0 < (r+ε*z)/(1+ε^2) ∧ (r+ε*z)/(1+ε^2) < 6/(1+ε^2) ∧
      4 < 10-6/(1+ε^2) := by
  have hden : 0 < 1+ε^2 := by nlinarith [sq_nonneg ε]
  have hlo : -ε ≤ ε*z := by
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hz hε.le
  have hhi : ε*z ≤ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 hε.le
  refine ⟨div_pos (by linarith) hden, ?_, ?_⟩
  · exact (div_lt_div_iff_of_pos_right hden).2 (by linarith)
  · have hfrac : 6/(1+ε^2) < 6 := by
      apply (div_lt_iff₀ hden).2
      nlinarith [pow_pos hε 2]
    linarith

theorem escaping_score_identity (d ε : ℝ) (hd : 0 < d) :
    ((4/3:ℝ)^2) / (560*d/3+120*ε^2) = 16/(1680*d+1080*ε^2) := by
  have h1 : 0 < 560*d/3+120*ε^2 := by positivity
  have h2 : 0 < 1680*d+1080*ε^2 := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

theorem escaping_score_gap (d ε : ℝ) (hd : 0 < d) :
    1/(105*d)-16/(1680*d+1080*ε^2) =
      (1080*ε^2)/((105*d)*(1680*d+1080*ε^2)) := by
  have h1 : 0 < 105*d := by positivity
  have h2 : 0 < 1680*d+1080*ε^2 := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

theorem escaping_score_tendsto (d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun ε : ℝ => 16/(1680*d+1080*ε^2))
      (nhds 0) (nhds (1/(105*d))) := by
  have hc : ContinuousAt (fun ε : ℝ => 16/(1680*d+1080*ε^2)) 0 := by
    apply ContinuousAt.div continuousAt_const
    · exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
    · change (1680*d+1080*(0:ℝ)^2) ≠ 0
      positivity
  have hlim : (16:ℝ)/(1680*d+1080*(0:ℝ)^2) = 1/(105*d) := by
    field_simp [ne_of_gt hd]
    ring
  simpa only [hlim] using hc.tendsto

/-- Subtracting the two interior first-order equations kills each spine velocity. -/
theorem opposite_noise_forces_zero_velocity (v a c : ℝ)
    (hplus : 2*(a-v)+c = 0) (hminus : 2*(a+v)+c = 0) : v = 0 := by
  linarith

end SegmentLDAChallenge
