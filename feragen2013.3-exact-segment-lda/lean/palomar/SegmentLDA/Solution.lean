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
  nlinarith

 theorem centered_sum {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∑ i, (x i - mean x) = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  unfold mean
  field_simp [hn]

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
  exact (mul_le_mul_left (mul_pos hrp hsp)).mp hmul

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
  · simpa only [fisher, hzero, zero_pow (by decide : 2 ≠ 0), zero_div] using hK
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

end SegmentLDAChallenge
