import SegmentLDA.Defs

namespace SegmentLDA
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

end SegmentLDA
