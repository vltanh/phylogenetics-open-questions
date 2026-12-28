module
public import RobustPlacement.Faces
public section
namespace RobustPlacement

/-- Result 1. The two signed coordinates separate all residuals on one path edge. -/
theorem residual_split (y off h x s : ℝ) :
    (s ≤ x → h+off+|x-s|-y = (h+x)-(y-off+s)) ∧
    (x ≤ s → h+off+|x-s|-y = (h-x)-(y-off-s)) := by
  constructor
  · intro hs; rw [abs_of_nonneg (sub_nonneg.mpr hs)]; ring
  · intro hs; rw [abs_of_nonpos (sub_nonpos.mpr hs)]; ring

theorem median_right {n : ℕ} (w v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    {m z : ℝ} (hm : m ≤ z)
    (mass : 2*(∑ i, if m < v i then w i else 0) ≤ ∑ i, w i) :
    absCost w v m ≤ absCost w v z := by
  have each (i : Fin n) :
      (z-m) * (w i - 2*(if m < v i then w i else 0)) ≤
        w i * |z-v i| - w i * |m-v i| := by
    by_cases h : m < v i
    · rw [if_pos h]
      have low : |m-v i| ≤ |z-v i| + (z-m) := by
        calc |m-v i| = |(z-v i)+(m-z)| := by congr 1; ring
             _ ≤ |z-v i| + |m-z| := abs_add_le ..
             _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr hm)]; ring
      nlinarith [mul_nonneg (nonneg i) (sub_nonneg.mpr low)]
    · rw [if_neg h,abs_of_nonneg (by linarith : 0 ≤ z-v i),
        abs_of_nonneg (by linarith : 0 ≤ m-v i)]
      ring_nf; rfl
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib] at total
  unfold absCost
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr mass)]

/-- Result 3. Any weighted median minimizes weighted absolute error; zero
weights and tied observations are allowed. -/
theorem weighted_median {n : ℕ} (w v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (m : ℝ) (left : 2*(∑ i, if v i < m then w i else 0) ≤ ∑ i, w i)
    (right : 2*(∑ i, if m < v i then w i else 0) ≤ ∑ i, w i)
    (z : ℝ) : absCost w v m ≤ absCost w v z := by
  by_cases h : m ≤ z
  · exact median_right w v nonneg h right
  · have hh := median_right w (fun i => -v i) nonneg
      (m := -m) (z := -z) (by linarith) (by simpa using left)
    have reflect (y : ℝ) : absCost w (fun i => -v i) (-y) = absCost w v y := by
      unfold absCost
      apply Finset.sum_congr rfl
      intro i _
      rw [show -y - -v i = -(y-v i) by ring,abs_neg]
    rwa [reflect,reflect] at hh

/-- Result 3. A weighted arithmetic mean minimizes squared error, including
a zero-weight class when the normal equation is identically zero. -/
theorem weighted_mean {n : ℕ} (w v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (m : ℝ) (center : ∑ i, w i*(m-v i) = 0) (z : ℝ) :
    squareCost w v m ≤ squareCost w v z := by
  have decomp (i : Fin n) : w i*(z-v i)^2 =
      w i*(m-v i)^2 + w i*(z-m)^2 + (2*(z-m))*(w i*(m-v i)) := by ring
  unfold squareCost
  simp only [decomp,Finset.sum_add_distrib,← Finset.mul_sum,center,mul_zero,add_zero]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (nonneg i) (sq_nonneg _))

/-- Result 3. Midrange minimizes maximum absolute error for two extremal observations. -/
theorem midpoint_minimax (l u z : ℝ) (lu : l ≤ u) :
    max |(l+u)/2-l| |(l+u)/2-u| ≤ max |z-l| |z-u| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ (l+u)/2-l),
    abs_of_nonpos (by linarith : (l+u)/2-u ≤ 0)]
  have hl := le_max_left |z-l| |z-u|
  have hu := le_max_right |z-l| |z-u|
  apply max_le <;> linarith [le_abs_self (z-l),neg_le_abs (z-u)]

end RobustPlacement
