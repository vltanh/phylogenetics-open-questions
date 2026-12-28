module
public import RobustPlacement.Stability
public section
namespace RobustPlacement

theorem abs_scalar (x y a t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |blend x y t-a| ≤ (1-t)*|x-a| + t*|y-a| := by
  rw [show blend x y t-a = (1-t)*(x-a)+t*(y-a) by unfold blend; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]

theorem sq_scalar (x y a t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (blend x y t-a)^2 ≤ (1-t)*(x-a)^2 + t*(y-a)^2 := by
  have h := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (x-y))
  unfold blend
  nlinarith

theorem sum_scalar {n : ℕ} (w : Fin n → ℝ) (wpos : ∀ i, 0 ≤ w i)
    (loss : Fin n → ℝ → ℝ) (cv : ∀ i x y t, 0 ≤ t → t ≤ 1 →
        loss i (blend x y t) ≤ (1-t)*loss i x + t*loss i y)
    (x y t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ i, w i*loss i (blend x y t) ≤
      (1-t)*(∑ i, w i*loss i x) + t*(∑ i, w i*loss i y) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left (cv i x y t ht ht') (wpos i)
  linarith only [h, show w i*((1-t)*loss i x+t*loss i y) =
    (1-t)*(w i*loss i x)+t*(w i*loss i y) by ring]

/-- Result 2. Sums and maxima of convex scalar side losses in the tilted
coordinates meet the hypothesis of the three-face reduction. -/
theorem aggregate_convex (A B : ℝ → ℝ)
    (ca : ∀ x y t, 0 ≤ t → t ≤ 1 → A (blend x y t) ≤ (1-t)*A x+t*A y)
    (cb : ∀ x y t, 0 ≤ t → t ≤ 1 → B (blend x y t) ≤ (1-t)*B x+t*B y) :
    convexCost (fun p => A (p.2+p.1) + B (p.2-p.1)) ∧
    convexCost (fun p => max (A (p.2+p.1)) (B (p.2-p.1))) := by
  have side (p q : Point) (t : ℝ) :
      (segment p q t).2+(segment p q t).1 = blend (p.2+p.1) (q.2+q.1) t ∧
      (segment p q t).2-(segment p q t).1 = blend (p.2-p.1) (q.2-q.1) t := by
    unfold segment blend; constructor <;> dsimp <;> ring
  constructor <;> intro p q t ht ht' <;> simp only [ (side p q t).1, (side p q t).2]
  · linarith [ca (p.2+p.1) (q.2+q.1) t ht ht', cb (p.2-p.1) (q.2-q.1) t ht ht']
  · apply max_le
    · exact (ca _ _ _ ht ht').trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..)
        (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left (le_max_left ..) ht))
    · exact (cb _ _ _ ht ht').trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..)
        (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left (le_max_right ..) ht))

end RobustPlacement
