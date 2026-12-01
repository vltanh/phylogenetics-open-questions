module
public import RobustPlacement.Loss
public section
namespace RobustPlacement

/-- Result 2. Independent one-dimensional optima yield an unconstrained
minimizer for any coordinatewise nondecreasing combination of side losses. -/
theorem independent (A B : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (mon : ∀ {a b c d}, a ≤ c → b ≤ d → g a b ≤ g c d)
    (u v : ℝ) (hu : ∀ s, A u ≤ A s) (hv : ∀ s, B v ≤ B s) (p : Point) :
    let w : Point := ((u-v)/2,(u+v)/2)
    g (A (w.2+w.1)) (B (w.2-w.1)) ≤ g (A (p.2+p.1)) (B (p.2-p.1)) := by
  dsimp
  rw [show (u+v)/2+(u-v)/2=u by ring,show (u+v)/2-(u-v)/2=v by ring]
  exact mon (hu _) (hv _)

/-- Result 2. Restricting a convex scalar fit to an interval clamps a minimizer. -/
theorem clamp_min (f : ℝ → ℝ) (conv : ∀ x y t, 0 ≤ t → t ≤ 1 →
    f (blend x y t) ≤ (1-t)*f x+t*f y)
    (m l u z : ℝ) (best : ∀ x, f m ≤ f x) (hz : l ≤ z) (hu : z ≤ u) :
    f (max l (min u m)) ≤ f z := by
  have between (x : ℝ) (hx : min m z ≤ x) (hx' : x ≤ max m z) : f x ≤ f z := by
    by_cases eq : m=z
    · subst m; simp at hx hx'; simpa [le_antisymm hx' hx]
    let t := (x-z)/(m-z)
    have blendEq : blend z m t = x := by unfold blend; dsimp [t]; field_simp [sub_ne_zero.mpr eq]; ring
    have h0 : 0 ≤ t := by
      by_cases h : m<z
      · simp [min_eq_left h.le,max_eq_right h.le] at hx hx'
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
      · simp [min_eq_right (by linarith : z ≤ m),max_eq_left (by linarith : z ≤ m)] at hx hx'
        exact div_nonneg (by linarith) (by linarith)
    have h1 : t ≤ 1 := by
      by_cases h : m<z
      · rw [div_le_one_of_neg (by linarith : m-z<0)]
        simpa only [min_eq_left h.le] using (show min m z-z ≤ x-z by linarith)
      · rw [div_le_one (by rcases lt_or_gt_of_ne eq with hh|hh <;> linarith : 0<m-z)]
        have hm : z≤m := by linarith
        simpa only [max_eq_left hm] using (show x-z ≤ max m z-z by linarith)
    have hh := conv z m t h0 h1
    rw [blendEq] at hh
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr (best z))]
  apply between <;> grind

end RobustPlacement
