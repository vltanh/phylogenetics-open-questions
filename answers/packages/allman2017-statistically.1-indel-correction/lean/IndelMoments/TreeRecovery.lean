module
public import IndelMoments.Defs
public import IndelMoments.TreeLaw

@[expose] public section

open scoped BigOperators

namespace IndelMoments.Tree

noncomputable section

-- BEGIN TREE RECOVERY DEFINITIONS
-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.

-- Shared mathematical definition relocated unchanged to IndelMoments.Defs.
-- END TREE RECOVERY DEFINITIONS

/-- The fork length covariance identifies the normalized ancestral variance. -/
theorem normalized_length_covariance_inverse (m v si sj : ℝ)
    (hm : m ≠ 0) (hi : si ≠ 0) (hj : sj ≠ 0) :
    normalizedLengthCovariance (si * m) (sj * m) (si * sj * (v + m ^ 2)) =
      v / m ^ 2 := by
  unfold normalizedLengthCovariance
  field_simp [hm, hi, hj]
  <;> ring

/-- The fourth-degree cross moment reveals the hidden LCA expected length.
The moment identities substituted here are derived from the actual channel in
TreeChannel/ForkMoments; they are not extra model assumptions. -/
theorem ancestral_mean_inverse (m v si sj ai aj : ℝ)
    (hm : m ≠ 0) (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hai : ai ≠ 0) (haj : aj ≠ 0) :
    ancestralMeanFromMoments (si * m) (sj * m)
      (si * sj * (v + m ^ 2)) (ai * aj * m)
      ((ai * aj) ^ 2 * (v + m ^ 2 - m) / 2) = m := by
  unfold ancestralMeanFromMoments
  rw [normalized_length_covariance_inverse m v si sj hm hsi hsj]
  have hden : 1 + v / m ^ 2 -
      2 * ((ai * aj) ^ 2 * (v + m ^ 2 - m) / 2) / (ai * aj * m) ^ 2 = m⁻¹ := by
    field_simp [hm, hai, haj]
    <;> ring
  rw [hden, inv_inv]

/-- The third-degree mixed cross moment recovers the path intercept. -/
theorem path_intercept_inverse (m v si ai aj b : ℝ)
    (hm : m ≠ 0) (hai : ai ≠ 0) (haj : aj ≠ 0) :
    pathInterceptFromMoments (si * m) (v / m ^ 2) (ai * aj * m)
      (ai * aj * (si * (v + m ^ 2) + b * m)) = b := by
  unfold pathInterceptFromMoments
  field_simp [hm, hai, haj]
  <;> ring

/-- A leaf child has no residual path below the edge. -/
theorem pendant_survival_inverse (m p : ℝ) (hm : m ≠ 0) :
    edgeSurvivalFromMoments m m (1 - p) 0 = p := by
  unfold edgeSurvivalFromMoments
  field_simp [hm]
  <;> ring

/-- Subtracting two LCA witness intercepts isolates an arbitrary internal edge. -/
theorem internal_survival_inverse (mv g p b : ℝ)
    (hm : mv ≠ 0) (hg : g ≠ 0) :
    edgeSurvivalFromMoments mv (g * mv) (g * (1 - p) + b) b = p := by
  unfold edgeSurvivalFromMoments
  field_simp [hm, hg]
  <;> ring

theorem edge_insertion_inverse (mw p u : ℝ) (hm : mw ≠ 0) :
    edgeInsertionFromMoments mw ((p + u) * mw) p = u := by
  unfold edgeInsertionFromMoments
  field_simp [hm]
  <;> ring

/-- The normalized variance strictly grows whenever offspring variance is positive. Formal part of `thm:tree-inverse`. -/
theorem normalized_variance_increment (m v s w : ℝ) (hm : m ≠ 0) (hs : s ≠ 0) :
    (s ^ 2 * v + w * m) / (s * m) ^ 2 =
      v / m ^ 2 + w / (s ^ 2 * m) := by
  field_simp [hm, hs]
  <;> ring

theorem normalized_variance_strict (m v s w : ℝ)
    (hm : 0 < m) (hs : 0 < s) (hw : 0 < w) :
    v / m ^ 2 < (s ^ 2 * v + w * m) / (s * m) ^ 2 := by
  rw [normalized_variance_increment m v s w (ne_of_gt hm) (ne_of_gt hs)]
  exact lt_add_of_pos_right _ (div_pos hw (mul_pos (sq_pos_of_pos hs) hm))

theorem recovered_substitution_product (m p rho : ℝ)
    (hm : m ≠ 0) (hp : p ≠ 0) :
    substitutionProductFromMoments m (m * (p * rho)) p = rho := by
  unfold substitutionProductFromMoments
  field_simp [hm, hp]
  <;> ring

/-- The correction removes every survival and growth factor along the pair path. -/
theorem corrected_substitution_square (m si sj pi pj ri rj : ℝ)
    (hm : m ≠ 0) (hsi : si ≠ 0) (hsj : sj ≠ 0)
    (hpi : pi ≠ 0) (hpj : pj ≠ 0) :
    substitutionSquareFromMoments (si * m) (sj * m)
      ((pi * ri) * (pj * rj) * m) (si * sj) (pi * pj) = (ri * rj) ^ 2 := by
  unfold substitutionSquareFromMoments
  field_simp [hm, hsi, hsj, hpi, hpj]
  <;> ring

/-- Correlations multiply on paths, so their negative logarithms add. -/
theorem attenuation_distance_product {ι : Type*} (E : Finset ι) (rho : ι → ℝ)
    (hr : ∀ e ∈ E, 0 < rho e) :
    attenuationDistance (∏ e ∈ E, rho e) = ∑ e ∈ E, attenuationDistance (rho e) := by
  classical
  unfold attenuationDistance
  rw [Real.log_prod (fun e he => ne_of_gt (hr e he)), Finset.sum_neg_distrib]

/-- Three branches recover each positive edge correlation, including root degree ≥3. Formal part of `prop:tree-normalized`. -/
theorem pendant_correlation_square (a b c : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b) * (a * c) / (b * c) = a ^ 2 := by
  field_simp [hb, hc]
  <;> ring

/-- Four branch witnesses isolate any edge between internal vertices. Formal part of `prop:tree-normalized`. -/
theorem internal_correlation_square (a b c d r : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * r * c) * (b * r * d) / ((a * b) * (c * d)) = r ^ 2 := by
  field_simp [ha, hb, hc, hd]
  <;> ring

theorem positive_correlation_square_injective (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b)]

/-- A binary root contributes the product of its two incident correlations to
every path crossing the root; the separated edge labels do not occur here. Formal part of `prop:tree-normalized`. -/
theorem binary_root_product_gauge (a b a' b' left right : ℝ)
    (h : a * b = a' * b') : left * a * b * right = left * a' * b' * right := by
  calc
    left * a * b * right = left * (a * b) * right := by ring
    _ = left * (a' * b') * right := by rw [h]
    _ = left * a' * b' * right := by ring

end

end IndelMoments.Tree
