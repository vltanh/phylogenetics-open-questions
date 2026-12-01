import NonbinaryME.LeastSquares

namespace NonbinaryME

open scoped BigOperators

theorem oppositeVar_pos (v : Pair → ℝ) (hv : ∀ p, 0 < v p) (s : Split) :
    0 < oppositeVar v s := by
  fin_cases s
  · exact add_pos (hv 0) (hv 5)
  · exact add_pos (hv 1) (hv 4)
  · exact add_pos (hv 2) (hv 3)

theorem starDen_pos (v : Pair → ℝ) (hv : ∀ p, 0 < v p) : 0 < starDen v := by
  unfold starDen
  have h0 := oppositeVar_pos v hv 0
  have h1 := oppositeVar_pos v hv 1
  have h2 := oppositeVar_pos v hv 2
  positivity

theorem star_injective : Function.Injective (predict starMatrix) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [predict, starMatrix, leftEnd, rightEnd, Fin.sum_univ_succ] at h0 h1 h2 h3
  funext i
  fin_cases i <;> dsimp <;> linarith

theorem flux_zero (v d : Pair → ℝ) :
    flux v d 0 + flux v d 1 + flux v d 2 = 0 := by
  dsimp [flux]
  ring

theorem projected_opposites (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    oppositeSum (projected v d) 0 = starScore v d ∧
    oppositeSum (projected v d) 1 = starScore v d ∧
    oppositeSum (projected v d) 2 = starScore v d := by
  have hd : starDen v ≠ 0 := ne_of_gt (starDen_pos v hv)
  constructor
  · simp [oppositeSum, projected, pairClass, flux, starScore, oppositeVar]
    field_simp [hd] <;> simp [starDen, oppositeVar] <;> ring
  constructor
  · simp [oppositeSum, projected, pairClass, flux, starScore, oppositeVar]
    field_simp [hd] <;> simp [starDen, oppositeVar] <;> ring
  · simp [oppositeSum, projected, pairClass, flux, starScore, oppositeVar]
    field_simp [hd] <;> simp [starDen, oppositeVar] <;> ring

theorem fitStar_prediction (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    predict starMatrix (fitStar v d) = projected v d := by
  obtain ⟨h0, h1, h2⟩ := projected_opposites v d hv
  dsimp [oppositeSum] at h0 h1 h2
  funext p
  fin_cases p <;>
    simp [predict, starMatrix, leftEnd, rightEnd, fitStar, Fin.sum_univ_succ] <;>
    linarith

theorem fitStar_normal (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    Normal (fun p => (v p)⁻¹) d starMatrix (fitStar v d) := by
  have hp := fitStar_prediction v d hv
  have hc (p : Pair) : (v p)⁻¹ * (d p - projected v d p) =
      flux v d (pairClass p) := by
    unfold projected
    field_simp [ne_of_gt (hv p)] <;> ring
  intro i
  simp_rw [hp, hc]
  have hz := flux_zero v d
  fin_cases i <;>
    simpa [starMatrix, leftEnd, rightEnd, pairClass, Fin.sum_univ_succ,
      add_comm, add_left_comm, add_assoc] using hz

/-- Lemma 1: the displayed formula is the actual unique weighted least-squares fit. -/
theorem fitStar_spec (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    Minimizes (fun p => (v p)⁻¹) d starMatrix (fitStar v d) ∧
    ∀ y, loss (fun p => (v p)⁻¹) d starMatrix y =
      loss (fun p => (v p)⁻¹) d starMatrix (fitStar v d) → y = fitStar v d := by
  have hn := fitStar_normal v d hv
  exact ⟨normal_minimizes _ _ _ _ (fun p => (inv_pos.mpr (hv p)).le) hn,
    normal_unique _ _ _ _ (fun p => inv_pos.mpr (hv p)) hn star_injective⟩

/-- Theorem 2: the three opposite-pair coefficients give the fitted total length. -/
theorem fitStar_total (v d : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    total (fitStar v d) = starScore v d := by
  obtain ⟨h0, h1, h2⟩ := projected_opposites v d hv
  dsimp [oppositeSum] at h0 h1 h2
  simp [total, fitStar, Fin.sum_univ_succ]
  linarith

/-- The exact loss of true internal-edge length from fitting a star. -/
theorem star_quartet_gap (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (s : Split) :
    total (fitStar v (quartet b h s)) - (total b + h) =
      h * starGapNumerator v s / starDen v := by
  rw [fitStar_total v _ hv]
  have hd : starDen v ≠ 0 := ne_of_gt (starDen_pos v hv)
  fin_cases s <;>
    simp [starScore, quartet, predict, starMatrix, leftEnd, rightEnd,
      cutVector, total, oppositeSum, starGapNumerator, Fin.sum_univ_succ]
  all_goals
    field_simp [hd] <;> simp [starDen] <;> ring

/-- Corollary 3: a sharp, branch-length-independent underfitting criterion. -/
theorem star_undercuts_iff (v : Pair → ℝ) (hv : ∀ p, 0 < v p)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) (s : Split) :
    total (fitStar v (quartet b h s)) < total b + h ↔
      starGapNumerator v s < 0 := by
  have hd := starDen_pos v hv
  have hg := star_quartet_gap v hv b h s
  constructor
  · intro hu
    have ht : h * starGapNumerator v s < 0 := by
      have hneg : h * starGapNumerator v s / starDen v < 0 := by linarith
      have ht := (div_lt_iff₀ hd).mp hneg
      simpa only [zero_mul] using ht
    nlinarith
  · intro hu
    have ht : h * starGapNumerator v s / starDen v < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hh hu) hd
    linarith

/-- Safe stars are exactly the reciprocal-triangle region. -/
theorem star_safe_iff (v : Pair → ℝ) (hv : ∀ p, 0 < v p) :
    StarSafe v ↔ ∀ (b : Leaf → ℝ) (h : ℝ), 0 < h → ∀ s,
      total b + h ≤ total (fitStar v (quartet b h s)) := by
  constructor
  · intro hs b h hh s
    have hg := star_quartet_gap v hv b h s
    have hz : 0 ≤ h * starGapNumerator v s / starDen v :=
      div_nonneg (mul_nonneg hh.le (hs s)) (starDen_pos v hv).le
    linarith
  · intro hs s
    have hz := hs (fun _ => 0) 1 (by norm_num) s
    by_contra hn
    have hf := (star_undercuts_iff v hv (fun _ => 0) 1 (by norm_num) s).mpr
      (lt_of_not_ge hn)
    linarith

theorem objectVariance_pos (w : Leaf → ℝ) (hw : ∀ i, 0 < w i) (p : Pair) :
    0 < objectVariance w p := by
  exact inv_pos.mpr (mul_pos (hw _) (hw _))

theorem familyDen_pos (r : ℝ) (hr : 0 < r) : 0 < familyDen r := by
  unfold familyDen
  positivity

theorem familyWeights_pos (r : ℝ) (hr : 0 < r) (i : Leaf) :
    0 < familyWeights r i := by
  fin_cases i <;> simp [familyWeights] <;> positivity

/-- Theorem 4: an exact family, certified by all four normal equations. -/
theorem family_normal (r : ℝ) (hr : 0 < r) (b : Leaf → ℝ) (h : ℝ) :
    Normal (fun p => (objectVariance (familyWeights r) p)⁻¹)
      (quartet b h 2) starMatrix (familyFit r b h) := by
  have hd : familyDen r ≠ 0 := ne_of_gt (familyDen_pos r hr)
  intro i
  fin_cases i <;>
    simp [Normal, predict, quartet, starMatrix, leftEnd, rightEnd,
      objectVariance, familyWeights, familyFit, familyShift, cutVector,
      Fin.sum_univ_succ, inv_inv]
  all_goals
    field_simp [hd] <;> simp [familyDen] <;> ring <;> simp

theorem family_is_fit (r : ℝ) (hr : 0 < r) (b : Leaf → ℝ) (h : ℝ) :
    familyFit r b h = fitStar (objectVariance (familyWeights r)) (quartet b h 2) := by
  let v := objectVariance (familyWeights r)
  have hv : ∀ p, 0 < v p := objectVariance_pos _ (familyWeights_pos r hr)
  have hf := fitStar_spec v (quartet b h 2) hv
  have hm := normal_minimizes (fun p => (v p)⁻¹) (quartet b h 2)
    starMatrix (familyFit r b h) (fun p => (inv_pos.mpr (hv p)).le)
    (family_normal r hr b h)
  apply hf.2
  exact le_antisymm (hm _) (hf.1 _)

theorem family_total (r : ℝ) (b : Leaf → ℝ) (h : ℝ) :
    total (familyFit r b h) = total b + 8 * r * h / familyDen r := by
  simp [total, familyFit, familyShift, Fin.sum_univ_succ]
  ring

theorem family_undercuts_iff (r : ℝ) (hr : 0 < r)
    (b : Leaf → ℝ) (h : ℝ) (hh : 0 < h) :
    total (familyFit r b h) < total b + h ↔ 0 < r ^ 2 - 4 * r + 1 := by
  rw [family_total]
  have hd := familyDen_pos r hr
  constructor
  · intro hlt
    have hratio : 8 * r * h / familyDen r < h := by linarith
    have hm := (div_lt_iff₀ hd).mp hratio
    unfold familyDen at hm
    nlinarith
  · intro ht
    have hm : 8 * r * h < h * familyDen r := by
      unfold familyDen
      nlinarith [mul_pos hh ht]
    have he := (div_lt_iff₀ hd).mpr hm
    linarith

theorem family_positive (r : ℝ) (hr : 4 ≤ r) (b : Leaf → ℝ)
    (h : ℝ) (hh : 0 < h) (hb : ∀ i, h ≤ b i) :
    ∀ i, 0 < familyFit r b h i := by
  have hrp : 0 < r := by linarith
  have hd := familyDen_pos r hrp
  have hshift : ∀ i, -1 < familyShift r i := by
    intro i
    fin_cases i <;> simp [familyShift]
    all_goals
      apply (lt_div_iff₀ hd).mpr
      unfold familyDen
      nlinarith [sq_nonneg r]
  intro i
  unfold familyFit
  nlinarith [hshift i, hb i]

/-- A strictly positive rational witness, including actual least-squares optimality. -/
theorem rational_witness :
    let w := familyWeights 4
    let b : Leaf → ℝ := fun _ => 1
    let d := quartet b 1 2
    let x : Leaf → ℝ := ![26 / 33, 41 / 33, 41 / 33, 56 / 33]
    Minimizes (fun p => (objectVariance w p)⁻¹) d starMatrix x ∧
    (∀ i, 0 < x i) ∧ total x = 164 / 33 ∧ total x < total b + 1 := by
  dsimp
  have h := normal_minimizes
    (fun p => (objectVariance (familyWeights 4) p)⁻¹)
    (quartet (fun _ => 1) 1 2) starMatrix (familyFit 4 (fun _ => 1) 1)
    (fun p => (inv_pos.mpr (objectVariance_pos _
      (familyWeights_pos 4 (by norm_num)) p)).le)
    (family_normal 4 (by norm_num) (fun _ => 1) 1)
  have hx : familyFit 4 (fun _ => 1) 1 =
      (![26 / 33, 41 / 33, 41 / 33, 56 / 33] : Leaf → ℝ) := by
    funext i
    fin_cases i <;> norm_num [familyFit, familyShift, familyDen]
  rw [hx] at h
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · norm_num [total, Fin.sum_univ_succ]
  · norm_num [total, Fin.sum_univ_succ]

end NonbinaryME
