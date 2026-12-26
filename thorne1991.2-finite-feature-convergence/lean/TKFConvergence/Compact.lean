import TKFConvergence.Iteration

namespace TKFConvergence

open scoped BigOperators

theorem rational_den_pos (a b : ℕ) (hab : a < b) (x : UnitInterval) :
    0 < 1 - ((a : ℝ) / b) * x.val ^ (b - a) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_lt_of_lt hab)
  have hr0 : (0 : ℝ) ≤ (a : ℝ) / b := div_nonneg (Nat.cast_nonneg a) hb.le
  have hr1 : (a : ℝ) / b < 1 := by
    apply (div_lt_one hb).mpr
    exact_mod_cast hab
  have hp : x.val ^ (b - a) ≤ 1 := pow_le_one₀ x.property.1 x.property.2
  have hm := mul_le_mul_of_nonneg_left hp hr0
  nlinarith

/-- The rationalized scalar model is exactly the source's TKF91 model. -/
theorem rational_reparametrization (a b : ℕ) (hab : a < b) (u : ℝ) :
    rationalIndel a b (Real.exp (-u / b)) = standardIndel ((a : ℝ) / b) u := by
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hab))
  have hpow : Real.exp (-u / b) ^ b = Real.exp (-u) := by
    rw [← Real.exp_mul_natCast]
    congr 1
    field_simp [hb]
  have hdiff : Real.exp (-u / b) ^ (b - a) =
      Real.exp (-((1 - (a : ℝ) / b) * u)) := by
    rw [← Real.exp_mul_natCast]
    congr 1
    rw [Nat.cast_sub hab.le]
    field_simp [hb]
    <;> ring
  simp [rationalIndel, standardIndel, hpow, hdiff]

theorem finite_time_in_square (b : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    Real.exp (-u / b) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg b)

theorem interior_time_inverse (b : ℕ) (hb : 0 < b) (x : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ -(b : ℝ) * Real.log x ∧
    Real.exp (-(-(b : ℝ) * Real.log x) / b) = x := by
  have hbn : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  constructor
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg b))
      (Real.log_nonpos hx.le hx1)
  · have he : -(-(b : ℝ) * Real.log x) / b = Real.log x := by
      field_simp [hbn]
      <;> ring
    rw [he, Real.exp_log hx]

/-- All denominator factors stay strictly positive, including both endpoints. -/
theorem square_score_continuous (a b : ℕ) (hab : a < b)
    (pi : Letter → ℝ) (x y : List Letter) (f : Feature) :
    Continuous (squareScore a b pi x y f) := by
  have hd : ∀ t : Square,
      1 - ((a : ℝ) / b) * t.1.val ^ (b - a) ≠ 0 :=
    fun t => ne_of_gt (rational_den_pos a b hab t.1)
  unfold squareScore featureLikelihood groupedLikelihood monomial
  simp only [atomWeights, squareParameters, rationalIndel, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  fun_prop (disch := aesop)

theorem square_profile_attained (a b : ℕ) (hab : a < b)
    (pi : Letter → ℝ) (x y : List Letter) (f : Feature) :
    ∃ t : Square, ∀ u : Square, squareScore a b pi x y f u ≤ squareScore a b pi x y f t := by
  letI : CompactSpace UnitInterval :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).compactSpace
  letI : Nonempty Square := ⟨(⟨0, by constructor <;> norm_num⟩,
    ⟨0, by constructor <;> norm_num⟩)⟩
  obtain ⟨t, _, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set Square)).exists_isMaxOn
    Set.univ_nonempty (square_score_continuous a b hab pi x y f).continuousOn
  exact ⟨t, fun u => ht (Set.mem_univ u)⟩

theorem square_exact_fit_exists (a b : ℕ) (hab : a < b)
    (pi : Letter → ℝ) (x y : List Letter) :
    ∃ fit : RealizedFeature x y → Square,
      ExactFit (fun f t => squareScore a b pi x y (natFeature f.val) t) fit := by
  classical
  choose fit hf using fun f : RealizedFeature x y =>
    square_profile_attained a b hab pi x y (natFeature f.val)
  exact ⟨fit, hf⟩

/-- The fixed one-column mismatch already explains why finite-time fitting needs a boundary. -/
theorem mismatch_no_interior_maximum (K z : ℝ) (hK : 0 < K) (hz : 0 < z) :
    K * (1 - z) < K * (1 - z / 2) := by
  apply mul_lt_mul_of_pos_left _ hK
  linarith

theorem one_mismatch_likelihood (x z : ℝ) (hx : x ≠ 2) :
    rawLikelihood (1 / 2)
      {pi := jcPi, z := z, indel := rationalIndel 1 2 x} oneMismatch =
    x ^ 2 * (1 - z) / (64 * (2 - x) ^ 2) := by
  have hd : 1 - (1 / 2 : ℝ) * x ≠ 0 := by
    intro he
    apply hx
    linarith
  have hd' : (2 : ℝ) - x ≠ 0 := by
    intro he
    apply hx
    linarith
  norm_num [rawLikelihood, oneMismatch, History.source, rawBlocks, rawBlock,
    Block.source, tailMass, wordMass, f81, rationalIndel, jcPi]
  field_simp [hd, hd']
  <;> ring

/-- A literal fixed TKF91 alignment has no maximum at finite substitution time. -/
theorem one_mismatch_strict_improvement (x z : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hz : 0 < z) :
    rawLikelihood (1 / 2)
      {pi := jcPi, z := z, indel := rationalIndel 1 2 x} oneMismatch <
    rawLikelihood (1 / 2)
      {pi := jcPi, z := z / 2, indel := rationalIndel 1 2 x} oneMismatch := by
  have hx2 : x ≠ 2 := by linarith
  rw [one_mismatch_likelihood x z hx2, one_mismatch_likelihood x (z / 2) hx2]
  have hdx : 0 < 2 - x := by linarith
  have hd : 0 < 64 * (2 - x) ^ 2 := by positivity
  apply (div_lt_div_iff_of_pos_right hd).mpr
  have hp : 0 < x ^ 2 := pow_pos hx 2
  nlinarith

theorem actual_history_tie :
    tieLeft ≠ tieRight ∧ Fits [0, 0] [0] tieLeft ∧ Fits [0, 0] [0] tieRight ∧
      tieLeft.feature = tieRight.feature := by
  decide

end TKFConvergence
