import BionjQuartetGls.Defs

open scoped BigOperators Topology

namespace BionjQuartetGlsChallenge

theorem bionj_q_equals_opposition_minus_sum (y : Distances) (r : Split) :
    qScore (extendDistance y) 0 r.succ = oppositeSums y r - ∑ v, oppositeSums y v := by
  fin_cases r <;>
    simp [qScore, extendDistance, pairLeaves, oppositeSums, Fin.sum_univ_succ] <;> ring

private theorem positive_bb (m : Sym2) (positive : positiveDefinite m) : 0 < m.bb := by
  have diag : 0 < m.aa := positive.1
  have det : 0 < m.aa * m.bb - m.ab ^ 2 := positive.2
  by_contra! h
  nlinarith [sq_nonneg m.ab, mul_nonpos_of_nonneg_of_nonpos diag.le h]

private theorem rayNorm_pos (m : Sym2) (positive : positiveDefinite m) (s : Split) :
    0 < bilinear m (ray s) (ray s) := by
  have aPos : 0 < m.aa := positive.1
  have bPos := positive_bb m positive
  have nonzero : 0 < determinant m := positive.2
  fin_cases s <;> simp [ray, bilinear]
  · have product : 0 < m.aa * (m.aa + 2 * m.ab + m.bb) := by
      unfold determinant at nonzero
      nlinarith [sq_nonneg (m.aa + m.ab)]
    have claim : 0 < m.aa + 2 * m.ab + m.bb := pos_of_mul_pos_right product aPos.le
    linarith
  · simpa using aPos
  · simpa using bPos

theorem profiled_nonnegative_internal_fit (m : Sym2) (positive : positiveDefinite m)
    (x : V2) (s : Split) :
    0 ≤ varFitInternal m x s ∧
    (∀ t : ℝ, 0 ≤ t → profile m x s (varFitInternal m x s) ≤ profile m x s t) ∧
    profile m x s (varFitInternal m x s) = bilinear m x x - improvement m x s := by
  let a := bilinear m (ray s) (ray s)
  let b := bilinear m (ray s) x
  let c := bilinear m x x
  have aPos : 0 < a := rayNorm_pos m positive s
  have fit : varFitInternal m x s = max 0 b / (2 * a) := rfl
  have expanded (t : ℝ) : profile m x s t = c - 4 * t * b + 4 * t ^ 2 * a := by
    simp [profile, a, b, c, bilinear, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨by rw [fit]; positivity, ?_, ?_⟩
  · intro t nonnegative
    rw [expanded, expanded, fit]
    by_cases bNonnegative : 0 ≤ b
    · rw [max_eq_right bNonnegative]
      have exactSquare :
          c - 4 * t * b + 4 * t ^ 2 * a -
            (c - 4 * (b / (2 * a)) * b + 4 * (b / (2 * a)) ^ 2 * a) =
              4 * a * (t - b / (2 * a)) ^ 2 := by
        field_simp [aPos.ne']
        ring
      have nonneg : 0 ≤ 4 * a * (t - b / (2 * a)) ^ 2 := by positivity
      linarith
    · rw [max_eq_left (le_of_not_ge bNonnegative)]
      simp only [zero_div, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, add_zero]
      have sign := mul_nonpos_of_nonneg_of_nonpos nonnegative (le_of_not_ge bNonnegative)
      have quad : 0 ≤ t ^ 2 * a := by positivity
      linarith
  · rw [expanded, fit]
    change c - 4 * (max 0 b / (2 * a)) * b + 4 * (max 0 b / (2 * a)) ^ 2 * a =
      c - (max 0 b) ^ 2 / a
    by_cases bNonnegative : 0 ≤ b
    · rw [max_eq_right bNonnegative]
      field_simp [aPos.ne']
      ring
    · simp [max_eq_left (le_of_not_ge bNonnegative)]

theorem common_star_edges_vanish_under_contrasts (w : Fin 4 → ℝ) :
    contrasts (oppositeSums (starX w)) = 0 := by
  funext i
  fin_cases i <;> simp [contrasts, oppositeSums, starX, pairLeaves] <;> ring

private theorem bilinear_add_right (m : Sym2) (u v w : V2) :
    bilinear m u (v + w) = bilinear m u v + bilinear m u w := by
  simp [bilinear, Pi.add_apply]
  ring

private theorem bilinear_neg_right (m : Sym2) (u v : V2) :
    bilinear m u (-v) = -bilinear m u v := by
  simp [bilinear, Pi.neg_apply]
  ring

private theorem bilinear_swap (m : Sym2) (u v : V2) : bilinear m u v = bilinear m v u := by
  unfold bilinear
  ring

private theorem bilinear_smul_right (m : Sym2) (u v : V2) (c : ℝ) :
    bilinear m u (c • v) = c * bilinear m u v := by
  simp [bilinear, Pi.smul_apply, smul_eq_mul]
  ring

/-- Any two distinct quartet rays have unit absolute determinant. -/
private theorem rayGram_det (m : Sym2) (i j : Split) (distinct : i ≠ j) :
    bilinear m (ray i) (ray i) * bilinear m (ray j) (ray j) -
      (bilinear m (ray i) (ray j)) ^ 2 = determinant m := by
  fin_cases i <;> fin_cases j <;> norm_num [ray, bilinear, determinant] at * <;> ring

private theorem third_ray (i j k : Split) (distinct : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    ray i + ray j = -ray k := by
  funext a
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at *
  all_goals
    fin_cases a <;> norm_num [ray, Pi.add_apply, Pi.neg_apply]

private theorem bionj_at_bisector (i j : Split) (distinct : i ≠ j) :
    bnWinner (ray i + ray j) j := by
  intro t
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    norm_num [centeredOppositions, ray, Pi.add_apply] at *

private theorem bionj_beyond_bisector (i j : Split) (distinct : i ≠ j) (eps : ℝ)
    (epsPos : 0 < eps) : uniqueBionj (ray i + (1 + eps) • ray j) j := by
  intro t different
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    norm_num [centeredOppositions, ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at * <;>
    linarith

/-- Compare the two standardized scores at a bisector by squaring their positive
parts. The difference after clearing denominators is the norm difference times
the strictly positive Gram determinant. -/
private theorem gls_at_bisector (m : Sym2) (positive : positiveDefinite m) (i j : Split)
    (longer : bilinear m (ray j) (ray j) < bilinear m (ray i) (ray i)) :
    uniqueGls m (ray i + ray j) i := by
  have different : i ≠ j := fun eq => by simp [eq] at longer
  let a := bilinear m (ray i) (ray i)
  let b := bilinear m (ray j) (ray j)
  let c := bilinear m (ray i) (ray j)
  have aPos : 0 < a := rayNorm_pos m positive i
  have bPos : 0 < b := rayNorm_pos m positive j
  have gap : b < a := longer
  have gram : 0 < a * b - c ^ 2 := (rayGram_det m i j different).symm ▸ positive.2
  have lead : 0 < a + c := by
    by_contra! bad
    have negC : 0 ≤ -c := by linarith
    have squares := (sq_le_sq₀ aPos.le negC).mpr (show a ≤ -c by linarith)
    nlinarith [mul_pos aPos (sub_pos.mpr gap)]
  have leftLinear : bilinear m (ray i) (ray i + ray j) = a + c := bilinear_add_right _ _ _ _
  have rightLinear : bilinear m (ray j) (ray i + ray j) = b + c := by
    rw [bilinear_add_right, bilinear_swap m (ray j) (ray i)]
    dsimp only [b, c]
    ring
  have leftScore : improvement m (ray i + ray j) i = (a + c) ^ 2 / a := by
    unfold improvement
    rw [leftLinear, max_eq_right lead.le]
  have winner : 0 < improvement m (ray i + ray j) i := by
    rw [leftScore]
    positivity
  intro k ki
  by_cases kj : k = j
  · subst k
    unfold improvement at ⊢
    rw [leftLinear, rightLinear, max_eq_right lead.le]
    change (max 0 (b + c)) ^ 2 / b < (a + c) ^ 2 / a
    by_cases otherNonpos : b + c ≤ 0
    · rw [max_eq_left otherNonpos]
      simpa [leftScore] using winner
    · rw [max_eq_right (le_of_not_ge otherNonpos)]
      apply (div_lt_div_iff₀ bPos aPos).mpr
      have product := mul_pos (sub_pos.mpr gap) gram
      have factor : (a + c) ^ 2 * b - (b + c) ^ 2 * a = (a - b) * (a * b - c ^ 2) := by ring
      rw [← factor] at product
      linarith
  · have lastNegative : bilinear m (ray k) (ray i + ray j) < 0 := by
      rw [third_ray i j k different ki kj, bilinear_neg_right]
      simpa using rayNorm_pos m positive k
    have noImprovement : improvement m (ray i + ray j) k = 0 := by
      simp [improvement, max_eq_left lastNegative.le]
    rwa [noImprovement]

private theorem perturbation_continuous (m : Sym2) (i j s : Split) :
    Continuous (fun eps : ℝ => improvement m (ray i + (1 + eps) • ray j) s) := by
  unfold improvement
  simp only [bilinear_add_right, bilinear_smul_right]
  fun_prop

theorem unequal_norms_yield_strict_disagreement_near_bisector (m : Sym2)
    (positive : positiveDefinite m) (i j : Split)
    (longer : bilinear m (ray j) (ray j) < bilinear m (ray i) (ray i)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ eps : ℝ, 0 < eps → eps < delta →
      let x := ray i + (1 + eps) • ray j
      uniqueBionj x j ∧ uniqueGls m x i := by
  have distinct : i ≠ j := fun eq => by simp [eq] at longer
  have winner := gls_at_bisector m positive i j longer
  have eventual : ∀ᶠ eps : ℝ in nhds 0, uniqueGls m (ray i + (1 + eps) • ray j) i := by
    unfold uniqueGls
    apply Filter.eventually_all.mpr
    intro k
    by_cases different : k ≠ i
    · have base := winner k different
      have persistent := (perturbation_continuous m i j k).continuousAt.eventually_lt
        (perturbation_continuous m i j i).continuousAt
        (by simpa using base : improvement m (ray i + (1 + (0 : ℝ)) • ray j) k <
          improvement m (ray i + (1 + (0 : ℝ)) • ray j) i)
      exact persistent.mono (fun _ inequality _ => inequality)
    · exact Filter.Eventually.of_forall (fun _ h => (different h).elim)
  obtain ⟨delta, positiveDelta, persists⟩ := Metric.eventually_nhds_iff.mp eventual
  refine ⟨delta, positiveDelta, ?_⟩
  intro eps epsPos epsSmall
  exact ⟨bionj_beyond_bisector i j distinct eps epsPos,
    persists (by simpa [Real.dist_eq, abs_of_pos epsPos] using epsSmall)⟩

private theorem inverse_pos (C : Sym2) (positive : positiveDefinite C) :
    positiveDefinite (inverse C) := by
  have det : 0 < determinant C := positive.2
  refine ⟨div_pos (positive_bb C positive) det, ?_⟩
  have formula : determinant (inverse C) = 1 / determinant C := by
    let d := determinant C
    have nonzero : d ≠ 0 := det.ne'
    change (C.bb / d) * (C.aa / d) - (-C.ab / d) ^ 2 = 1 / d
    have numerator : C.bb * C.aa - (-C.ab) ^ 2 = d := by
      dsimp [d, determinant]
      ring
    calc
      _ = (C.bb * C.aa - (-C.ab) ^ 2) / d ^ 2 := by
        field_simp [nonzero]
      _ = _ := by rw [numerator]; field_simp [nonzero]
  rw [formula]
  exact div_pos zero_lt_one det

private theorem covariance_from_equal_ray_norms (C : Sym2) (positive : positiveDefinite C)
    (equal : ∀ i j, bilinear (inverse C) (ray i) (ray i) = bilinear (inverse C) (ray j) (ray j)) :
    ∃ scale : ℝ, 0 < scale ∧ C = naturalCovariance scale := by
  have det : determinant C ≠ 0 := positive.2.ne'
  have edgeNorm := equal 1 2
  simp [bilinear, inverse, ray] at edgeNorm
  field_simp [det] at edgeNorm
  have sameNorm := equal 0 1
  simp [bilinear, inverse, ray] at sameNorm
  field_simp [det] at sameNorm
  have double : C.aa = 2 * C.ab := by linarith
  have diag : 0 < C.aa := positive.1
  refine ⟨C.ab, by linarith, ?_⟩
  cases C
  simp only [naturalCovariance, Sym2.mk.injEq] at *
  exact ⟨double, True.intro, by linarith⟩

private theorem max_zero_preserves_winners (scores : Split → ℝ) (zeroSum : ∑ s, scores s = 0)
    (s : Split) :
    (∀ t, max 0 (scores t) ≤ max 0 (scores s)) ↔ (∀ t, scores t ≤ scores s) := by
  constructor
  · intro best
    have nonneg : 0 ≤ scores s := by
      by_contra! neg
      have every (t : Split) : scores t ≤ 0 := by
        simpa [max_eq_left neg.le] using (le_max_right 0 (scores t)).trans (best t)
      have negative := Finset.sum_neg' (s := Finset.univ) (fun t _ => every t)
        ⟨s, Finset.mem_univ s, neg⟩
      linarith
    intro t
    simpa [max_eq_right nonneg] using (le_max_right 0 (scores t)).trans (best t)
  · intro best t
    exact max_le_max le_rfl (best t)

private theorem agreement_at_natural_covariance (c : ℝ) (cPos : 0 < c) (x : V2) (s : Split) :
    bnWinner x s ↔ glsWinner (inverse (naturalCovariance c)) x s := by
  let l := 1 / (3 * c)
  have lPos : 0 < l := by dsimp [l]; positivity
  let m := inverse (naturalCovariance c)
  have mShape : m = ⟨2*l, -l, 2*l⟩ := by
    dsimp [m, inverse, determinant, naturalCovariance, l]
    congr 1 <;> field_simp [cPos.ne'] <;> ring
  let raw : Split → ℝ := fun t => bilinear m (ray t) x
  have rawShape (t : Split) : raw t = l * (x 0 + x 1 - 3 * centeredOppositions x t) := by
    dsimp only [raw]
    rw [mShape]
    fin_cases t <;> simp [bilinear, ray, centeredOppositions] <;> ring
  have sumZero : ∑ t, raw t = 0 := by
    simp [Fin.sum_univ_succ, rawShape, centeredOppositions]
    ring
  have normShape (t : Split) : bilinear m (ray t) (ray t) = 2 * l := by
    rw [mShape]
    fin_cases t
    · simp [bilinear, ray]
      ring
    · simp [bilinear, ray]
    · simp [bilinear, ray]
  have improvementShape (t : Split) : improvement m x t = (max 0 (raw t)) ^ 2 / (2 * l) := by
    unfold improvement
    rw [normShape]
  have positiveNorm : 0 < 2 * l := by positivity
  have glsOrdering :
      glsWinner m x s ↔ ∀ t, max 0 (raw t) ≤ max 0 (raw s) := by
    unfold glsWinner
    simp only [improvementShape, div_le_div_iff_of_pos_right positiveNorm,
      sq_le_sq₀ (le_max_left 0 (raw _)) (le_max_left 0 (raw s))]
  change bnWinner x s ↔ glsWinner m x s
  rw [glsOrdering, max_zero_preserves_winners raw sumZero s]
  unfold bnWinner
  simp only [rawShape, mul_le_mul_iff_right₀ lPos]
  constructor <;> intro best t <;> have := best t <;> linarith

theorem split_agreement_for_every_observation_iff_isotropy (C : Sym2)
    (positive : positiveDefinite C) :
    (∀ x s, bnWinner x s ↔ glsWinner (inverse C) x s) ↔
      ∃ scale : ℝ, 0 < scale ∧ C = naturalCovariance scale := by
  constructor
  · intro agree
    apply covariance_from_equal_ray_norms C positive
    let m := inverse C
    have impossible (i j : Split) (longer : bilinear m (ray j) (ray j) < bilinear m (ray i) (ray i)) :
        False := by
      let x := ray i + ray j
      have distinct : j ≠ i := fun eq => (by simp [eq] at longer)
      have gls := gls_at_bisector m (inverse_pos C positive) i j longer
      have same := (agree x j).mp (bionj_at_bisector i j distinct.symm)
      exact (not_lt_of_ge (same i)) (gls j distinct)
    intro i j
    exact le_antisymm (le_of_not_gt (impossible i j)) (le_of_not_gt (impossible j i))
  · rintro ⟨scale, scalePos, rfl⟩ x s
    exact agreement_at_natural_covariance scale scalePos x s

private theorem centered_smul (x : V2) (c : ℝ) (s : Split) :
    centeredOppositions (c • x) s = c * centeredOppositions x s := by
  fin_cases s <;> simp [centeredOppositions, Pi.smul_apply, smul_eq_mul]

private theorem uniqueBionj_smul (x : V2) (s : Split) (c : ℝ) (positive : 0 < c)
    (wins : uniqueBionj x s) : uniqueBionj (c • x) s := by
  intro t ne
  rw [centered_smul, centered_smul]
  exact mul_lt_mul_of_pos_left (wins t ne) positive

private theorem improvement_smul (m : Sym2) (x : V2) (s : Split) (c : ℝ) (nonneg : 0 ≤ c) :
    improvement m (c • x) s = c ^ 2 * improvement m x s := by
  have scaled : max 0 (c * bilinear m (ray s) x) = c * max 0 (bilinear m (ray s) x) := by
    simpa using (mul_max_of_nonneg 0 (bilinear m (ray s) x) nonneg).symm
  rw [improvement, bilinear_smul_right, scaled, mul_pow, improvement, mul_div_assoc]

private theorem uniqueGls_smul (m : Sym2) (x : V2) (s : Split) (c : ℝ) (positive : 0 < c)
    (wins : uniqueGls m x s) : uniqueGls m (c • x) s := by
  intro t ne
  rw [improvement_smul _ _ _ _ positive.le, improvement_smul _ _ _ _ positive.le]
  exact mul_lt_mul_of_pos_left (wins t ne) (by positivity)

theorem anisotropy_yields_disagreement_at_arbitrary_small_scale (C : Sym2)
    (positive : positiveDefinite C) (anisotropic : ¬ ∃ c : ℝ, 0 < c ∧ C = naturalCovariance c)
    (radius : ℝ) (positiveRadius : 0 < radius) :
    ∃ x : V2, (∀ i, |x i| < radius) ∧
      ∃ a b : Split, a ≠ b ∧ uniqueBionj x a ∧ uniqueGls (inverse C) x b := by
  let m := inverse C
  have gap : ∃ i j : Split, bilinear m (ray j) (ray j) < bilinear m (ray i) (ray i) := by
    by_contra! noGap
    exact anisotropic (covariance_from_equal_ray_norms C positive
      (fun i j => le_antisymm (noGap i j) (noGap j i)))
  obtain ⟨i, j, longer⟩ := gap
  obtain ⟨delta, deltaPos, neighborhood⟩ :=
    unequal_norms_yield_strict_disagreement_near_bisector m (inverse_pos C positive) i j longer
  let eps := delta / 2
  let small := ray i + (1 + eps) • ray j
  have distinct : j ≠ i := fun eq => (by simp [eq] at longer)
  have ⟨bionj, gls⟩ := neighborhood eps (by dsimp [eps]; positivity)
    (by dsimp [eps]; linarith)
  let width := max |small 0| |small 1|
  have widthNonneg : 0 ≤ width := (abs_nonneg (small 0)).trans (le_max_left _ _)
  let c := radius / (width + 1)
  have cPos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c • small, ?_, j, i, distinct, uniqueBionj_smul small j c cPos bionj,
    uniqueGls_smul m small i c cPos gls⟩
  intro t
  have coordBound : |small t| ≤ width := by
    fin_cases t
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc
    |(c • small) t| = c * |small t| := by simp [Pi.smul_apply, smul_eq_mul, abs_mul, cPos.le]
    _ ≤ c * width := mul_le_mul_of_nonneg_left coordBound cPos.le
    _ < c * (width + 1) := mul_lt_mul_of_pos_left (by linarith) cPos
    _ = radius := by dsimp only [c]; field_simp [(show width + 1 ≠ 0 by positivity)]

theorem corrected_star_contrast_covariance (q : Fin 4 → ℝ) :
    let v1 := q 0 * q 1 + q 2 * q 3
    let v2 := q 0 * q 2 + q 1 * q 3
    let v3 := q 0 * q 3 + q 1 * q 2
    projected (starCovariance q) = ⟨v1 + v2, v1, v1 + v3⟩ := by
  dsimp only [projected]
  congr 1 <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, contrastMatrix, starCovariance, hasLeaf,
      pairLeaves, Fin.sum_univ_succ] <;> ring

private theorem equal_star_products_iff (q : Fin 4 → ℝ) :
    (q 0 * q 1 + q 2 * q 3 = q 0 * q 2 + q 1 * q 3 ∧
      q 0 * q 1 + q 2 * q 3 = q 0 * q 3 + q 1 * q 2) ↔ threeEqual q := by
  constructor
  · rintro ⟨equal12, equal13⟩
    have factor12 : (q 0 - q 3) * (q 1 - q 2) = 0 := by linarith [show
      (q 0 - q 3) * (q 1 - q 2) =
        (q 0 * q 1 + q 2 * q 3) - (q 0 * q 2 + q 1 * q 3) by ring]
    have factor13 : (q 0 - q 2) * (q 1 - q 3) = 0 := by linarith [show
      (q 0 - q 2) * (q 1 - q 3) =
        (q 0 * q 1 + q 2 * q 3) - (q 0 * q 3 + q 1 * q 2) by ring]
    rcases mul_eq_zero.mp factor12 with h03 | h12 <;> rcases mul_eq_zero.mp factor13 with h02 | h13
    · have h03 := sub_eq_zero.mp h03
      have h02 := sub_eq_zero.mp h02
      exact ⟨2, 0, 3, by decide, by decide, by decide, h02.symm, h03⟩
    · have h03 := sub_eq_zero.mp h03
      have h13 := sub_eq_zero.mp h13
      exact ⟨0, 3, 1, by decide, by decide, by decide, h03, h13.symm⟩
    · have h12 := sub_eq_zero.mp h12
      have h02 := sub_eq_zero.mp h02
      exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h12.symm⟩
    · have h12 := sub_eq_zero.mp h12
      have h13 := sub_eq_zero.mp h13
      exact ⟨2, 1, 3, by decide, by decide, by decide, h12.symm, h13⟩
  · rintro ⟨i, j, k, ij, ik, jk, eqIJ, eqJK⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at *
    all_goals
      constructor <;> simp only [eqIJ, eqJK] <;> ring

theorem binary_star_agreement_iff_three_equal (q : Fin 4 → ℝ) (hq : ∀ i, 0 < q i) :
    (∀ x s, bnWinner x s ↔ glsWinner (inverse (projected (starCovariance q))) x s) ↔
      threeEqual q := by
  let v1 := q 0 * q 1 + q 2 * q 3
  let v2 := q 0 * q 2 + q 1 * q 3
  let v3 := q 0 * q 3 + q 1 * q 2
  let C := projected (starCovariance q)
  have pos1 : 0 < v1 := add_pos (mul_pos (hq 0) (hq 1)) (mul_pos (hq 2) (hq 3))
  have pos2 : 0 < v2 := add_pos (mul_pos (hq 0) (hq 2)) (mul_pos (hq 1) (hq 3))
  have pos3 : 0 < v3 := add_pos (mul_pos (hq 0) (hq 3)) (mul_pos (hq 1) (hq 2))
  have formula : C = ⟨v1 + v2, v1, v1 + v3⟩ := corrected_star_contrast_covariance q
  have positive : positiveDefinite C := by
    rw [formula]
    constructor
    · exact add_pos pos1 pos2
    · change 0 < (v1 + v2) * (v1 + v3) - v1 ^ 2
      nlinarith [mul_pos pos1 pos2, mul_pos pos1 pos3, mul_pos pos2 pos3]
  change (∀ x s, bnWinner x s ↔ glsWinner (inverse C) x s) ↔ threeEqual q
  rw [split_agreement_for_every_observation_iff_isotropy C positive]
  have criterion : (v1 = v2 ∧ v1 = v3) ↔ threeEqual q := equal_star_products_iff q
  rw [← criterion]
  constructor
  · rintro ⟨scale, _, natural⟩
    rw [formula] at natural
    simp only [naturalCovariance, Sym2.mk.injEq] at natural
    exact ⟨by linarith [natural.1, natural.2.1], by linarith [natural.2.1, natural.2.2]⟩
  · rintro ⟨eq12, eq13⟩
    refine ⟨v1, pos1, ?_⟩
    rw [formula, ← eq12, ← eq13]
    unfold naturalCovariance
    congr 1 <;> ring

theorem rational_metric_yields_strict_disagreement :
    let x := contrasts (oppositeSums exampleY)
    uniqueBionj x 0 ∧ uniqueGls exampleM x 1 ∧
    (fun s => profile exampleM x s (varFitInternal exampleM x s)) =
      ![1, 49/50, 555/386] ∧ varFitInternal exampleM x 1 = 47/25 := by
  have precision : exampleM = ⟨25/772, -17/772, 27/772⟩ := by
    unfold exampleM
    rw [corrected_star_contrast_covariance]
    norm_num [inverse, determinant]
  have observation : contrasts (oppositeSums exampleY) = ![1, 7] := by
    funext i
    fin_cases i <;> norm_num [contrasts, oppositeSums, exampleY]
  dsimp only
  rw [observation, precision]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t different
    fin_cases t <;> norm_num [centeredOppositions] at *
  · intro t different
    fin_cases t <;> norm_num [improvement, bilinear, ray, max_def] at *
  · funext t
    fin_cases t <;>
      norm_num [profile, varFitInternal, bilinear, ray, max_def, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
  · norm_num [varFitInternal, bilinear, ray, max_def]

end BionjQuartetGlsChallenge
