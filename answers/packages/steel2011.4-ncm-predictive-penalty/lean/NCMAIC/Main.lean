module

public import NCMAIC.Defs

public section

open scoped BigOperators ENNReal

namespace NCMAIC

private def expectation {α : Type} [Fintype α] (p f : α → ℝ) : ℝ :=
  ∑ x, p x * f x

private def pairExpectation {α : Type} [Fintype α] (p : α → ℝ) (f : α → α → ℝ) : ℝ :=
  ∑ x, ∑ y, (p x * p y) * f x y

private theorem pair_add {α : Type} [Fintype α] (p : α → ℝ) (f g : α → α → ℝ) :
    pairExpectation p (fun x y => f x y + g x y) =
      pairExpectation p f + pairExpectation p g := by
  simp only [pairExpectation, mul_add, Finset.sum_add_distrib]

private theorem pair_sub {α : Type} [Fintype α] (p : α → ℝ) (f g : α → α → ℝ) :
    pairExpectation p (fun x y => f x y - g x y) =
      pairExpectation p f - pairExpectation p g := by
  simp only [pairExpectation, mul_sub, Finset.sum_sub_distrib]

private theorem pair_scale {α : Type} [Fintype α] (p : α → ℝ) (c : ℝ) (f : α → α → ℝ) :
    pairExpectation p (fun x y => c * f x y) = c * pairExpectation p f := by
  unfold pairExpectation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem pair_swap {α : Type} [Fintype α] (p : α → ℝ) (f : α → α → ℝ) :
    pairExpectation p (fun x y => f y x) = pairExpectation p f := by
  unfold pairExpectation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem pair_separate {α : Type} [Fintype α] (p f g : α → ℝ) :
    pairExpectation p (fun x y => f x * g y) = expectation p f * expectation p g := by
  unfold pairExpectation expectation
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem pair_first {α : Type} [Fintype α] (p f : α → ℝ) (hp : IsProbability p) :
    pairExpectation p (fun x _ => f x) = expectation p f := by
  have h := pair_separate p f (fun _ => 1)
  simpa [expectation, hp.2] using h

private theorem pair_second {α : Type} [Fintype α] (p f : α → ℝ) (hp : IsProbability p) :
    pairExpectation p (fun _ y => f y) = expectation p f := by
  rw [pair_swap p (fun x _ => f x), pair_first p f hp]

theorem paired_cross_score {α : Type} (q : α → α → ℝ) (x y : α) :
    pairedTraining q x y + pairedCorrection q x y =
      -(Real.log (q x y) + Real.log (q y x))/2 := by
  unfold pairedTraining pairedCorrection
  ring

theorem paired_unbiased {α : Type} [Fintype α] (p : α → ℝ) (q : α → α → ℝ)
    (hp : IsProbability p) (_hq : ∀ x y, 0 < q x y) :
    (∑ x : α, ∑ y : α, p x * p y * pairedCorrection q x y) =
      replicateRisk p q - training p q := by
  let loss (x y : α) := -Real.log (q x y)
  change pairExpectation p (pairedCorrection q) =
    pairExpectation p loss - expectation p (fun x => loss x x)
  have expand : pairedCorrection q = fun x y =>
      (1/2 : ℝ) * ((loss x y + loss y x) - (loss x x + loss y y)) := by
    funext x y
    unfold pairedCorrection loss
    ring
  rw [expand, pair_scale, pair_sub, pair_add, pair_add, pair_swap p loss,
    pair_first p (fun x => loss x x) hp, pair_second p (fun x => loss x x) hp]
  ring

theorem risk_infinite_of_zero {α : Type} [Fintype α] (p : α → ℝ) (fit : α → α → ℝ)
    (x y : α) (hx : 0 < p x) (hy : 0 < p y) (hzero : fit x y = 0) :
    extendedRisk p fit = ⊤ := by
  classical
  unfold extendedRisk
  apply ENNReal.sum_eq_top.mpr
  refine ⟨x, Finset.mem_univ x, ENNReal.sum_eq_top.mpr ⟨y, Finset.mem_univ y, ?_⟩⟩
  have hweight : ENNReal.ofReal (p x * p y) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hx hy)).ne'
  simp [extendedLoss, hzero, hweight]

private theorem expectation_affine {α : Type} [Fintype α] (a b : α → ℝ) (t : ℝ) (f : α → ℝ) :
    expectation (affine a b t) f = expectation a f + t * expectation b f := by
  simp only [expectation, affine, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

private theorem optimism_covariance {α : Type} [Fintype α] (a b p : α → ℝ) (lo hi : ℝ)
    (hp : IsProbability p) :
    replicateRisk p (affineFit a b lo hi) - training p (affineFit a b lo hi) =
      expectation p (fun x => positiveIndicator b x * logGap a b lo hi x) -
        expectation p (positiveIndicator b) * expectation p (logGap a b lo hi) := by
  let baseLoss (y : α) := -Real.log (affine a b lo y)
  have expand (x y : α) : -Real.log (affineFit a b lo hi x y) =
      baseLoss y - positiveIndicator b x * logGap a b lo hi y := by
    by_cases h : 0 < b x
    · simp [baseLoss, affineFit, positiveIndicator, logGap, h]; ring
    · simp [baseLoss, affineFit, positiveIndicator, logGap, h]
  change pairExpectation p (fun x y => -Real.log (affineFit a b lo hi x y)) -
    expectation p (fun x => -Real.log (affineFit a b lo hi x x)) = _
  simp_rw [expand]
  rw [pair_sub, pair_second p baseLoss hp, pair_separate]
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem positive_slopes {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0) : 0 < slopePlus b ∧ 0 < slopeLog a b lo hi := by
  have lo_mem : lo ∈ Set.Icc lo hi := ⟨le_rfl, hb.le⟩
  have hi_mem : hi ∈ Set.Icc lo hi := ⟨hb.le, le_rfl⟩
  have mass (t : ℝ) (ht : t ∈ Set.Icc lo hi) : (∑ x, a x) + t * (∑ x, b x) = 1 := by
    simpa [affine, Finset.sum_add_distrib, ← Finset.mul_sum] using (hprob t ht).2
  have bzero : (∑ x, b x) = 0 := by
    have h : (hi - lo) * (∑ x, b x) = 0 := by linarith [mass lo lo_mem, mass hi hi_mem]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb.ne')
  obtain ⟨w, hw⟩ := hnonzero
  have pos : ∃ x : α, 0 < b x := by
    by_contra! hall
    have hsum : (∑ x : α, -b x) = 0 := by simp [bzero]
    have nonneg (x : α) (_ : x ∈ (Finset.univ : Finset α)) : 0 ≤ -b x := neg_nonneg.mpr (hall x)
    have h := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hsum w (Finset.mem_univ w)
    exact hw (neg_eq_zero.mp h)
  obtain ⟨v, hv⟩ := pos
  constructor
  · unfold slopePlus
    refine Finset.sum_pos' ?_ ⟨v, Finset.mem_univ v, ?_⟩
    · intro x _
      by_cases h : 0 < b x
      · simp [positiveIndicator, h, h.le]
      · simp [positiveIndicator, h]
    · simp [positiveIndicator, hv]
  · have term (x : α) (hx : b x ≠ 0) : 0 < b x * logGap a b lo hi x := by
      rcases lt_or_gt_of_ne hx with hneg | hpos'
      · have less : affine a b hi x < affine a b lo x := by
          unfold affine
          nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hb) hneg]
        exact mul_pos_of_neg_of_neg hneg
          (sub_neg.mpr (Real.log_lt_log (hpos hi hi_mem x) less))
      · have less : affine a b lo x < affine a b hi x := by
          unfold affine
          nlinarith [mul_pos (sub_pos.mpr hb) hpos']
        exact mul_pos hpos' (sub_pos.mpr (Real.log_lt_log (hpos lo lo_mem x) less))
    unfold slopeLog
    refine Finset.sum_pos' ?_ ⟨w, Finset.mem_univ w, term w hw⟩
    intro x _
    by_cases h : b x = 0
    · simp [h]
    · exact (term x h).le

theorem optimism_quadratic {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0) :
    0 < slopePlus b * slopeLog a b lo hi ∧
      ∃ u v : ℝ, ∀ t ∈ Set.Icc lo hi,
        replicateRisk (affine a b t) (affineFit a b lo hi) -
          training (affine a b t) (affineFit a b lo hi) =
        u + v*t - (slopePlus b * slopeLog a b lo hi)*t^2 := by
  obtain ⟨hleft, hright⟩ := positive_slopes a b lo hi hb hprob hpos hnonzero
  let i := positiveIndicator b
  let g := logGap a b lo hi
  let ig (x : α) := i x * g x
  refine ⟨mul_pos hleft hright, expectation a ig - expectation a i * expectation a g,
    expectation b ig - expectation a i * expectation b g - expectation b i * expectation a g, ?_⟩
  intro t ht
  rw [optimism_covariance a b _ lo hi (hprob t ht)]
  change expectation (affine a b t) ig - expectation (affine a b t) i *
    expectation (affine a b t) g = _
  simp only [expectation_affine]
  have arrow : slopePlus b = expectation b i := by simp [slopePlus, expectation, i, mul_comm]
  rw [arrow]
  change _ = _ - (expectation b i * expectation b g) * t^2
  ring

theorem independent_symmetric_prior_training {α : Type} {n : ℕ}
    (a b : α → ℝ) (mid width : ℝ) (data : Fin n → α) :
    (∑ choice : Fin n → Bool, ∏ i,
        (1 / 2 : ℝ) * affine a b (if choice i then mid + width else mid - width) (data i)) =
      ∏ i, affine a b mid (data i) := by
  let f (i : Fin n) (bit : Bool) :=
    (1 / 2 : ℝ) * affine a b (if bit then mid + width else mid - width) (data i)
  change (∑ choice : Fin n → Bool, ∏ i, f i (choice i)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [f, affine]; ring

theorem midpoint_predictive_risk_gap {α : Type} [Fintype α] (a b : α → ℝ)
    (lo hi : ℝ) (hb : lo < hi)
    (hprob : ∀ t ∈ Set.Icc lo hi, IsProbability (affine a b t))
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ x, 0 < affine a b t x)
    (hnonzero : ∃ x, b x ≠ 0)
    (mid width : ℝ) (hwidth : 0 < width)
    (hmid : mid ∈ Set.Icc lo hi) (hleft : mid - width ∈ Set.Icc lo hi)
    (hright : mid + width ∈ Set.Icc lo hi) :
    let R := fun t => replicateRisk (affine a b t) (affineFit a b lo hi)
    R mid - (R (mid - width) + R (mid + width)) / 2 =
      (slopePlus b * slopeLog a b lo hi) * width^2 ∧
    0 < (slopePlus b * slopeLog a b lo hi) * width^2 := by
  obtain ⟨hcoeff, u, v, h⟩ := optimism_quadratic a b lo hi hb hprob hpos hnonzero
  let loss (x : α) := -Real.log (affineFit a b lo hi x x)
  have risk (t : ℝ) (ht : t ∈ Set.Icc lo hi) :
      replicateRisk (affine a b t) (affineFit a b lo hi) =
        u + v*t - (slopePlus b * slopeLog a b lo hi)*t^2 + expectation a loss +
          t * expectation b loss := by
    have ht' := h t ht
    change _ - expectation (affine a b t) loss = _ at ht'
    rw [expectation_affine] at ht'
    linarith
  dsimp only
  constructor
  · rw [risk mid hmid, risk (mid - width) hleft, risk (mid + width) hright]
    ring
  · exact mul_pos hcoeff (pow_pos hwidth _)

theorem affine_endpoint_fit {α : Type} (a b : α → ℝ) (lo hi : ℝ) (hle : lo ≤ hi)
    (x : α) : IsFit (affine a b) (fun t => t ∈ Set.Icc lo hi) x
      (if 0 < b x then hi else lo) := by
  by_cases h : 0 < b x
  · simp only [ite_eq_left h]
    refine ⟨⟨hle, le_rfl⟩, ?_⟩
    intro t ht
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 h.le)
  · simp only [ite_eq_right h]
    refine ⟨⟨le_rfl, hle⟩, ?_⟩
    intro t ht
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right ht.1 (le_of_not_gt h))

theorem constant_fidelity_eq_one_of_pair_bounds {r : ℕ} (hr : 2 ≤ r) (a : Fin r)
    (mass x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hmax : 1 / (r : ℝ) ≤ mass)
    (hbound : mass ≤ (1 / (r : ℝ)) * transition r (x*y) a a) : x = 1 := by
  have rone : 1 < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  have rinv : 0 < 1 / (r : ℝ) := one_div_pos.mpr (by linarith)
  have ht : 1 ≤ transition r (x*y) a a := by
    by_contra! h
    have key := mul_lt_mul_of_pos_left h rinv
    rw [mul_one] at key
    exact (not_lt_of_ge (hmax.trans hbound)) key
  have prod_le : x*y ≤ x := mul_le_of_le_one_right hx.1 hy.2
  by_contra! h
  have xlt : x < 1 := lt_of_le_of_ne hx.2 h
  have gap : 0 < 1 - x*y := by linarith
  have more : (1 - x*y) / (r : ℝ) < 1 - x*y := by
    apply (div_lt_iff₀ (by linarith : 0 < (r : ℝ))).mpr
    nlinarith [mul_pos gap (sub_pos.mpr rone)]
  simp [transition] at ht
  linarith

theorem transition_comp {r : ℕ} (hr : 0 < r) (x y : ℝ) (a b : Fin r) :
    (∑ c : Fin r, transition r x a c * transition r y c b) = transition r (x*y) a b := by
  classical
  let ux := (1 - x) / (r : ℝ)
  let uy := (1 - y) / (r : ℝ)
  have term (c : Fin r) :
      transition r x a c * transition r y c b =
        ux * uy + (if c = b then ux * y else 0) + (if c = a then x * uy else 0) +
          (if a = b ∧ c = b then x * y else 0) := by
    by_cases hab : a = b
    · subst b
      by_cases hc : c = a
      · subst c
        simp [transition, ux, uy]; ring
      · simp [transition, ux, uy, hc, Ne.symm hc]
    · by_cases hca : c = a
      · subst c
        simp [transition, ux, uy, hab]; ring
      · by_cases hcb : c = b
        · subst c
          simp [transition, ux, uy, hab, hca]; ring
        · simp [transition, ux, uy, hab, hca, Ne.symm hca, hcb]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  by_cases hab : a = b
  · subst b
    simp only [term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [transition, ux, uy]
    field_simp
    ring
  · simp only [term, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hab, false_and, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, ite_false, add_zero]
    simp [transition, ux, uy, hab]
    field_simp
    ring

theorem paired_correction_nonnegative {α : Type} (q : α → α → ℝ) (x y : α)
    (hxy : 0 < q x y) (hyx : 0 < q y x)
    (hx : q y x ≤ q x x) (hy : q x y ≤ q y y) :
    0 ≤ pairedCorrection q x y := by
  unfold pairedCorrection
  linarith [Real.log_le_log hxy hy, Real.log_le_log hyx hx]

theorem absolute_risk_two_priors {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ) (w a : α → ℝ) (v b : β → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (heq : (∑ x, p x * w x) = ∑ y, q y * v y) :
    |(∑ x, p x * a x) - ∑ y, q y * b y| ≤
      (∑ x, p x * |w x - a x|) + ∑ y, q y * |v y - b y| := by
  classical
  have hfirst :
      |(∑ x, p x * w x) - ∑ x, p x * a x| ≤ ∑ x, p x * |w x - a x| := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (by simp [abs_mul, abs_of_nonneg, hp])
  have hsecond :
      |(∑ y, q y * v y) - ∑ y, q y * b y| ≤ ∑ y, q y * |v y - b y| := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (by simp [abs_mul, abs_of_nonneg, hq])
  calc
    _ = |((∑ x, p x * a x) - ∑ x, p x * w x) +
        ((∑ y, q y * v y) - ∑ y, q y * b y)| := by
      rw [← heq]
      congr 1
      ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_sub_comm (∑ x, p x * a x)]
      exact add_le_add hfirst hsecond

end NCMAIC
