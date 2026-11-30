import QuartetEvidence.Sequential

set_option autoImplicit false

noncomputable section

namespace QuartetEvidence

theorem low_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 0 < p.plus+p.minus) : Admissible (lowOracle p) := by
  rcases hp with ⟨⟨hpn, hmn, hzn, hsum⟩, hord, hface⟩
  have hden : p.plus+p.minus ≠ 0 := ne_of_gt hr
  have hb : (lowOracle p).plus + (lowOracle p).minus + 6*(lowOracle p).zero = 8 := by
    simp only [lowOracle]
    field_simp [hden]
    ring
  refine ⟨⟨div_nonneg (by positivity) hr.le,
    div_nonneg (by positivity) hr.le, by norm_num [lowOracle]⟩,
    by norm_num [lowOracle], le_of_eq hb, ?_⟩
  simp only [lowOracle]
  have hm : 2*p.minus/(p.plus+p.minus) ≤ 1 :=
    (div_le_one hr).2 (by linarith)
  linarith

theorem high_oracle_admissible (p : Triple) (hp : Alternative p)
    (hr : 1/4 ≤ p.plus+p.minus) : Admissible (highOracle p) := by
  rcases hp with ⟨⟨hpn, hmn, hzn, hsum⟩, hord, hface⟩
  have hm : p.minus ≤ 1/8 := by linarith
  simp only [Admissible, Nonnegative, highOracle]
  refine ⟨⟨by positivity, by positivity, by positivity⟩,
    by linarith, by linarith, by linarith⟩

theorem low_oracle_positive (p : Triple) (hp : Positive p) : Positive (lowOracle p) := by
  have hr : 0 < p.plus+p.minus := add_pos hp.1 hp.2.1
  exact ⟨div_pos (mul_pos (by norm_num) hp.1) hr,
    div_pos (mul_pos (by norm_num) hp.2.1) hr, by norm_num [lowOracle]⟩

theorem high_oracle_positive (p : Triple) (hp : Positive p) : Positive (highOracle p) := by
  exact ⟨mul_pos (by norm_num) hp.1, mul_pos (by norm_num) hp.2.1,
    div_pos (mul_pos (by norm_num) hp.2.2) (by norm_num)⟩

theorem log_tangent (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x/y-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rwa [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h

theorem growth_tangent (p e f : Triple) (hp : Law p)
    (he : Positive e) (hf : Positive f) :
    logGrowth p e - logGrowth p f ≤
      p.plus*(e.plus/f.plus-1) + p.minus*(e.minus/f.minus-1) +
        p.zero*(e.zero/f.zero-1) := by
  have h1 := mul_le_mul_of_nonneg_left (log_tangent _ _ he.1 hf.1) hp.1
  have h2 := mul_le_mul_of_nonneg_left (log_tangent _ _ he.2.1 hf.2.1) hp.2.1
  have h3 := mul_le_mul_of_nonneg_left (log_tangent _ _ he.2.2 hf.2.2) hp.2.2.1
  simp only [logGrowth]
  nlinarith only [h1, h2, h3]

theorem low_certificate (p e : Triple) (hp : Positive p) :
    p.plus*(e.plus/(lowOracle p).plus-1) +
    p.minus*(e.minus/(lowOracle p).minus-1) +
    p.zero*(e.zero/(lowOracle p).zero-1) =
      ((p.plus+p.minus)/2)*(e.plus+e.minus-2) + p.zero*(e.zero-1) := by
  have hp0 : p.plus ≠ 0 := ne_of_gt hp.1
  have hm0 : p.minus ≠ 0 := ne_of_gt hp.2.1
  have hr0 : p.plus+p.minus ≠ 0 := ne_of_gt (add_pos hp.1 hp.2.1)
  simp only [lowOracle]
  field_simp [hp0, hm0, hr0]
  ring

theorem high_certificate (p e : Triple) (hp : Positive p) (hl : Law p) :
    p.plus*(e.plus/(highOracle p).plus-1) +
    p.minus*(e.minus/(highOracle p).minus-1) +
    p.zero*(e.zero/(highOracle p).zero-1) =
      (e.plus+e.minus+6*e.zero-8)/8 := by
  have hp0 : p.plus ≠ 0 := ne_of_gt hp.1
  have hm0 : p.minus ≠ 0 := ne_of_gt hp.2.1
  have hz0 : p.zero ≠ 0 := ne_of_gt hp.2.2
  simp only [highOracle]
  have h1 : p.plus*(e.plus/(8*p.plus)-1) = e.plus/8-p.plus := by
    field_simp [hp0]
    ring
  have h2 : p.minus*(e.minus/(8*p.minus)-1) = e.minus/8-p.minus := by
    field_simp [hm0]
    ring
  have h3 : p.zero*(e.zero/(4*p.zero/3)-1) = 3*e.zero/4-p.zero := by
    field_simp [hz0]
    ring
  rw [h1, h2, h3]
  linarith only [hl.2.2.2]

theorem low_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : p.plus+p.minus ≤ 1/4) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (lowOracle p) := by
  have ht := growth_tangent p e (lowOracle p) hp.1 hep (low_oracle_positive p hpp)
  rw [low_certificate p e hpp] at ht
  have hfac : 0 ≤ (p.plus+p.minus)/2 := by linarith [hp.1.1, hp.1.2.1]
  have hface := mul_le_mul_of_nonneg_left he.2.2.1 hfac
  have hzero := mul_le_mul_of_nonneg_left he.2.1 (show 0 ≤ 1-4*(p.plus+p.minus) by linarith)
  have hsum := hp.1.2.2.2
  have hz : p.zero = 1-p.plus-p.minus := by linarith
  rw [hz] at ht
  nlinarith only [ht, hface, hzero]

theorem high_oracle_optimal (p e : Triple) (hp : Alternative p) (hpp : Positive p)
    (hr : 1/4 ≤ p.plus+p.minus) (he : Admissible e) (hep : Positive e) :
    logGrowth p e ≤ logGrowth p (highOracle p) := by
  have ht := growth_tangent p e (highOracle p) hp.1 hep (high_oracle_positive p hpp)
  rw [high_certificate p e hpp hp.1] at ht
  linarith [he.2.2.1]

theorem null_growth_nonpositive (p e : Triple) (hp : Null p)
    (he : Admissible e) (hep : Positive e) : logGrowth p e ≤ 0 := by
  have ht := growth_tangent p e identity hp.1 hep
    (show Positive identity by norm_num [Positive, identity])
  have hm := ((admissible_iff_universal e).mp he).2 p hp
  simp only [identity, logGrowth, Real.log_one, mul_zero, add_zero, sub_zero,
    div_one] at ht
  simp only [expectation] at hm
  nlinarith only [ht, hm, hp.1.2.2.2]

/-- Scaling an empirical alternative into the feasible triangle is always safe. -/
theorem scaled_alternative (p m r : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (horder : m ≤ p) (hr : 0 ≤ r) (hface : r*(p+3*m) ≤ 1/2) :
    Alternative ⟨r*p, r*m, 1-r*p-r*m⟩ := by
  have hpr := mul_nonneg hr hp
  have hmr := mul_nonneg hr hm
  have hord := mul_le_mul_of_nonneg_left horder hr
  refine ⟨⟨hpr, hmr, by nlinarith, by simp; ring⟩, hord, ?_⟩
  nlinarith only [hface]

theorem boundary_gain :
    Admissible (⟨4, 0, 2/3⟩ : Triple) ∧
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨4, 0, 2/3⟩ = Real.log (8/3) / 2 ∧
    Real.log (2:ℝ)/2 < Real.log (8/3)/2 := by
  refine ⟨by norm_num [Admissible, Nonnegative], ?_, ?_⟩
  · have h := Real.log_mul (by norm_num : (4:ℝ) ≠ 0)
      (by norm_num : (2/3:ℝ) ≠ 0)
    norm_num at h
    simp only [logGrowth, zero_mul, add_zero]
    linarith
  · have h : Real.log (2:ℝ) < Real.log (8/3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith

theorem boundary_sign_bound (w : ℝ) (hw : InUnit w) :
    logGrowth (⟨1/2, 0, 1/2⟩ : Triple) ⟨1+w, 1-w, 1⟩ ≤ Real.log (2:ℝ)/2 := by
  have h : Real.log (1+w) ≤ Real.log (2:ℝ) :=
    Real.log_le_log (by linarith [hw.1]) (by linarith [hw.2])
  simp only [logGrowth, zero_mul, Real.log_one, mul_zero, add_zero]
  linarith

end QuartetEvidence
