module

public import ExactStar.Model
public import ExactStar.ThreeLocus
public import ExactStar.RiskAlgebra

/-! Main risk comparison and the complete two-locus optimality classification. -/

@[expose] public section
noncomputable section
namespace ExactStar

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Balanced-output probabilities agree for every observed two-tree profile. -/
theorem balanced_profile_equality (i j : Fin 15) :
    (1/3 : ℝ)*balancedMass (profileTwo (1/4) i j) +
      (2/3 : ℝ)*balancedMass (profileTwo (3/4) i j) =
        balancedMass (profileTwo (1/2) i j) := by
  have hL := balanced_certificate 2 i j
  have hU := balanced_certificate 10 i j
  have hH := balanced_certificate 6 i j
  norm_num [fineRepresentative, coarseCell] at hL hU hH
  rw [hL, hU, hH]
  fin_cases i <;> fin_cases j <;> norm_num [coefficientB]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Eight unordered input profiles account for the entire caterpillar improvement. -/
theorem arbitrary_law_gain (p : Fin 15 → ℝ) :
    mixedC p (1/3)-accuracyC p (1/2) =
      (-2*p 0*p 5-2*p 0*p 9+p 0*p 13+p 0*p 14+2*p 1*p 3+2*p 1*p 7-
        p 2*p 12-p 6*p 12)/3 := by
  have hL : ∀ i j, caterpillarMass (profileTwo (1/4) i j) = coefficientC 1 i j := by
    intro i j
    simpa [fineRepresentative, coarseCell] using caterpillar_certificate 2 i j
  have hU : ∀ i j, caterpillarMass (profileTwo (3/4) i j) = coefficientC 5 i j := by
    intro i j
    simpa [fineRepresentative, coarseCell] using caterpillar_certificate 10 i j
  have hH : ∀ i j, caterpillarMass (profileTwo (1/2) i j) = coefficientC 2 i j := by
    intro i j
    simpa [fineRepresentative, coarseCell] using caterpillar_certificate 6 i j
  unfold mixedC accuracyC
  simp_rw [hL, hU, hH]
  norm_num [coefficientC, Fin.sum_univ_succ]
  ring

/-- Paper Theorem 1(a): exact gain from choosing the low numbering with probability 1/3. -/
theorem mixture_caterpillar_gap (x y : ℝ) :
    mixedC (caterpillarLaw x y) (1/3) - accuracyC (caterpillarLaw x y) (1/2) = catGain x y := by
  unfold mixedC
  rw [accuracyC_eq 1 (1/4) x y (by norm_num [InCell]),
    accuracyC_eq 5 (3/4) x y (by norm_num [InCell]),
    accuracyC_eq 2 (1/2) x y (by norm_num [InCell])]
  norm_num [riskC, catGain]
  ring

/-- The entire one-parameter mixture family has an explicit balanced risk gap. -/
theorem mixture_balanced_gap (x y w : ℝ) :
    mixedB (balancedLaw x y) w - accuracyB (balancedLaw x y) (1/2) =
      (1/3-w) * (2*x*y*(6-5*x)*(6-5*y)/81) := by
  unfold mixedB
  rw [accuracyB_eq 1 (1/4) x y (by norm_num [InCell]),
    accuracyB_eq 5 (3/4) x y (by norm_num [InCell]),
    accuracyB_eq 2 (1/2) x y (by norm_num [InCell])]
  norm_num [riskB]
  ring

/-- Strict improvement on every positive-length caterpillar; exact equality on balanced trees. -/
theorem universal_improvement (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    accuracyC (caterpillarLaw x y) (1/2) < mixedC (caterpillarLaw x y) (1/3) ∧
    accuracyB (balancedLaw x y) (1/2) = mixedB (balancedLaw x y) (1/3) := by
  have hc := mixture_caterpillar_gap x y
  have hp := catGain_positive x y hx0 hx1 hy0 hy1
  have hb := mixture_balanced_gap x y (1/3)
  constructor <;> linarith

/-- Exact oracle maximum over all normalized numberings, including endpoints. -/
theorem maximum_caterpillar (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyC (caterpillarLaw x y) a ≤ max (riskC 1 x y) (riskC 5 x y) := by
  obtain ⟨r, hr⟩ := fine_cover a ha0 ha1
  rw [accuracyC_fine r a x y hr]
  by_cases h1 : coarseCell r = 1
  · rw [h1]; exact le_max_left _ _
  by_cases h5 : coarseCell r = 5
  · rw [h5]; exact le_max_right _ _
  exact (cat_other_cells _ x y hx0 hx1 hy0 hy1 h1 h5).le

theorem maximum_balanced (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyB (balancedLaw x y) a ≤ max (riskB 0 x y) (riskB 5 x y) := by
  obtain ⟨r, hr⟩ := fine_cover a ha0 ha1
  rw [accuracyB_fine r a x y hr]
  by_cases h0 : coarseCell r = 0
  · rw [h0]; exact le_max_left _ _
  by_cases h3 : coarseCell r = 3
  · rw [h3, (balanced_high_equal x y).1]; exact le_max_right _ _
  by_cases h4 : coarseCell r = 4
  · rw [h4, (balanced_high_equal x y).2]; exact le_max_right _ _
  by_cases h5 : coarseCell r = 5
  · rw [h5]; exact le_max_right _ _
  exact (balanced_other_cells _ x y hx0 hx1 hy0 hy1 h0 h3 h4 h5).le

/-- Low versus high numbering has the stated polynomial phase boundary. -/
theorem caterpillar_phase (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (riskC 1 x y ≤ riskC 5 x y ↔ 0 ≤ catBoundary x y) ∧
    (riskC 5 x y ≤ riskC 1 x y ↔ catBoundary x y ≤ 0) := by
  have hpos : 0 < x*y/162 := by positivity
  constructor
  · rw [← sub_nonneg, cat_phase_gap, mul_nonneg_iff_of_pos_left hpos]
  · rw [← sub_nonpos, cat_phase_gap]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hpos,
      fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

theorem balanced_phase (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (riskB 0 x y ≤ riskB 5 x y ↔ 0 ≤ balBoundary x y) ∧
    (riskB 5 x y ≤ riskB 0 x y ↔ balBoundary x y ≤ 0) := by
  have hpos : 0 < 2*x*y/81 := by positivity
  constructor
  · rw [← sub_nonneg, balanced_phase_gap, mul_nonneg_iff_of_pos_left hpos]
  · rw [← sub_nonpos, balanced_phase_gap]
    exact ⟨fun h => nonpos_of_mul_nonpos_right h hpos,
      fun h => mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩

/-- Paper Theorem 3(a): the complete maximizer set for a caterpillar species tree. -/
theorem optimal_caterpillar_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyC (caterpillarLaw x y) a = max (riskC 1 x y) (riskC 5 x y) ↔
      (InCell 1 a ∧ catBoundary x y ≤ 0) ∨ (InCell 5 a ∧ 0 ≤ catBoundary x y) := by
  have hphase := caterpillar_phase x y hx0 hy0
  constructor
  · intro heq
    obtain ⟨s, hs⟩ := fine_cover a ha0 ha1
    have hcell := fine_is_coarse s a hs
    have hrisk := accuracyC_fine s a x y hs
    by_cases h1 : coarseCell s = 1
    · left
      refine ⟨by simpa [h1] using hcell, hphase.2.mp ?_⟩
      have hu := le_max_right (riskC 1 x y) (riskC 5 x y)
      rw [h1] at hrisk
      linarith
    by_cases h5 : coarseCell s = 5
    · right
      refine ⟨by simpa [h5] using hcell, hphase.1.mp ?_⟩
      have hl := le_max_left (riskC 1 x y) (riskC 5 x y)
      rw [h5] at hrisk
      linarith
    have hlt := cat_other_cells _ x y hx0 hx1 hy0 hy1 h1 h5
    linarith
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [accuracyC_eq 1 a x y ha, max_eq_left (hphase.2.mpr hb)]
    · rw [accuracyC_eq 5 a x y ha, max_eq_right (hphase.1.mpr hb)]

/-- Paper Theorem 3(b): the complete maximizer set for a balanced species tree. -/
theorem optimal_balanced_iff (x y a : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    accuracyB (balancedLaw x y) a = max (riskB 0 x y) (riskB 5 x y) ↔
      (a = 0 ∧ balBoundary x y ≤ 0) ∨ (1/2 < a ∧ a < 1 ∧ 0 ≤ balBoundary x y) := by
  have hphase := balanced_phase x y hx0 hy0
  constructor
  · intro heq
    obtain ⟨s, hs⟩ := fine_cover a ha0 ha1
    have hcell := fine_is_coarse s a hs
    have hrisk := accuracyB_fine s a x y hs
    have hZ := le_max_left (riskB 0 x y) (riskB 5 x y)
    have hU := le_max_right (riskB 0 x y) (riskB 5 x y)
    by_cases h0 : coarseCell s = 0
    · left
      refine ⟨by simpa [h0, InCell] using hcell, hphase.2.mp ?_⟩
      rw [h0] at hrisk
      linarith
    by_cases h3 : coarseCell s = 3
    · right
      have ha : 1/2 < a ∧ a < 2/3 := by simpa [h3, InCell] using hcell
      rw [h3, (balanced_high_equal x y).1] at hrisk
      exact ⟨ha.1, by linarith [ha.2], hphase.1.mp (by linarith)⟩
    by_cases h4 : coarseCell s = 4
    · right
      have ha : a = 2/3 := by simpa [h4, InCell] using hcell
      rw [h4, (balanced_high_equal x y).2] at hrisk
      exact ⟨by linarith, by linarith, hphase.1.mp (by linarith)⟩
    by_cases h5 : coarseCell s = 5
    · right
      have ha : 2/3 < a ∧ a < 1 := by simpa [h5, InCell] using hcell
      rw [h5] at hrisk
      exact ⟨by linarith [ha.1], ha.2, hphase.1.mp (by linarith)⟩
    have hlt := balanced_other_cells _ x y hx0 hx1 hy0 hy1 h0 h3 h4 h5
    linarith
  · rintro (⟨rfl, hb⟩ | ⟨ha, hau, hb⟩)
    · rw [accuracyB_eq 0 0 x y (by norm_num [InCell]), max_eq_left (hphase.2.mpr hb)]
    · have hvalue : accuracyB (balancedLaw x y) a = riskB 5 x y := by
        rcases lt_trichotomy a (2/3) with h | h | h
        · rw [accuracyB_eq 3 a x y (by exact ⟨ha, h⟩), (balanced_high_equal x y).1]
        · rw [accuracyB_eq 4 a x y h, (balanced_high_equal x y).2]
        · rw [accuracyB_eq 5 a x y (by exact ⟨h, hau⟩)]
      rw [hvalue, max_eq_right (hphase.1.mpr hb)]

/-- Every nonstandard fixed numbering loses somewhere at explicit positive branch parameters.
The three alternatives are caterpillar (1/2,1/2), balanced (1/2,1/2), and
caterpillar (99/100,99/100), respectively. -/
theorem no_fixed_improvement (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne : a ≠ 1/2) :
    accuracyC (caterpillarLaw (1/2) (1/2)) a < accuracyC (caterpillarLaw (1/2) (1/2)) (1/2) ∨
    accuracyB (balancedLaw (1/2) (1/2)) a < accuracyB (balancedLaw (1/2) (1/2)) (1/2) ∨
    accuracyC (caterpillarLaw (99/100) (99/100)) a <
      accuracyC (caterpillarLaw (99/100) (99/100)) (1/2) := by
  obtain ⟨s, hs⟩ := fine_cover a ha0 ha1
  have hr := fine_is_coarse s a hs
  rw [accuracyC_eq _ a (1/2) (1/2) hr, accuracyB_eq _ a (1/2) (1/2) hr,
    accuracyC_eq _ a (99/100) (99/100) hr,
    accuracyC_eq 2 (1/2) (1/2) (1/2) (by norm_num [InCell]),
    accuracyB_eq 2 (1/2) (1/2) (1/2) (by norm_num [InCell]),
    accuracyC_eq 2 (1/2) (99/100) (99/100) (by norm_num [InCell])]
  generalize he : coarseCell s = r at hr ⊢
  fin_cases r <;> norm_num [InCell, riskC, riskB] at hr ⊢ <;> contradiction

/-- A weakly nonnegative continuous polynomial on the open diagonal stays nonnegative at its limit. -/
theorem nonnegative_at_one (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ t, 0 < t → t < 1 → 0 ≤ f t) : 0 ≤ f 1 := by
  have hclosed : IsClosed {t | 0 ≤ f t} := isClosed_le continuous_const hf
  have hsubset : Set.Ioo (0 : ℝ) 1 ⊆ {t | 0 ≤ f t} := by
    intro t ht
    exact h t ht.1 ht.2
  have hc := closure_minimal hsubset hclosed
  apply hc
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  norm_num

/-- Paper Theorem 1(c): 1/3 is the unique fixed low-regime mixing weight that never
reduces accuracy on the positive-parameter quartet MSC family. -/
theorem unique_mixture_weight (w : ℝ)
    (hdom : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      accuracyC (caterpillarLaw x y) (1/2) ≤ mixedC (caterpillarLaw x y) w ∧
      accuracyB (balancedLaw x y) (1/2) ≤ mixedB (balancedLaw x y) w) : w = 1/3 := by
  have hb := (hdom (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  have hbg := mixture_balanced_gap (1/2) (1/2) w
  norm_num at hbg
  have hwU : w ≤ 1/3 := by linarith
  let f : ℝ → ℝ := fun t => w*riskC 1 t t+(1-w)*riskC 5 t t-riskC 2 t t
  have hf : Continuous f := by
    dsimp [f, riskC]
    fun_prop
  have hnonneg : ∀ t, 0 < t → t < 1 → 0 ≤ f t := by
    intro t ht0 ht1
    have h := (hdom t t ht0 ht1 ht0 ht1).1
    unfold mixedC at h
    rw [accuracyC_eq 1 (1/4) t t (by norm_num [InCell]),
      accuracyC_eq 5 (3/4) t t (by norm_num [InCell]),
      accuracyC_eq 2 (1/2) t t (by norm_num [InCell])] at h
    dsimp [f]
    linarith
  have hlimit := nonnegative_at_one f hf hnonneg
  norm_num [f, riskC] at hlimit
  linarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Paper Theorem 4: the same mixture is worse at three loci, already on a balanced quartet. -/
theorem three_locus_boundary :
    (1/3 : ℚ)*balancedThreeQ (1/4)+(2/3 : ℚ)*balancedThreeQ (3/4)-balancedThreeQ (1/2) =
      -3619/93312 := by
  have h0 := three_locus_values 0
  have h1 := three_locus_values 1
  have h2 := three_locus_values 2
  norm_num [threeLocusRepresentative] at h0 h1 h2
  rw [h0, h1, h2]
  norm_num

end ExactStar
