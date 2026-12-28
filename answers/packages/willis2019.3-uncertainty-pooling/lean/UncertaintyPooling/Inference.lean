import UncertaintyPooling.Sparse

namespace UncertaintyPooling

noncomputable section

theorem point_moments {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (r : ℝ) (hr : 0 ≤ r) :
    ∃ m : Moments R, m.second = r ^ 2 ∧
      ∀ k, folded m.first k = if k = j then r else -r := by
  rcases two_moments j j r 0 (r ^ 2) hr (le_refl 0) (by simp)
    (by intro h; simp_all) with ⟨m, hm, hq⟩
  refine ⟨m, hq, ?_⟩
  intro k
  rw [hm]
  by_cases hk : k = j
  · subst k
    simp [folded, two_total, twoFirst]
    ring
  · simp [folded, two_total, twoFirst, hk]

/-- Folded first moments characterize universal pooling equivalence exactly.
Half-mixtures with a single sufficiently distant point already separate them. -/
theorem universal_pooling_iff_folded {R : Type*} [Fintype R] [DecidableEq R]
    (m n : Moments R) :
    UniversallyPoolEquivalent m n ↔ ∀ j, folded m.first j = folded n.first j := by
  constructor
  · intro h j
    let R0 := |folded m.first j| + 1
    have hR : 0 ≤ R0 := by dsimp [R0]; positivity
    rcases point_moments j R0 hR with ⟨z, hzQ, hz⟩
    let t := (folded m.first j + R0) / 2
    have ht : 0 < t := by
      have hneg := neg_abs_le (folded m.first j)
      dsimp [t, R0]
      linarith
    have hmean : MeanScore
        (fun k => (1 / 2 : ℝ) * folded m.first k + (1 - 1 / 2) * folded z.first k) j t := by
      refine ⟨le_of_lt ht, ?_, ?_⟩
      · intro hzero; linarith
      · intro hp
        dsimp only
        rw [hz j, ite_eq_left rfl]
        dsimp [t]
        ring
    have hother := (h z (1 / 2) (by norm_num) (by norm_num) j t).mp hmean
    have heq := hother.2.2 ht
    dsimp only at heq
    rw [hz j, ite_eq_left rfl] at heq
    dsimp [t] at heq
    linarith
  · intro h z w hw0 hw1 j r
    have heq : (fun k => w * folded m.first k + (1 - w) * folded z.first k) =
        (fun k => w * folded n.first k + (1 - w) * folded z.first k) := by
      funext k
      rw [h k]
    rw [heq]

theorem spider_zero_left {R : Type*} [DecidableEq R] (j k : R) {s : ℝ} (hs : 0 ≤ s) :
    spiderDist j 0 k s = s := by
  unfold spiderDist
  split_ifs <;> simp [abs_of_nonneg hs]

theorem spider_zero_right {R : Type*} [DecidableEq R] (j k : R) {r : ℝ} (hr : 0 ≤ r) :
    spiderDist j r k 0 = r := by
  unfold spiderDist
  split_ifs <;> simp [abs_of_nonneg hr]

/-- A sharp deterministic confidence-transfer bound. Both score vectors must
be valid; empirical folded scores satisfy this condition automatically. -/
theorem score_lipschitz {R : Type*} [DecidableEq R]
    {f g : R → ℝ} (hf : ScoreValid f) (hg : ScoreValid g)
    {j k : R} {r s η : ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : MeanScore g k s)
    (close : ∀ l, |f l - g l| ≤ η) : spiderDist j r k s ≤ η := by
  by_cases hr : r = 0
  · rw [hr, spider_zero_left j k hn.1]
    by_cases hs : s = 0
    · simpa [hs] using hη
    · have hsp : 0 < s := lt_of_le_of_ne hn.1 (Ne.symm hs)
      have hfk := hm.2.1 hr k
      have hgk := hn.2.2 hsp
      have hlow := (abs_le.mp (close k)).1
      linarith
  · have hrp : 0 < r := lt_of_le_of_ne hm.1 (Ne.symm hr)
    by_cases hs : s = 0
    · rw [hs, spider_zero_right j k hm.1]
      have hfj := hm.2.2 hrp
      have hgj := hn.2.1 hs j
      have hupp := (abs_le.mp (close j)).2
      linarith
    · have hsp : 0 < s := lt_of_le_of_ne hn.1 (Ne.symm hs)
      have hfj := hm.2.2 hrp
      have hgk := hn.2.2 hsp
      by_cases hjk : j = k
      · subst k
        simpa [spiderDist, hfj, hgk] using close j
      · have hpair := hf j k hjk
        have hlow := (abs_le.mp (close k)).1
        simp only [spiderDist, if_neg hjk]
        linarith

/-- Point laws attain the Lipschitz constant one exactly. -/
theorem score_lipschitz_sharp {R : Type*} [Fintype R] [DecidableEq R]
    (j : R) (η : ℝ) (hη : 0 ≤ η) :
    ∃ m n : Moments R, MeanAt m j η ∧ MeanAt n j 0 ∧
      (∀ k, |folded m.first k - folded n.first k| = η) ∧
      spiderDist j η j 0 = η := by
  rcases point_moments j η hη with ⟨m, hmQ, hm⟩
  rcases point_moments j 0 (le_refl 0) with ⟨n, hnQ, hn⟩
  refine ⟨m, n, ?_, ?_, ?_, ?_⟩
  · refine ⟨hη, ?_, ?_⟩
    · intro hz k
      rw [hm]
      simp [hz]
    · intro hp
      rw [hm]
      simp
  · refine ⟨le_refl 0, ?_, ?_⟩
    · intro hz k
      rw [hn]
      simp
    · intro hp
      linarith
  · intro k
    rw [hm, hn]
    by_cases hk : k = j <;> simp [hk, abs_of_nonneg hη]
  · simp [spiderDist, abs_of_nonneg hη]

/-- Calibration is an explicit premise, not inferred from an identification
interval or from an arbitrary choice of uncertainty distribution. -/
theorem confidence_transfer {Ω R : Type*} [MeasurableSpace Ω] [DecidableEq R]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {f : R → ℝ} {g : Ω → R → ℝ} (hf : ScoreValid f)
    (hg : ∀ ω, ScoreValid (g ω)) {j : R} {r η : ℝ}
    {k : Ω → R} {s : Ω → ℝ} (hη : 0 ≤ η)
    (hm : MeanScore f j r) (hn : ∀ ω, MeanScore (g ω) (k ω) (s ω))
    {α : ENNReal}
    (calibrated : 1 - α ≤ μ {ω | ∀ l, |f l - g ω l| ≤ η}) :
    1 - α ≤ μ {ω | spiderDist j r (k ω) (s ω) ≤ η} := by
  apply le_trans calibrated
  apply MeasureTheory.measure_mono
  intro ω hω
  exact score_lipschitz hf (hg ω) hη hm (hn ω) hω

end

end UncertaintyPooling
