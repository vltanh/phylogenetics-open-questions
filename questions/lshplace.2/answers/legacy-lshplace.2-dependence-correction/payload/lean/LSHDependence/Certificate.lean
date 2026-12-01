module
public import LSHDependence.Obstruction

@[expose] public section
noncomputable section
open scoped BigOperators
namespace LSHDependence

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma weightedCorr_pos (w d : ι → ℝ) (hw : GoodWeights w) : 0 < weightedCorr w d := by
  rcases hw.2 with ⟨j, hj⟩
  unfold weightedCorr
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (hw.1 i) (le_of_lt (Real.exp_pos _))
  · exact ⟨j, Finset.mem_univ j, mul_pos hj (Real.exp_pos _)⟩

lemma weightedCorr_shift (w d : ι → ℝ) (t : ℝ) :
    weightedCorr w (fun i => t + d i) = decay t * weightedCorr w d := by
  unfold weightedCorr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [decay_add]
  ring

/-- Lemma 3(a): a separating path adds exactly its length after calibration. -/
theorem calibrated_shift (w d : ι → ℝ) (hw : GoodWeights w) (t : ℝ) :
    calibrated w d (fun i => t + d i) = t := by
  unfold calibrated
  rw [weightedCorr_shift]
  have h := ne_of_gt (weightedCorr_pos w d hw)
  rw [mul_div_cancel_right₀ _ h]
  exact corrDistance_decay t

/-- Lemma 3(b): the triangle-inequality direction is enough; no error independence is assumed. -/
theorem calibrated_le (w d observed : ι → ℝ) (hw : GoodWeights w) (t : ℝ)
    (htri : ∀ i, observed i ≤ t + d i) : calibrated w d observed ≤ t := by
  have hα := weightedCorr_pos w d hw
  have hbound : decay t * weightedCorr w d ≤ weightedCorr w observed := by
    rw [← weightedCorr_shift]
    unfold weightedCorr
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw.1 i)
    apply Real.exp_le_exp.mpr
    have h := htri i
    dsimp [decay]
    linarith
  have hratio : decay t ≤ weightedCorr w observed / weightedCorr w d := by
    apply (le_div_iff₀ hα).mpr
    exact hbound
  have hlog := Real.log_le_log (Real.exp_pos (-2*t)) hratio
  have hexp : Real.log (decay t) = -2*t := by simp [decay]
  rw [hexp] at hlog
  unfold calibrated corrDistance
  linarith

/-- Theorem 4(a): the true-edge coordinate and pendant length are recovered exactly. -/
theorem inside_exact (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) :
    localFoot .inside p h L s wu da oa wv db ob = s ∧
    pendant L (calibrated wu da (leftDistances .inside p h L s da oa))
      (calibrated wv db (rightDistances .inside p h L s db ob)) = p := by
  have hu : calibrated wu da (leftDistances .inside p h L s da oa) = p+s :=
    calibrated_shift wu da hwu (p+s)
  have hv : calibrated wv db (rightDistances .inside p h L s db ob) = p+L-s :=
    calibrated_shift wv db hwv (p+L-s)
  dsimp [localFoot]
  rw [hu, hv]
  unfold foot pendant
  constructor <;> ring

/-- Theorem 4(b): a false edge on the opposite side cannot have an interior coordinate. -/
theorem left_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hoa : ∀ i, 0 ≤ oa i) :
    localFoot .left p h L s wu da oa wv db ob ≤ 0 := by
  have hu : calibrated wu da (leftDistances .left p h L s da oa) ≤ p+h := by
    apply calibrated_le wu da _ hwu (p+h)
    intro i
    dsimp [leftDistances]
    have hi := hoa i
    linarith
  have hv : calibrated wv db (rightDistances .left p h L s db ob) = p+h+L :=
    calibrated_shift wv db hwv (p+h+L)
  unfold localFoot foot
  rw [hv]
  linarith

/-- Theorem 4(c): the symmetric false-edge case. -/
theorem right_excluded (p h L s : ℝ) (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv) (hob : ∀ i, 0 ≤ ob i) :
    L ≤ localFoot .right p h L s wu da oa wv db ob := by
  have hu : calibrated wu da (leftDistances .right p h L s da oa) = p+h+L :=
    calibrated_shift wu da hwu (p+h+L)
  have hv : calibrated wv db (rightDistances .right p h L s db ob) ≤ p+h := by
    apply calibrated_le wv db _ hwv (p+h)
    intro i
    dsimp [rightDistances]
    have hi := hob i
    linarith
  unfold localFoot foot
  rw [hu]
  linarith

/-- Theorem 4: complete local classification in explicit path-overlap coordinates. -/
theorem interior_iff (r : Region) (p h L s : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L) :
    (0 < localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob < L) ↔ r = .inside := by
  cases r with
  | inside =>
      rw [(inside_exact p h L s wu da oa wv db ob hwu hwv).1]
      simp [hs.1, hs.2]
  | left =>
      have hbad := left_excluded p h L s wu da oa wv db ob hwu hwv hoa
      constructor
      · intro hx
        exfalso
        linarith [hx.1]
      · intro hx
        cases hx
  | right =>
      have hbad := right_excluded p h L s wu da oa wv db ob hwu hwv hob
      constructor
      · intro hx
        exfalso
        linarith [hx.2]
      · intro hx
        cases hx

/-- Lemma 5: confidence limits are transformed with their correct reversed order. -/
theorem calibrated_interval (α c lo hi : ℝ) (hα : 0 < α) (hlo : 0 < lo)
    (hlc : lo ≤ c) (hch : c ≤ hi) :
    corrDistance (hi/α) ≤ corrDistance (c/α) ∧
      corrDistance (c/α) ≤ corrDistance (lo/α) := by
  have hc : 0 < c := lt_of_lt_of_le hlo hlc
  have h1 := Real.log_le_log (div_pos hc hα) ((div_le_div_iff_of_pos_right hα).mpr hch)
  have h2 := Real.log_le_log (div_pos hlo hα) ((div_le_div_iff_of_pos_right hα).mpr hlc)
  unfold corrDistance
  constructor <;> linarith

/-- Theorem 6(a): interval certificates are sound even with arbitrarily dependent features. -/
theorem foot_enclosure (L Du Dv ulo uhi vlo vhi : ℝ)
    (hu : ulo ≤ Du ∧ Du ≤ uhi) (hv : vlo ≤ Dv ∧ Dv ≤ vhi) :
    foot L ulo vhi ≤ foot L Du Dv ∧ foot L Du Dv ≤ foot L uhi vlo := by
  unfold foot
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- Theorem 6(b): a wholly interior confidence interval certifies the inside region. -/
theorem certified_region (r : Region) (p h L s lo hi : ℝ)
    (wu da oa : ι → ℝ) (wv db ob : κ → ℝ)
    (hwu : GoodWeights wu) (hwv : GoodWeights wv)
    (hoa : ∀ i, 0 ≤ oa i) (hob : ∀ i, 0 ≤ ob i)
    (hs : 0 < s ∧ s < L)
    (henc : lo ≤ localFoot r p h L s wu da oa wv db ob ∧
      localFoot r p h L s wu da oa wv db ob ≤ hi)
    (hcert : 0 < lo ∧ hi < L) : r = .inside := by
  apply (interior_iff r p h L s wu da oa wv db ob hwu hwv hoa hob hs).mp
  constructor <;> linarith [henc.1, henc.2, hcert.1, hcert.2]

/-- The deterministic margin behind the finite-data recovery statement. -/
theorem margin_recovery (L x xhat ε : ℝ) (hε : 0 ≤ ε)
    (herr : |xhat-x| ≤ ε) (hmargin : 2*ε < x ∧ x < L-2*ε) :
    ε < xhat ∧ xhat < L-ε := by
  rw [abs_le] at herr
  constructor <;> linarith [herr.1, herr.2, hmargin.1, hmargin.2]

/-- Convex soft ancestral observations stay in [-1,1], independent of feature dependence. -/
theorem soft_bounded (w z : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 1) (hz : ∀ i, -1 ≤ z i ∧ z i ≤ 1) :
    -1 ≤ (∑ i, w i*z i) ∧ (∑ i, w i*z i) ≤ 1 := by
  have hlo : (∑ i, w i*(-1)) ≤ ∑ i, w i*z i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).1 (hw i)
  have hhi : (∑ i, w i*z i) ≤ ∑ i, w i*1 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).2 (hw i)
  simp [← Finset.sum_mul, hs] at hlo hhi
  exact ⟨hlo, hhi⟩

end LSHDependence
