import CherryCalibration.Defs

namespace CherryCalibration

theorem rootChance_pos (m : ℕ) : 0 < rootChance m := by
  unfold rootChance
  positivity

theorem rootChance_le_third (m : ℕ) (hm : 1 ≤ m) : rootChance m ≤ 1 / 3 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rootChance
  apply (div_le_iff₀ (by positivity : 0 < 3 * ((m : ℝ) + 1))).2
  nlinarith

theorem rootChance_antitone {m n : ℕ} (hmn : m ≤ n) : rootChance n ≤ rootChance m := by
  unfold rootChance
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact_mod_cast (show 3 * (m + 1) ≤ 3 * (n + 1) by omega)

theorem root_recurrence (m : ℕ) (hm : 2 ≤ m) :
    eventRate m * rootChance m = 1 + mergerRate m * rootChance (m - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  simp only [eventRate, rootChance, mergerRate, Nat.cast_sub hm1, Nat.cast_one]
  field_simp [ne_of_gt hmR, show (m : ℝ) + 1 ≠ 0 by positivity]
  <;> ring

theorem eventRate_pos (k : ℕ) (hk : 1 ≤ k) : 0 < eventRate k := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 0 ≤ mergerRate k := by
    unfold mergerRate
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hkR)) (by norm_num)
  unfold eventRate
  linarith

theorem rootProcess_eq (m : ℕ) (hm : 1 ≤ m) : rootProcess m = rootChance m := by
  revert hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      cases m with
      | zero => omega
      | succ m =>
          cases m with
          | zero => norm_num [rootProcess, rootChance]
          | succ m =>
              have hprev : rootProcess (m + 1) = rootChance (m + 1) :=
                ih (m + 1) (by omega) (by omega)
              change (1 + mergerRate (m + 2) * rootProcess (m + 1)) / eventRate (m + 2) =
                rootChance (m + 2)
              rw [hprev]
              apply (div_eq_iff (ne_of_gt (eventRate_pos (m + 2) (by omega)))).2
              have hr := root_recurrence (m + 2) (by omega)
              have heq : m + 2 - 1 = m + 1 := by omega
              rw [heq] at hr
              exact hr.symm.trans (mul_comm (eventRate (m + 2)) (rootChance (m + 2)))

theorem root_continuation (m : ℕ) (hm : 1 ≤ m) : Continuation m (rootChance m) := by
  rw [← rootProcess_eq m hm]
  exact Continuation.root m hm

/-- The exact drift gap; outsiders not yet in the focal population are included in m. -/
theorem potential_identity (m k : ℝ) (hm : m ≠ 0) (hm1 : m + 1 ≠ 0) :
    1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) =
    (m - k) * (3 * m - k + 1) / (3 * m * (m + 1)) := by
  field_simp [hm, hm1]
  <;> ring

theorem potential_nonnegative (m k : ℝ) (hm : 0 < m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    0 ≤ 1 + (k * (k - 1) / 2) * (2 / (3 * m) - 2 / (3 * (m + 1)))
      - (1 + 2 * k) * (2 / (3 * (m + 1))) := by
  rw [potential_identity m k (ne_of_gt hm) (by positivity)]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hkm) (by linarith)) (by positivity)

theorem one_step_lower {m k : ℕ} {a b pMerge pWait : ℝ}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : rootChance (m - 1) ≤ pMerge) (hWait : rootChance m ≤ pWait) :
    rootChance m ≤ stepValue k a b pMerge pWait := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hrate : 0 ≤ mergerRate k := by
    unfold mergerRate
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hkR)) (by norm_num)
  have hcoef : 0 ≤ a * mergerRate k + b := by positivity
  have hpred : rootChance (m - 1) = 2 / (3 * (m : ℝ)) := by
    simp only [rootChance, Nat.cast_sub hm1, Nat.cast_one]
    congr 1 <;> ring
  have hmono : 0 ≤ rootChance (m - 1) - rootChance m :=
    sub_nonneg.mpr (rootChance_antitone (by omega))
  have hid := potential_identity (m : ℝ) (k : ℝ) (ne_of_gt hmR) (by positivity)
  have hgap : 0 ≤ 1 + mergerRate k * (rootChance (m - 1) - rootChance m)
      - (1 + 2 * (k : ℝ)) * rootChance m := by
    rw [hpred]
    unfold mergerRate rootChance
    rw [hid]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hkmR) (by linarith)) (by positivity)
  have hid2 : stepValue k a b (rootChance (m - 1)) (rootChance m) - rootChance m =
      a * (1 + mergerRate k * (rootChance (m - 1) - rootChance m)
        - (1 + 2 * (k : ℝ)) * rootChance m)
        + b * (rootChance (m - 1) - rootChance m) := by
    unfold stepValue waitWeight eventRate
    ring
  have hbase : rootChance m ≤ stepValue k a b (rootChance (m - 1)) (rootChance m) := by
    apply sub_nonneg.mp
    rw [hid2]
    exact add_nonneg (mul_nonneg ha hgap) (mul_nonneg hb hmono)
  calc
    rootChance m ≤ stepValue k a b (rootChance (m - 1)) (rootChance m) := hbase
    _ ≤ stepValue k a b pMerge pWait := by
      unfold stepValue
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMerge hcoef))
        (mul_le_mul_of_nonneg_left hWait hw)

theorem one_step_upper {k : ℕ} {a b pMerge pWait : ℝ}
    (hk : 1 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ waitWeight k a b)
    (hMerge : pMerge ≤ 1 / 3) (hWait : pWait ≤ 1 / 3) :
    stepValue k a b pMerge pWait ≤ 1 / 3 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrate : 0 ≤ mergerRate k := by
    unfold mergerRate
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hkR)) (by norm_num)
  have hcoef : 0 ≤ a * mergerRate k + b := by positivity
  calc
    stepValue k a b pMerge pWait ≤ stepValue k a b (1 / 3) (1 / 3) := by
      unfold stepValue
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMerge hcoef))
        (mul_le_mul_of_nonneg_left hWait hw)
    _ ≤ 1 / 3 := by
      unfold stepValue waitWeight eventRate
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hkR)]

theorem continuation_bounds {m : ℕ} {p : ℝ} (h : Continuation m p) :
    rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  induction h with
  | root m hm =>
      rw [rootProcess_eq m hm]
      exact ⟨le_rfl, rootChance_le_third m hm⟩
  | outside hm h ih =>
      exact ⟨(rootChance_antitone (by omega)).trans ih.1, ih.2⟩
  | step hm hk hkm ha hb hw hMerge hWait ihMerge ihWait =>
      exact ⟨one_step_lower hm hk hkm ha hb hw ihMerge.1 ihWait.1,
        one_step_upper hk ha hb hw ihMerge.2 ihWait.2⟩
  | mix hz0 hz1 hp hq ihp ihq =>
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr ihp.1),
          mul_nonneg hz0 (sub_nonneg.mpr ihq.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr ihp.2),
          mul_nonneg hz0 (sub_nonneg.mpr ihq.2)]

theorem one_third_continuation (m : ℕ) (hm : 1 ≤ m) : Continuation m (1 / 3) := by
  revert hm
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
      intro hm
      by_cases hzero : m = 0
      · subst m
        convert root_continuation 1 (by omega) using 1 <;> norm_num [rootChance]
      · exact Continuation.outside (by omega) (ih (by omega))

theorem blend_exists {a b p : ℝ} (hab : a ≤ b) (hap : a ≤ p) (hpb : p ≤ b) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ p = (1 - z) * a + z * b := by
  by_cases h : a = b
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    have hp : p = a := by linarith
    simp [hp]
  · have hd : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab h)
    refine ⟨(p - a) / (b - a), div_nonneg (by linarith) (le_of_lt hd), ?_, ?_⟩
    · apply (div_le_one hd).2
      linarith
    · field_simp [ne_of_gt hd]
      <;> ring

theorem continuation_range (m : ℕ) (hm : 1 ≤ m) (p : ℝ) :
    Continuation m p ↔ rootChance m ≤ p ∧ p ≤ 1 / 3 := by
  constructor
  · exact continuation_bounds
  · rintro ⟨hl, hu⟩
    obtain ⟨z, hz0, hz1, heq⟩ := blend_exists (rootChance_le_third m hm) hl hu
    rw [heq]
    exact Continuation.mix hz0 hz1 (root_continuation m hm) (one_third_continuation m hm)

theorem maxFailure_pos (m : ℕ) (hm : 1 ≤ m) : 0 < maxFailure m := by
  have h := rootChance_le_third m hm
  unfold maxFailure
  linarith

theorem score_bounds {m : ℕ} {x p : ℝ} (h : Continuation m p) (hx : 0 ≤ x) :
    (2 / 3) * x ≤ scoreMean x p ∧ scoreMean x p ≤ maxFailure m * x := by
  obtain ⟨hl, hu⟩ := continuation_bounds h
  unfold scoreMean maxFailure
  constructor
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hl)]

theorem survival_interval (m : ℕ) (hm : 1 ≤ m) (mu x : ℝ) (hx : 0 < x) :
    (∃ p : ℝ, Continuation m p ∧ mu = scoreMean x p) ↔
      mu / maxFailure m ≤ x ∧ x ≤ 3 * mu / 2 := by
  have hq := maxFailure_pos m hm
  constructor
  · rintro ⟨p, hp, heq⟩
    obtain ⟨hl, hu⟩ := score_bounds hp (le_of_lt hx)
    rw [← heq] at hl hu
    constructor
    · apply (div_le_iff₀ hq).2
      nlinarith
    · linarith
  · rintro ⟨hl, hu⟩
    have hmu : mu ≤ x * maxFailure m := (div_le_iff₀ hq).1 hl
    refine ⟨1 - mu / x, (continuation_range m hm _).2 ⟨?_, ?_⟩, ?_⟩
    · have hdiv : mu / x ≤ maxFailure m := (div_le_iff₀ hx).2 (by nlinarith)
      unfold maxFailure at hdiv
      linarith
    · have hdiv : (2 / 3 : ℝ) ≤ mu / x := (le_div_iff₀ hx).2 (by linarith)
      linarith
    · unfold scoreMean
      field_simp [ne_of_gt hx]
      <;> ring

theorem log_length_interval {m : ℕ} {p t mu : ℝ}
    (h : Continuation m p) (ht : 0 ≤ t) (hmu : mu = scoreMean (Real.exp (-t)) p) :
    max 0 (Real.log (2 / 3) - Real.log mu) ≤ t ∧
      t ≤ Real.log (maxFailure m) - Real.log mu := by
  obtain ⟨hl, hu⟩ := continuation_bounds h
  have hp : (0 : ℝ) < 1 - p := by linarith
  have hlow : (2 / 3 : ℝ) ≤ 1 - p := by linarith
  have hhigh : 1 - p ≤ maxFailure m := by unfold maxFailure; linarith
  have hloglow := Real.log_le_log (by norm_num : (0 : ℝ) < 2 / 3) hlow
  have hloghigh := Real.log_le_log hp hhigh
  have hlog : Real.log mu = -t + Real.log (1 - p) := by
    rw [hmu]
    unfold scoreMean
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hp), Real.log_exp]
  constructor
  · exact max_le ht (by linarith)
  · linarith

theorem width_factor (m : ℕ) :
    maxFailure m * (3 / 2) = (3 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) ∧
      maxFailure m * (3 / 2) < 3 / 2 := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  constructor
  · unfold maxFailure rootChance
    field_simp [hm1]
    <;> ring
  · have hp := rootChance_pos m
    unfold maxFailure
    linarith

theorem log_width (m : ℕ) (hm : 1 ≤ m) :
    Real.log (maxFailure m) - Real.log (2 / 3) =
      Real.log (maxFailure m * (3 / 2)) := by
  rw [← Real.log_div (ne_of_gt (maxFailure_pos m hm)) (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  congr 1
  ring

theorem staggered_bounds (m : ℕ) (hm : 1 ≤ m) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Continuation m (staggeredChance m z) := by
  convert Continuation.mix hz0 hz1 (one_third_continuation m hm)
    (root_continuation m hm) using 1 <;> simp [staggeredChance] <;> ring

theorem staggered_mean (m : ℕ) (x z : ℝ) :
    scoreMean x (staggeredChance m z) =
      x * (2 / 3 + z * (maxFailure m - 2 / 3)) := by
  unfold scoreMean staggeredChance maxFailure
  ring

theorem staggered_attains (m : ℕ) (hm : 1 ≤ m) (p : ℝ)
    (hl : rootChance m ≤ p) (hu : p ≤ 1 / 3) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ p = staggeredChance m z := by
  obtain ⟨z, hz0, hz1, heq⟩ := blend_exists (rootChance_le_third m hm) hl hu
  refine ⟨1 - z, by linarith, by linarith, ?_⟩
  rw [heq]
  unfold staggeredChance
  ring

theorem staggered_exp_parameters (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 ≤ -Real.log z / 3 ∧ Real.exp (-3 * (-Real.log z / 3)) = z := by
  have hlog : Real.log z ≤ 0 := Real.log_nonpos (le_of_lt hz0) hz1
  constructor
  · exact div_nonneg (neg_nonneg.mpr hlog) (by norm_num)
  · have heq : -3 * (-Real.log z / 3) = Real.log z := by ring
    rw [heq, Real.exp_log hz0]

theorem confidence_transfer {m : ℕ} {x p mu lo hi : ℝ}
    (hm : 1 ≤ m) (hp : Continuation m p) (hx : 0 < x)
    (hmu : mu = scoreMean x p) (hlo : lo ≤ mu) (hhi : mu ≤ hi) :
    lo / maxFailure m ≤ x ∧ x ≤ 3 * hi / 2 := by
  have h := (survival_interval m hm mu x hx).1 ⟨p, hp, hmu⟩
  constructor
  · have hq := maxFailure_pos m hm
    apply (div_le_iff₀ hq).2
    have hmul := (div_le_iff₀ hq).1 h.1
    linarith
  · linarith [h.2]

theorem balanced_relation (x y : ℝ) : 1 - balancedClade x y = balancedMean x y := by
  unfold balancedClade balancedMean
  ring

theorem collision_parameters :
    balancedMean (3 / 4) (1 / 2) = 13 / 24 ∧
    balancedMean (13 / 18) (3 / 4) = 13 / 24 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (0 : ℝ) < 13 / 18 ∧ (13 / 18 : ℝ) < 1 ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    (3 / 4 : ℝ) ≠ 13 / 18 := by
  norm_num [balancedMean]

theorem collision_all_samples (bs : List Bool) :
    scoreString (balancedMean (3 / 4) (1 / 2)) bs =
      scoreString (balancedMean (13 / 18) (3 / 4)) bs := by
  norm_num [balancedMean]

end CherryCalibration
