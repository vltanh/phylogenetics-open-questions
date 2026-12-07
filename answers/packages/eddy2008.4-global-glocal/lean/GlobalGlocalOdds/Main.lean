module

public import GlobalGlocalOdds.Defs

@[expose] public section

set_option autoImplicit false

namespace GlobalGlocalOdds

open scoped BigOperators
open Finset MeasureTheory ProbabilityTheory

private theorem background_pos (a : Letter) : 0 < background a := by
  fin_cases a <;> norm_num [background]

private theorem path_letter_pos (r : Bool) (a : Letter) : 0 < pathLetterOdds r a := by
  cases r <;> fin_cases a <;> norm_num [pathLetterOdds, emission, background]

private theorem letter_pos (m : ScoreMode) (a : Letter) : 0 < letterOdds m a := by
  cases m
  · exact add_pos (path_letter_pos true a) (path_letter_pos false a)
  · exact lt_of_lt_of_le (path_letter_pos true a) (le_max_left _ _)

private theorem exp_window {L : ℕ} (m : ScoreMode) (n i : ℕ) (w : Word L) :
    Real.exp (windowScore m n i w) =
      ∏ j : Fin n, letterOdds m (wordAt w (i + 2*j.val + 1)) := by
  simp [windowScore, Real.exp_sum, Real.exp_log, letter_pos]

private theorem finiteMax_attained {A : Type} {s : Finset A} (hs : s.Nonempty) (f : A → ℝ) :
    ∃ i ∈ s, finiteMax s f = f i := by
  simpa [finiteMax, hs] using exists_mem_eq_sup' hs f

private theorem le_finiteMax {A : Type} {s : Finset A} {f : A → ℝ} {i : A} (hi : i ∈ s) :
    f i ≤ finiteMax s f := by
  rw [finiteMax, dite_eq_left (show s.Nonempty from ⟨i, hi⟩)]
  exact Finset.le_sup' f hi

private theorem sum_paths {n L : ℕ} (w : Word L) (i : ℕ) :
    (∑ χ : Fin n → Bool, pathOdds w i χ) = Real.exp (windowScore .forward n i w) := by
  classical
  rw [exp_window]
  simp only [pathOdds, letterOdds]
  rw [← Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    pathLetterOdds b (wordAt w (i + 2*j.val + 1)))]
  apply Finset.prod_congr rfl
  intro j _
  simp [add_comm]

private theorem max_paths {n L : ℕ} (w : Word L) (i : ℕ) :
    finiteMax univ (fun χ : Fin n → Bool => pathOdds w i χ) =
      Real.exp (windowScore .viterbi n i w) := by
  classical
  let f (j : Fin n) (b : Bool) := pathLetterOdds b (wordAt w (i + 2*j.val + 1))
  let best (j : Fin n) : Bool := decide (f j false ≤ f j true)
  have hbest (j : Fin n) : f j (best j) = max (f j true) (f j false) := by
    by_cases hj : f j false ≤ f j true
    · simp [best, hj]
    · simp [best, hj, max_eq_right (le_of_not_ge hj)]
  rw [exp_window]
  change finiteMax univ (fun χ : Fin n → Bool => ∏ j, f j (χ j)) =
    ∏ j : Fin n, max (f j true) (f j false)
  obtain ⟨χ, _, hχ⟩ := finiteMax_attained univ_nonempty (fun χ : Fin n → Bool => ∏ j, f j (χ j))
  apply le_antisymm
  · rw [hχ]
    apply Finset.prod_le_prod₀ (fun j _ => (path_letter_pos _ _).le)
    intro j _
    cases χ j
    · exact le_max_right _ _
    · exact le_max_left _ _
  · simp_rw [← hbest]
    exact le_finiteMax (f := fun χ : Fin n → Bool => ∏ j, f j (χ j)) (mem_univ best)

private theorem exp_finiteMax {A : Type} {s : Finset A} (hs : s.Nonempty) (f : A → ℝ) :
    Real.exp (finiteMax s f) = finiteMax s (fun i => Real.exp (f i)) := by
  obtain ⟨i, hi, he⟩ := finiteMax_attained hs f
  obtain ⟨j, hj, hf⟩ := finiteMax_attained hs (fun i => Real.exp (f i))
  exact le_antisymm
    (he ▸ le_finiteMax (f := fun i => Real.exp (f i)) hi)
    (hf ▸ Real.exp_le_exp.mpr (le_finiteMax (f := f) hj))

private theorem placement_pos (n L : ℕ) (hL : coreLength n ≤ L) : 0 < placementCount n L := by
  unfold placementCount
  omega

theorem finite_path_factorization {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w) = oddsFromPaths mode n w := by
  have hm := placement_pos n L hL
  have hreal : 0 < (placementCount n L : ℝ) := by exact_mod_cast hm
  cases mode
  · simp only [glocalScore, oddsFromPaths, sum_paths]
    apply Real.exp_log
    exact div_pos (Finset.sum_pos (fun i _ => Real.exp_pos _) (show (range (placementCount n L)).Nonempty from ⟨0, mem_range.mpr hm⟩)) hreal
  · simp only [glocalScore, oddsFromPaths, max_paths]
    rw [Real.exp_sub, Real.exp_log hreal, exp_finiteMax (show (range (placementCount n L)).Nonempty from ⟨0, mem_range.mpr hm⟩)]

theorem global_single_window (mode : ScoreMode) (n : ℕ) (w : Word (coreLength n)) :
    glocalScore mode n w = globalScore mode n w := by
  have hm : placementCount n (coreLength n) = 1 := by unfold placementCount; omega
  cases mode <;> simp [glocalScore, globalScore, hm, finiteMax]

theorem forward_scan_bounds {L : ℕ} (n : ℕ) (hL : coreLength n ≤ L) (w : Word L) :
    let M := placementCount n L
    let peak := finiteMax (Finset.range M) (fun i => windowScore .forward n i w)
    peak - Real.log (M : ℝ) ≤ glocalScore .forward n w ∧ glocalScore .forward n w ≤ peak := by
  let m := placementCount n L
  let s := Finset.range m
  let f (i : ℕ) := windowScore .forward n i w
  let total := ∑ i ∈ s, Real.exp (f i)
  let peak := finiteMax s f
  have hm := placement_pos n L hL
  have hreal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnonempty : s.Nonempty := ⟨0, mem_range.mpr hm⟩
  obtain ⟨i, hi, he⟩ := finiteMax_attained hnonempty f
  have htotal : 0 < total := Finset.sum_pos (fun j _ => Real.exp_pos _) hnonempty
  have hlo : Real.exp peak ≤ total := by
    change peak = f i at he
    rw [he]
    exact Finset.single_le_sum (f := fun j => Real.exp (f j)) (fun j _ => (Real.exp_pos _).le) hi
  have hup : total ≤ (m : ℝ) * Real.exp peak := calc
    total ≤ ∑ j ∈ s, Real.exp peak :=
      Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr (le_finiteMax (f := f) hj)
    _ = (m : ℝ) * Real.exp peak := by simp [s, nsmul_eq_mul]
  change peak - Real.log (m : ℝ) ≤ Real.log (total / m) ∧ Real.log (total / m) ≤ peak
  rw [Real.log_div htotal.ne' hreal.ne']
  constructor
  · have hh := Real.log_le_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at hh
    linarith
  · have hh := Real.log_le_log htotal hup
    rw [Real.log_mul hreal.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
    linarith

theorem emission_normalization :
    (∑ a : Letter, background a) = 1 ∧ ∀ route, (∑ a : Letter, emission route a) = 1 := by
  constructor
  · norm_num [Fin.sum_univ_succ, background]
  · intro b
    cases b <;> norm_num [Fin.sum_univ_succ, emission]

theorem unit_tilt_masses :
    tiltedMass .forward 1 = 1 ∧ tiltedMass .viterbi 1 = 7 / 8 := by
  simp only [tiltedMass, one_mul, increment, Real.exp_log (letter_pos _ _)]
  norm_num [Fin.sum_univ_succ, letterOdds, pathLetterOdds, emission, background, max_def]

private theorem tilted_pos (m : ScoreMode) (t : ℝ) : 0 < tiltedMass m t :=
  Finset.sum_pos (fun a _ => mul_pos (background_pos a) (Real.exp_pos _)) univ_nonempty

private theorem cumulant_lower_term (m : ScoreMode) (t : ℝ) (a : Letter) :
    Real.log (background a) + t * increment m a ≤ cumulant m t := by
  have hsum : background a * Real.exp (t * increment m a) ≤ tiltedMass m t :=
    Finset.single_le_sum (f := fun a => background a * Real.exp (t * increment m a))
      (fun b _ => mul_nonneg (background_pos b).le (Real.exp_pos _).le) (mem_univ a)
  have hlog := Real.log_le_log (mul_pos (background_pos a) (Real.exp_pos _)) hsum
  rw [Real.log_mul (background_pos a).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  exact hlog

private theorem rate_bdd (m : ScoreMode) {a : ℝ}
    (hmin : increment m 2 ≤ a) (hmax : a ≤ increment m 0) :
    BddAbove (Set.range fun t : ℝ => t * a - cumulant m t) := by
  refine ⟨max (-Real.log (background 2)) (-Real.log (background 0)), ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases h : 0 ≤ t
  · have ht := mul_le_mul_of_nonneg_left hmax h
    exact (show t * a - cumulant m t ≤ -Real.log (background 0) by
      linarith [cumulant_lower_term m t 0]).trans (le_max_right _ _)
  · have ht := mul_le_mul_of_nonpos_left hmin (le_of_not_ge h)
    exact (show t * a - cumulant m t ≤ -Real.log (background 2) by
      linarith [cumulant_lower_term m t 2]).trans (le_max_left _ _)

private theorem increment_floor_negative (m : ScoreMode) : increment m 2 < 0 := by
  unfold increment
  apply Real.log_neg (letter_pos _ _)
  cases m <;> norm_num [letterOdds, pathLetterOdds, emission, background, max_def]

private theorem cumulant_derivative (m : ScoreMode) (t : ℝ) :
    HasDerivAt (cumulant m) (tiltedMean m t) t := by
  have hmass : HasDerivAt (tiltedMass m)
      (∑ a : Letter, background a * Real.exp (t * increment m a) * increment m a) t := by
    unfold tiltedMass
    apply HasDerivAt.fun_sum
    intro a _
    have h := (((hasDerivAt_id t).mul_const (increment m a)).exp).const_mul (background a)
    simpa only [id_eq, one_mul, mul_assoc] using h
  exact hmass.log (tilted_pos m t).ne'

private theorem forward_rate_at_tilt :
    ∀ t : ℝ, t * tiltedMean .forward 1 - cumulant .forward t ≤ tiltedMean .forward 1 := by
  intro t
  let w (a : Letter) := background a * Real.exp (increment .forward a)
  let f (a : Letter) := (t - 1) * increment .forward a
  have hw (a : Letter) : 0 ≤ w a := (mul_pos (background_pos _) (Real.exp_pos _)).le
  have hwsum : (∑ a, w a) = 1 := by
    simpa only [tiltedMass, one_mul] using unit_tilt_masses.1
  have htilt : tiltedMean .forward 1 = ∑ a, w a * increment .forward a := by
    simp [tiltedMean, w, unit_tilt_masses.1]
  have hexp : Real.exp (∑ a, w a * f a) ≤ ∑ a, w a * Real.exp (f a) := by
    simpa only [smul_eq_mul] using
      convexOn_exp.map_sum_le (fun a _ => hw a) hwsum (fun a _ => Set.mem_univ (f a))
  have hleft : (∑ a, w a * f a) = (t - 1) * tiltedMean .forward 1 := by
    rw [htilt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold f
    ring
  have hright : (∑ a, w a * Real.exp (f a)) = tiltedMass .forward t := by
    apply Finset.sum_congr rfl
    intro a _
    unfold w f
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hleft, hright] at hexp
  have h := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at h
  change (t - 1) * tiltedMean .forward 1 ≤ cumulant .forward t at h
  linarith

theorem nonunit_logarithmic_rates (a : ℝ) (ha : 0 < a) :
    (a < increment .forward 0 → a ≤ rate .forward a ∧
      (rate .forward a = a ↔ a = tiltedMean .forward 1)) ∧
    (a < increment .viterbi 0 → a < rate .viterbi a) := by
  constructor
  · intro hmax
    have hbounded := rate_bdd .forward ((increment_floor_negative _).le.trans ha.le) hmax.le
    have hle (t : ℝ) : t * a - cumulant .forward t ≤ rate .forward a :=
      le_csSup hbounded ⟨t, rfl⟩
    have hunit : cumulant .forward 1 = 0 := by simp [cumulant, unit_tilt_masses.1]
    refine ⟨by simpa [hunit] using hle 1, ?_, ?_⟩
    · intro heq
      have hm : IsMaxOn (fun t => t * a - cumulant .forward t) Set.univ 1 := by
        intro t _
        simpa [hunit, heq] using hle t
      have hd := ((hasDerivAt_id (1 : ℝ)).mul_const a).sub (cumulant_derivative .forward 1)
      exact sub_eq_zero.mp (by
        simpa using (hm.isLocalMax Filter.univ_mem).hasDerivAt_eq_zero hd)
    · intro heq
      apply le_antisymm _ (by simpa [hunit] using hle 1)
      refine csSup_le ⟨_, ⟨1, rfl⟩⟩ ?_
      rintro _ ⟨t, rfl⟩
      simpa [heq] using forward_rate_at_tilt t
  · intro hmax
    have hbounded := rate_bdd .viterbi ((increment_floor_negative _).le.trans ha.le) hmax.le
    have hle : 1 * a - cumulant .viterbi 1 ≤ rate .viterbi a :=
      le_csSup hbounded ⟨1, rfl⟩
    have hunit : cumulant .viterbi 1 < 0 := Real.log_neg (by rw [unit_tilt_masses.2]; norm_num)
      (by rw [unit_tilt_masses.2]; norm_num)
    linarith

private theorem null_variance_pos (m : ScoreMode) : 0 < nullVariance m := by
  have horder : increment m 2 < increment m 0 := by
    unfold increment
    apply Real.log_lt_log (letter_pos _ _)
    cases m <;> norm_num [letterOdds, pathLetterOdds, emission, background, max_def]
  have hnonneg (a : Letter) :
      0 ≤ background a * (increment m a - nullMean m)^2 :=
    mul_nonneg (background_pos _).le (sq_nonneg _)
  have hle : 0 ≤ nullVariance m := Finset.sum_nonneg fun a _ => hnonneg a
  by_contra! hz
  have heq := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnonneg a)).mp (le_antisymm hz hle)
  have hs (a : Letter) : increment m a = nullMean m := by
    have h := (mul_eq_zero.mp (heq a (mem_univ _))).resolve_left (background_pos a).ne'
    nlinarith
  linarith [hs 0, hs 2]

private lemma null_integral (f : Letter → ℝ) :
    (∫ a, f a ∂nullPMF.toMeasure) = ∑ a, background a * f a := by
  simp only [PMF.integral_eq_sum, nullPMF, PMF.ofFintype_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [ENNReal.toReal_ofReal (background_pos a).le]

private theorem global_uses_odd_indices (m : ScoreMode) (n : ℕ) (stream : ℕ → Letter) :
    globalScore m n (prefixWord (coreLength n) stream) =
      ∑ j ∈ Finset.range n, increment m (stream (2*j+1)) := by
  unfold globalScore windowScore
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h : 2 * j.val + 1 < coreLength n := by
    have hj := j.isLt
    unfold coreLength
    omega
  simp [wordAt, h, prefixWord, increment]

theorem global_normal_limit (m : ScoreMode) :
    TendstoInDistribution (standardizedGlobal m) Filter.atTop (fun x : ℝ => x)
      (fun _ => nullStream) (gaussianReal 0 1) := by
  let X (a : Letter) := (increment m a - nullMean m) / Real.sqrt (nullVariance m)
  let Y (j : ℕ) (stream : ℕ → Letter) := X (stream (2*j+1))
  have hX : Measurable X := measurable_of_countable X
  have hY (j : ℕ) : Measurable (Y j) := hX.comp (measurable_pi_apply (2*j+1))
  have hmap (j : ℕ) : nullStream.map (fun stream => stream (2*j+1)) = nullPMF.toMeasure :=
    Measure.infinitePi_map_eval _ _
  have hind : iIndepFun Y nullStream := by
    have hbase : iIndepFun (fun (j : ℕ) (s : ℕ → Letter) => X (s j)) nullStream :=
      iIndepFun_infinitePi (X := fun _ => X) (fun _ => hX)
    exact hbase.precomp (g := fun j : ℕ => 2*j+1) (by intro a b h; dsimp at h; omega)
  have hEval (j : ℕ) : Measurable (fun (s : ℕ → Letter) => s (2*j+1)) :=
    measurable_pi_apply (2*j+1)
  have hmapX (j : ℕ) : nullStream.map (Y j) = nullPMF.toMeasure.map X := by
    change nullStream.map (X ∘ fun (s : ℕ → Letter) => s (2*j+1)) = _
    rw [← Measure.map_map hX (hEval j), hmap j]
  have hid (j : ℕ) : IdentDistrib (Y j) (Y 0) nullStream nullStream :=
    ⟨(hY j).aemeasurable, (hY 0).aemeasurable, (hmapX j).trans (hmapX 0).symm⟩
  have h_int (j : ℕ) (f : Letter → ℝ) :
      (∫ stream, f (stream (2*j+1)) ∂nullStream) = ∑ a, background a * f a := by
    rw [← integral_map (hEval j).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, hmap j, null_integral]
  have hmean : (∫ stream, Y 0 stream ∂nullStream) = 0 := by
    change (∫ stream, X (stream (2*0+1)) ∂nullStream) = 0
    rw [h_int]
    simp only [X, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, emission_normalization.1, one_mul]
    rw [← nullMean, sub_self, zero_div]
  have hvar : (∫ stream, (Y 0 ^ 2) stream ∂nullStream) = 1 := by
    change (∫ stream, X (stream (2*0+1))^2 ∂nullStream) = 1
    rw [h_int 0 (fun a => (X a)^2)]
    simp only [X, div_pow, ← mul_div_assoc, ← Finset.sum_div]
    rw [← nullVariance, Real.sq_sqrt (null_variance_pos m).le,
      div_self (null_variance_pos m).ne']
  have hnormal : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  convert tendstoInDistribution_inv_sqrt_mul_sum hnormal hmean hvar hind hid using 1
  funext n stream
  unfold standardizedGlobal
  rw [global_uses_odd_indices]
  simp [Y, X, ← Finset.sum_div, Finset.sum_sub_distrib, nsmul_eq_mul]

theorem raw_length_offset {L : ℕ} (mode : ScoreMode) (n : ℕ)
    (hL : coreLength n ≤ L) (w : Word L) :
    Real.exp (glocalScore mode n w + rawOffset n L) = rawProfileOdds mode n w := by
  have hL' : 0 < (L : ℝ) := by
    exact_mod_cast (show 0 < L from (by simp [coreLength] : 0 < coreLength n).trans_le hL)
  have hp (c : ℝ) (hc : 0 < c) : 0 < (L : ℝ) / (L + c) :=
    div_pos hL' (by positivity)
  have hq (c : ℝ) (hc : 0 < c) : 0 < 1 - (L : ℝ) / (L + c) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hnull : 0 < nullLengthMass L :=
    mul_pos (hq 1 (by norm_num)) (pow_pos (hp 1 (by norm_num)) _)
  have hflank : 0 < placementLengthMass n L :=
    mul_pos (pow_pos (hq 2 (by norm_num)) _) (pow_pos (hp 2 (by norm_num)) _)
  have hcount : 0 < (placementCount n L : ℝ) := by
    exact_mod_cast placement_pos n L hL
  rw [Real.exp_add, finite_path_factorization mode n hL w, rawOffset,
    Real.exp_log (div_pos (mul_pos hcount hflank) hnull)]
  cases mode <;> simp only [oddsFromPaths, rawProfileOdds] <;>
    field_simp [hcount.ne', hnull.ne']

theorem null_prefix_probability (L : ℕ) (event : Word L → Prop) :
    (nullStream {s | event (prefixWord L s)}).toReal = nullProb event := by
  classical
  have hprefix : Measurable (prefixWord L) :=
    measurable_pi_iff.mpr (fun a => measurable_pi_apply a.val)
  have hmap : nullStream.map (prefixWord L) = Measure.pi (fun _ : Fin L => nullPMF.toMeasure) := by
    unfold nullStream prefixWord
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  let eventSet : Set (Word L) := {w | event w}
  change (nullStream ((prefixWord L) ⁻¹' eventSet)).toReal = _
  rw [← Measure.map_apply hprefix (eventSet.to_countable.measurableSet), hmap]
  rw [← Measure.tsum_indicator_apply_singleton _ _ eventSet.to_countable.measurableSet,
    tsum_fintype, ENNReal.toReal_sum (fun w _ => by
      by_cases hw : w ∈ eventSet
      · rw [Set.indicator_of_mem hw]
        exact measure_ne_top _ _
      · simp [hw])]
  unfold nullProb
  apply Finset.sum_congr rfl
  intro w _
  unfold eventSet
  by_cases hw : event w
  · simp [hw, ENNReal.toReal_prod,
      nullPMF, ENNReal.toReal_ofReal (background_pos _).le]
  · simp [hw]

end GlobalGlocalOdds
