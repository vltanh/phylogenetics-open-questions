module
public import SmallDuplication.LowILS

@[expose] public noncomputable section

open scoped BigOperators
open MeasureTheory

namespace SmallDuplication

lemma pure_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R) :
    Integrable (fun ω => (pureCount (C.family ω) : ℝ)) C.law ∧
    Integrable (fun ω => (pureCount (C.family ω) : ℝ)^2) C.law ∧
    (∫ ω, (pureCount (C.family ω) : ℝ) ∂C.law) = physicalCopyMean D R ∧
    (∫ ω, (pureCount (C.family ω) : ℝ)^2 ∂C.law) ≤ secondBound D R := by
  simp only [pureCount, Nat.cast_sum]
  let X (i : Fin n) (ω : Ω) := ((C.family ω).pureCount i : ℝ)
  have h₁ : Integrable (fun ω => ∑ i, X i ω) C.law :=
    integrable_finsetSum _ (fun i _ => h.copy_integrable i)
  have h₂ : Integrable (fun ω => (n : ℝ) * ∑ i, X i ω ^ 2) C.law :=
    (integrable_finsetSum Finset.univ (fun i _ => h.copy_square_integrable i)).const_mul n
  have major (ω : Ω) : (∑ i, X i ω)^2 ≤ (n:ℝ) * ∑ i, X i ω ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1:ℝ)) (fun i => X i ω)
  have square : Integrable (fun ω => (∑ i, X i ω)^2) C.law := by
    apply h₂.mono' (h₁.aestronglyMeasurable.pow 2)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact major ω
  refine ⟨h₁, square, ?_, (integral_mono square h₂ major).trans ?_⟩
  · rw [integral_finsetSum _ (fun i _ => h.copy_integrable i)]
    simp only [physicalCopyMean, h.pure_mean]
  · unfold X
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => h.copy_square_integrable i)]
    calc
      _ ≤ (n:ℝ) * ∑ _i : Fin n, 2 * Real.exp (2 * R.duplication * D.height) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        rw [h.pure_second]
        apply (sub_le_self _ (Real.exp_pos _).le).trans
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hp.path_bounds i).2 (mul_nonneg (by norm_num) hp.duplication_nonneg))) (by norm_num)
      _ = secondBound D R := by simp [secondBound]; ring

private lemma margin_sq_le {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (ω : Ω) :
    (lowerMargin (C.family ω) S Q b)^2 ≤ (pureCount (C.family ω) : ℝ)^2 := by
  classical
  cases he : (C.family ω).proposalBirth with
  | false =>
    have hs : 1 ≤ n := le_trans (by decide) hp.quartets_exist
    simp only [lowerMargin, he, Bool.false_eq_true, ite_false, pureCount, h.no_birth_count ω he]
    split_ifs <;> simp <;> exact hs
  | true =>
    simp only [lowerMargin, he, ite_true]
    split <;> simp

/-- The lower score has the mean and second moment used by Chebyshev's inequality. -/
theorem lower_margin_moments {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (C : CoupledDLCoal (Ω := Ω) n) (S : Quartet n → Split)
    (D : Distances n) (R : Rates) (h : DLCoalLaws C S D R) (hp : ValidParameters D R)
    (Q : Quartet n) (b : Split) (hb : b ≠ S Q) :
    Integrable (fun ω => lowerMargin (C.family ω) S Q b) C.law ∧
    Integrable (fun ω => (lowerMargin (C.family ω) S Q b)^2) C.law ∧
    delta D R ≤ (∫ ω, lowerMargin (C.family ω) S Q b ∂C.law) ∧
    (∫ ω, (lowerMargin (C.family ω) S Q b)^2 ∂C.law) ≤ secondBound D R := by
  classical
  let _ := h.isProbability
  obtain ⟨iX, iX₂, eX, eX₂⟩ := pure_moments C S D R h hp
  let X (ω : Ω) := (pureCount (C.family ω) : ℝ)
  let E := {ω | (C.family ω).proposalBirth = false}
  let B := Eᶜ ∩ nonemptyOutcomes C
  let vote (a : Split) := {ω | (C.family ω).proposalBirth = false ∧ FamilyDisplays (C.family ω) Q a}
  have iB : Integrable (B.indicator X) C.law :=
    iX.indicator (h.birth_measurable.compl.inter h.nonempty_measurable)
  have iV (a : Split) : Integrable ((vote a).indicator (fun _ => (1:ℝ))) C.law :=
    (integrable_const _).indicator (h.quartet_measurable Q a)
  have expr : (fun ω => lowerMargin (C.family ω) S Q b) = fun ω =>
      (vote (S Q)).indicator (fun _ => (1:ℝ)) ω -
      (vote b).indicator (fun _ => (1:ℝ)) ω - B.indicator X ω := by
    funext ω
    cases he : (C.family ω).proposalBirth <;>
      simp [lowerMargin, Set.indicator_apply, vote, B, E, X, nonemptyOutcomes, he]
    split <;> simp
  have iL : Integrable (fun ω => lowerMargin (C.family ω) S Q b) C.law := by
    rw [expr]
    exact ((iV _).sub' (iV _)).sub' iB
  have major := margin_sq_le C S D R h hp Q b
  have iL₂ : Integrable (fun ω => (lowerMargin (C.family ω) S Q b)^2) C.law := by
    apply iX₂.mono' (iL.aestronglyMeasurable.pow 2)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact major ω
  refine ⟨iL, iL₂, ?_, (integral_mono iL₂ iX₂ major).trans eX₂⟩
  have bound : (∫ ω, B.indicator X ω ∂C.law) ≤
      physicalCopyMean D R - Real.exp (-R.duplication * D.total) * n := by
    have iE : Integrable (E.indicator (fun _ => (n:ℝ))) C.law :=
      (integrable_const _).indicator h.birth_measurable
    calc
      _ ≤ ∫ ω, X ω - E.indicator (fun _ => (n:ℝ)) ω ∂C.law := by
        apply integral_mono iB (iX.sub' iE)
        intro ω
        cases he : (C.family ω).proposalBirth with
        | false => simp [B, E, X, he, pureCount, h.no_birth_count ω he]
        | true =>
          simp [B, E, X, Set.indicator_apply, he]
          split <;> simp
      _ = _ := by
        unfold E X
        rw [integral_sub iX iE, eX, integral_indicator_const _ h.birth_measurable,
          measureReal_def, h.no_birth_probability, smul_eq_mul]
  have hmin : minSignal D R ≤ signal D R Q :=
    csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self Q)
  have weighted := mul_le_mul_of_nonneg_right hmin (Real.exp_pos (-R.duplication * D.total)).le
  unfold signal at weighted
  rw [expr, integral_sub ((iV _).sub' (iV _)) iB, integral_sub (iV _) (iV _)]
  unfold vote
  rw [integral_indicator_const _ (h.quartet_measurable Q (S Q)),
    integral_indicator_const _ (h.quartet_measurable Q b)]
  simp only [measureReal_def, h.no_birth_quartet, smul_eq_mul, mul_one, mscProbability,
    hb, ite_true, ite_false]
  unfold delta
  unfold physicalCopyMean at bound
  linarith only [weighted, bound]

/-- The explicit sufficient duplication-rate interval is nonempty. -/
theorem positive_duplication_interval {n : ℕ} (D : Distances n) (R : Rates)
    (hp : ValidParameters D R) :
    0 < rateLimit D R ∧ (R.duplication < rateLimit D R → 0 < delta D R) := by
  let _ : Nonempty (Quartet n) :=
    ⟨⟨Fin.castLEEmb hp.quartets_exist, Fin.strictMono_castLE hp.quartets_exist⟩⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) hp.quartets_exist)
  have pos : 0 < minSignal D R := by
    obtain ⟨Q, he⟩ := (Set.range_nonempty (signal D R)).csInf_mem (Set.finite_range _)
    unfold minSignal
    rw [← he, signal]
    exact mul_pos (Real.exp_pos _)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hp.internal_positive Q))))
  have large : 1 < 1 + minSignal D R / n := lt_add_of_pos_right _ (div_pos pos hn)
  refine ⟨div_pos (Real.log_pos large) hp.positive_total_height, ?_⟩
  intro hr
  have he := (Real.lt_log_iff_exp_lt (zero_lt_one.trans large)).mp
    ((lt_div_iff₀ hp.positive_total_height).mp hr)
  apply sub_pos.mpr
  calc
    _ ≤ ∑ _x : Fin n, Real.exp (R.duplication * D.height) := by
      exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hp.path_bounds i).2 hp.duplication_nonneg)
    _ = (n:ℝ) * Real.exp (R.duplication * D.height) := by simp
    _ < ((n:ℝ) + minSignal D R) * Real.exp (-R.duplication * D.total) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      calc
        _ = (n:ℝ) * Real.exp (R.duplication * (D.total + D.height)) := by
          rw [mul_add, Real.exp_add]
          ring
        _ < (n:ℝ) * (1 + minSignal D R / n) := mul_lt_mul_of_pos_left he hn
        _ = _ := by field_simp

end SmallDuplication
