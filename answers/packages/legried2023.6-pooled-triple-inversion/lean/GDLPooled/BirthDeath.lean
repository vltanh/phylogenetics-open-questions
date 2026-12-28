module

public import GDLPooled.Geometric

@[expose] public section

namespace GDLPooled

noncomputable section

theorem birth_death_count_mean_pos {law : DiscreteLaw ℕ} {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t)
    (hlaw : IsGeometric law (extinctionProb birth death t) (geometricRatio birth death t)) :
    0 < (countMoment law 1).toReal := by
  obtain ⟨hp0, hp1, hq0, hq1⟩ := count_parameters_valid hb hd ht
  rw [geometric_moment_one hlaw hp0 hp1.le hq0 hq1, ENNReal.toReal_ofReal (by positivity)]
  exact div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1)

namespace TripleExperiment

/-- The closed inverse recovers the actual internal branch length from the
pooled topology signal in the explicit birth--death count-law model. -/
theorem recover_birth_death_time (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hk : 0 < e.terminalFactor) {birth death time : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ time) (hs : 0 < birth + death)
    (hlaw : IsGeometric e.internal (extinctionProb birth death time)
      (geometricRatio birth death time)) :
    recoverTime birth death
      (recoverDispersion (e.moment 1) (e.moment 2) (e.moment 3) e.signal) = time := by
  have hm : 0 < e.mean := birth_death_count_mean_pos hb hd ht hlaw
  rw [recover_dispersion_from_counts e hf h1 hbranch hm hk]
  have he : e.dispersion = branchDispersion birth death time :=
    birth_death_count_dispersion hb hd ht hlaw
  rw [he]
  exact recoverTime_branchDispersion (ne_of_gt hs)

/-- Among experiments with the same first three weighted ancestral moments and known rates,
the pooled topology signal identifies the internal branch length uniquely.
The terminal count laws may differ. -/
theorem birth_death_time_identifiable (e f : TripleExperiment)
    (hefin : e.Finite) (hffin : f.Finite)
    (hM1 : e.moment 1 = f.moment 1) (hM2 : e.moment 2 = f.moment 2)
    (hM3 : e.moment 3 = f.moment 3)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hek : 0 < e.terminalFactor) (hfk : 0 < f.terminalFactor)
    {birth death s t : ℝ} (hb : 0 ≤ birth) (hd : 0 ≤ death)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hrates : 0 < birth + death)
    (helaw : IsGeometric e.internal (extinctionProb birth death s) (geometricRatio birth death s))
    (hflaw : IsGeometric f.internal (extinctionProb birth death t) (geometricRatio birth death t)) :
    e.signal = f.signal ↔ s = t := by
  have hf1 : 0 < f.moment 1 := by rw [← hM1]; exact h1
  have hfbranch : ∃ u, f.root.weight u * f.weight u ≠ 0 ∧ 2 ≤ u.size := by
    apply (branching_iff f hffin).mp
    rw [← hM1, ← hM3]
    exact (branching_iff e hefin).mpr hbranch
  have hmE : 0 < e.mean := birth_death_count_mean_pos hb hd hs helaw
  have hmF : 0 < f.mean := birth_death_count_mean_pos hb hd ht hflaw
  constructor
  · intro hsignal
    have hiE := recover_birth_death_time e hefin h1 hbranch hek hb hd hs hrates helaw
    have hiF := recover_birth_death_time f hffin hf1 hfbranch hfk hb hd ht hrates hflaw
    rw [hsignal, hM1, hM2, hM3] at hiE
    exact hiE.symm.trans hiF
  · intro htime
    have hdE : e.dispersion = branchDispersion birth death s :=
      birth_death_count_dispersion hb hd hs helaw
    have hdF : f.dispersion = branchDispersion birth death t :=
      birth_death_count_dispersion hb hd ht hflaw
    rw [signal_closed e hefin h1 hmE hek, signal_closed f hffin hf1 hmF hfk,
      hdE, hdF, htime, hM1, hM2, hM3]

theorem birth_death_zero_rates (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hk : 0 < e.terminalFactor) {time : ℝ} (ht : 0 ≤ time)
    (hlaw : IsGeometric e.internal (extinctionProb 0 0 time) (geometricRatio 0 0 time)) :
    e.signal = e.moment 1 / e.moment 3 := by
  have hm : 0 < e.mean := birth_death_count_mean_pos (by rfl) (by rfl) ht hlaw
  have hd : e.dispersion = branchDispersion 0 0 time :=
    birth_death_count_dispersion (by rfl) (by rfl) ht hlaw
  rw [signal_closed e hf h1 hm hk, hd]
  simp [branchDispersion, tripleSignal, tripleDenom]

end TripleExperiment

/-- Exact range in directly checkable inverse coordinates; it includes the
supercritical saturation constraint and the critical case. -/
theorem pooled_time_signal_range {M1 M2 M3 birth death δ : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3) (hrates : 0 < birth + death) :
    (∃ t : ℝ, 0 ≤ t ∧ tripleSignal M1 M2 M3 (branchDispersion birth death t) = δ) ↔
      M1 / M3 ≤ δ ∧ δ < 1 ∧
        0 < 1 - (birth - death) * recoverDispersion M1 M2 M3 δ / (birth + death) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hτ := branchDispersion_nonneg hrates ht
    refine ⟨tripleSignal_lower h3 h2.le h13.le hτ,
      tripleSignal_lt_one h3 h2.le h13 hτ, ?_⟩
    rw [recoverDispersion_signal (ne_of_gt h2) (ne_of_lt h13)
      (ne_of_gt (tripleDenom_pos h3 h2.le hτ))]
    exact branchDispersion_feasible (ne_of_gt hrates)
  · rintro ⟨hlo, hhi, hfeasible⟩
    have hτ := recoverDispersion_nonneg h3 h2 hlo hhi
    refine ⟨recoverTime birth death (recoverDispersion M1 M2 M3 δ),
      recoverTime_nonneg hrates hτ hfeasible, ?_⟩
    rw [branchDispersion_recoverTime (ne_of_gt hrates) hfeasible]
    exact tripleSignal_recoverDispersion (ne_of_gt h2) (ne_of_lt h13) (ne_of_lt hhi)

end

end GDLPooled
