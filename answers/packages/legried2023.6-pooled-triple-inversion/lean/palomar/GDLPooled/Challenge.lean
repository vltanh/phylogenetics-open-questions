module

public import GDLPooled.ModelDefs

@[expose] public section

set_option linter.unusedVariables false

open scoped ENNReal
namespace GDLPooledChallenge

open GDLPooled

theorem summarize_GDL_stem : ∀ (internal a b c : DiscreteLaw ℕ) (t : Stem),
    summarize (stemLaw (blockLaw internal a b c) t) =
      TripleMoments.closed t.size
        (countMoment internal 1 * countMoment a 1)
        (countMoment internal 1 * countMoment b 1)
        (countMoment c 1)
        (countMoment internal 2 * countMoment a 1 * countMoment b 1) :=
  by
  sorry

theorem total_closed : ∀ (e : TripleExperiment) (hf : e.Finite) (hm : e.mean ≠ 0),
    e.total.toReal = e.mean ^ 2 * e.terminalFactor *
      tripleDenom (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion :=
  by
  sorry

theorem total_pos : ∀ (e : TripleExperiment) (hf : e.Finite) (h1 : 0 < e.moment 1)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor),
    0 < e.total.toReal :=
  by
  sorry

theorem discordance_closed : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor),
    e.discordance = tripleDiscord (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion :=
  by
  sorry

theorem concordance_closed : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor),
    e.concordance = tripleConcord (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion :=
  by
  sorry

theorem root_moment_degeneracy : ∀ (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞)
    (h3 : rootMoment root w 3 ≠ ∞),
    (rootMoment root w 1).toReal = (rootMoment root w 3).toReal ↔
      ∀ t, root.weight t * w t ≠ 0 → t.size ≤ 1 :=
  by
  sorry

theorem recover_dispersion_from_counts : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor),
    recoverDispersion (e.moment 1) (e.moment 2) (e.moment 3) e.signal = e.dispersion :=
  by
  sorry

theorem signal_eq_one_iff : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor),
    e.signal = 1 ↔ ∀ t, e.root.weight t * e.weight t ≠ 0 → t.size ≤ 1 :=
  by
  sorry

theorem geometricWeight_normalized : ∀ {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1),
    ∑' n, geometricWeight p q n = 1 :=
  by
  sorry

theorem geometric_moment_one : ∀ {law : DiscreteLaw ℕ} {p q : ℝ}
    (hlaw : IsGeometric law p q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1),
    countMoment law 1 = ENNReal.ofReal ((1 - p) / (1 - q)) :=
  by
  sorry

theorem geometric_moment_two : ∀ {law : DiscreteLaw ℕ} {p q : ℝ}
    (hlaw : IsGeometric law p q)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1),
    countMoment law 2 = ENNReal.ofReal ((1 - p) * (1 + q) / (1 - q) ^ 2) :=
  by
  sorry

theorem birth_death_count_dispersion : ∀ {law : DiscreteLaw ℕ} {birth death t : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ t)
    (hlaw : IsGeometric law (extinctionProb birth death t) (geometricRatio birth death t)),
    (countMoment law 2).toReal / (countMoment law 1).toReal ^ 2 - 1 =
      branchDispersion birth death t :=
  by
  sorry

theorem recover_birth_death_time : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hk : 0 < e.terminalFactor) {birth death time : ℝ}
    (hb : 0 ≤ birth) (hd : 0 ≤ death) (ht : 0 ≤ time) (hs : 0 < birth + death)
    (hlaw : IsGeometric e.internal (extinctionProb birth death time)
      (geometricRatio birth death time)),
    recoverTime birth death
      (recoverDispersion (e.moment 1) (e.moment 2) (e.moment 3) e.signal) = time :=
  by
  sorry

theorem birth_death_time_identifiable : ∀ (e f : TripleExperiment)
    (hefin : e.Finite) (hffin : f.Finite)
    (hM1 : e.moment 1 = f.moment 1) (hM2 : e.moment 2 = f.moment 2)
    (hM3 : e.moment 3 = f.moment 3)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hek : 0 < e.terminalFactor) (hfk : 0 < f.terminalFactor)
    {birth death s t : ℝ} (hb : 0 ≤ birth) (hd : 0 ≤ death)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hrates : 0 < birth + death)
    (helaw : IsGeometric e.internal (extinctionProb birth death s) (geometricRatio birth death s))
    (hflaw : IsGeometric f.internal (extinctionProb birth death t) (geometricRatio birth death t)),
    e.signal = f.signal ↔ s = t :=
  by
  sorry

theorem birth_death_zero_rates : ∀ (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hk : 0 < e.terminalFactor) {time : ℝ} (ht : 0 ≤ time)
    (hlaw : IsGeometric e.internal (extinctionProb 0 0 time) (geometricRatio 0 0 time)),
    e.signal = e.moment 1 / e.moment 3 :=
  by
  sorry

theorem pooled_time_signal_range : ∀ {M1 M2 M3 birth death δ : ℝ}
    (h3 : 0 < M3) (h2 : 0 < M2) (h13 : M1 < M3) (hrates : 0 < birth + death),
    (∃ t : ℝ, 0 ≤ t ∧ tripleSignal M1 M2 M3 (branchDispersion birth death t) = δ) ↔
      M1 / M3 ≤ δ ∧ δ < 1 ∧
        0 < 1 - (birth - death) * recoverDispersion M1 M2 M3 δ / (birth + death) :=
  by
  sorry

end GDLPooledChallenge
