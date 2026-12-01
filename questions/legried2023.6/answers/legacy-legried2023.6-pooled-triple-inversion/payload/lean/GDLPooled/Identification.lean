module

public import GDLPooled.Pooled

@[expose] public section

namespace GDLPooled

open scoped ENNReal

noncomputable section

theorem rootDiscord_zero_iff (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞) :
    rootDiscord root w = 0 ↔ ∀ t, root.weight t * w t ≠ 0 → t.size ≤ 1 := by
  change (∑' t, root.weight t * (w t * (discordCoeff t.size : ℝ≥0∞))) = 0 ↔ _
  rw [tsum_eq_zero_iff]
  constructor
  · intro h t ht
    have hz : (root.weight t * w t) * (discordCoeff t.size : ℝ≥0∞) = 0 := by
      simpa only [mul_assoc] using h t
    have hc := (mul_eq_zero.mp hz).resolve_left ht
    exact (discordCoeff_eq_zero_iff t.size).mp (Nat.cast_eq_zero.mp hc)
  · intro h t
    by_cases ht : root.weight t * w t = 0
    · rw [← mul_assoc, ht, zero_mul]
    have hc := (discordCoeff_eq_zero_iff t.size).mpr (h t ht)
    simp only [hc, Nat.cast_zero, mul_zero]

theorem root_moment_degeneracy (root : DiscreteLaw Stem) (w : Stem → ℝ≥0∞)
    (h3 : rootMoment root w 3 ≠ ∞) :
    (rootMoment root w 1).toReal = (rootMoment root w 3).toReal ↔
      ∀ t, root.weight t * w t ≠ 0 → t.size ≤ 1 := by
  rw [← rootDiscord_zero_iff]
  have hd := ne_top_of_le_ne_top h3 (rootDiscord_le_three root w)
  have he := rootDiscord_real root w h3
  constructor
  · intro h
    have hz : (rootDiscord root w).toReal = 0 := by rw [h] at he; simpa using he
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hd
  · intro h
    rw [h, ENNReal.toReal_zero] at he
    linarith

namespace TripleExperiment

theorem moment_two_pos (e : TripleExperiment) (hf : e.Finite) (h1 : 0 < e.moment 1) :
    0 < e.moment 2 := by
  have h2 := ne_top_of_le_ne_top hf.1 (rootMoment_two_le_three e.root e.weight)
  exact lt_of_lt_of_le h1 (ENNReal.toReal_mono h2 (rootMoment_one_le_two e.root e.weight))

theorem branching_iff (e : TripleExperiment) (hf : e.Finite) :
    e.moment 1 < e.moment 3 ↔
      ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size := by
  have he := root_moment_degeneracy e.root e.weight hf.1
  have hle : e.moment 1 ≤ e.moment 3 :=
    ENNReal.toReal_mono hf.1 (rootMoment_one_le_three e.root e.weight)
  constructor
  · intro h
    by_contra hn
    have hz : e.moment 1 = e.moment 3 := he.mpr (by
      intro t ht
      have hn' : ¬ 2 ≤ t.size := fun hh => hn ⟨t, ht, hh⟩
      omega)
    exact (ne_of_lt h) hz
  · rintro ⟨t, ht, hn⟩
    apply lt_of_le_of_ne hle
    intro hh
    have hs := he.mp hh t ht
    omega

/-- The count-law inverse needs no extra assumption on the second ancestral
moment: positivity follows from the first moment. -/
theorem recover_dispersion_from_counts (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1)
    (hbranch : ∃ t, e.root.weight t * e.weight t ≠ 0 ∧ 2 ≤ t.size)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    recoverDispersion (e.moment 1) (e.moment 2) (e.moment 3) e.signal = e.dispersion := by
  exact recover_dispersion e hf h1 (ne_of_gt (moment_two_pos e hf h1))
    (ne_of_lt ((branching_iff e hf).mpr hbranch)) hm hk

theorem signal_eq_one_iff (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    e.signal = 1 ↔ ∀ t, e.root.weight t * e.weight t ≠ 0 → t.size ≤ 1 := by
  constructor
  · intro h
    apply (root_moment_degeneracy e.root e.weight hf.1).mp
    by_contra hne
    have hle : e.moment 1 ≤ e.moment 3 :=
      ENNReal.toReal_mono hf.1 (rootMoment_one_le_three e.root e.weight)
    have hlt : e.moment 1 < e.moment 3 := lt_of_le_of_ne hle hne
    have hs := tripleSignal_lt_one (M1 := e.moment 1) (M2 := e.moment 2)
      (moment_three_pos e hf h1) ENNReal.toReal_nonneg hlt (dispersion_nonneg e hf hm)
    rw [← signal_closed e hf h1 hm hk, h] at hs
    exact (lt_irrefl 1) hs
  · intro h
    exact no_signal_if_single_lineage e hf h1
      ((root_moment_degeneracy e.root e.weight hf.1).mpr h) hm hk

end TripleExperiment

end

end GDLPooled
