module

public import SymmetrySpectrum.Main

@[expose] public section

namespace SymmetrySpectrumChallenge

open SymmetrySpectrum

/-- The supports of both individual indices. -/
theorem equal_spectra (n v : ℕ) (positive : 0 < n) :
    ((∃ t : Tree, leaves t = n ∧ j t = v) ↔ admissible n v) ∧
    ((∃ t : Tree, leaves t = n ∧ sni t = v) ↔ admissible n v) := by
  exact SymmetrySpectrum.equal_spectra n v positive

/-- One common realizing tree, built by grafting perfect blocks along a spine. -/
theorem simultaneous_spectrum (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ PerfectSpine t ∧ j t = v ∧ sni t = v ∧
        ∀ f : Tree → ℕ, (∀ u : Tree, j u ≤ f u ∧ f u ≤ sni u) → f t = v) ↔ admissible n v := by
  exact SymmetrySpectrum.simultaneous_spectrum n v positive

/-- Each integer-valued statistic lying between the two indices has the same support. -/
theorem sandwiched_spectrum (f : Tree → ℕ) (bound : ∀ t : Tree, j t ≤ f t ∧ f t ≤ sni t)
    (n v : ℕ) (positive : 0 < n) :
    (∃ t : Tree, leaves t = n ∧ f t = v) ↔ admissible n v := by
  exact SymmetrySpectrum.sandwiched_spectrum f bound n v positive

/-- The explicit finite set of values realizes the spectrum predicate. -/
theorem spectrum_mem (n v : ℕ) : v ∈ spectrum n ↔ admissible n v := by
  exact SymmetrySpectrum.spectrum_mem n v

/-- The number of attainable values. -/
theorem card_spectrum (n : ℕ) (size : 2 ≤ n) :
    (spectrum n).card = n - weight n - (if weight n = 1 ∧ 4 ≤ n then 1 else 0) := by
  exact SymmetrySpectrum.card_spectrum n size

/-- Base check for the smallest exceptional order. -/
theorem spectrum_four : spectrum 4 = {0, 2} := by
  exact SymmetrySpectrum.spectrum_four

end SymmetrySpectrumChallenge
