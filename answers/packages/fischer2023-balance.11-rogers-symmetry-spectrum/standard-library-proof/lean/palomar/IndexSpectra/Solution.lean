module

public import IndexSpectra.Main

@[expose] public section

namespace IndexSpectraChallenge
open IndexSpectra

theorem admissible_realized (n k : Nat) (h : Admissible n k) :
    Realizes n k := by
  exact IndexSpectra.admissible_realized n k h

theorem rogers_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ rogers t=k) ↔ Admissible n k := by
  exact IndexSpectra.rogers_spectrum n k

theorem symmetry_spectrum (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ symmetry t=k) ↔ Admissible n k := by
  exact IndexSpectra.symmetry_spectrum n k

theorem spectra_equal (n : Nat) :
    spectrum rogers n = spectrum symmetry n := by
  exact IndexSpectra.spectra_equal n

theorem spectrum_card_equal (n : Nat) :
    spectrumCount rogers n = spectrumCount symmetry n := by
  exact IndexSpectra.spectrum_card_equal n

theorem intermediate_spectrum (index : Tree → Nat)
    (lower : ∀ t, rogers t ≤ index t) (upper : ∀ t, index t ≤ symmetry t)
    (n k : Nat) :
    (∃ t : Tree, leaves t=n ∧ index t=k) ↔ Admissible n k := by
  exact IndexSpectra.intermediate_spectrum index lower upper n k

end IndexSpectraChallenge
