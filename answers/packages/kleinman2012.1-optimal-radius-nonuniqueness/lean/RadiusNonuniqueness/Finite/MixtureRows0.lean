import RadiusNonuniqueness.Finite.Relabeling
import RadiusNonuniqueness.Finite.FastTables

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RadiusNonuniqueness

theorem mixture_row_0 (u : TreeId) (hne : (0 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 0 u := by
  have checked : ∀ v : TreeId, (0 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 0 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_1 (u : TreeId) (hne : (1 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 1 u := by
  have checked : ∀ v : TreeId, (1 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 1 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_2 (u : TreeId) (hne : (2 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 2 u := by
  have checked : ∀ v : TreeId, (2 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 2 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_3 (u : TreeId) (hne : (3 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 3 u := by
  have checked : ∀ v : TreeId, (3 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 3 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_4 (u : TreeId) (hne : (4 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 4 u := by
  have checked : ∀ v : TreeId, (4 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 4 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_5 (u : TreeId) (hne : (5 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 5 u := by
  have checked : ∀ v : TreeId, (5 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 5 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_6 (u : TreeId) (hne : (6 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 6 u := by
  have checked : ∀ v : TreeId, (6 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 6 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_7 (u : TreeId) (hne : (7 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 7 u := by
  have checked : ∀ v : TreeId, (7 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 7 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_8 (u : TreeId) (hne : (8 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 8 u := by
  have checked : ∀ v : TreeId, (8 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 8 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_9 (u : TreeId) (hne : (9 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 9 u := by
  have checked : ∀ v : TreeId, (9 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 9 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_10 (u : TreeId) (hne : (10 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 10 u := by
  have checked : ∀ v : TreeId, (10 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 10 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_11 (u : TreeId) (hne : (11 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 11 u := by
  have checked : ∀ v : TreeId, (11 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 11 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_12 (u : TreeId) (hne : (12 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 12 u := by
  have checked : ∀ v : TreeId, (12 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 12 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_13 (u : TreeId) (hne : (13 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 13 u := by
  have checked : ∀ v : TreeId, (13 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 13 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem mixture_row_14 (u : TreeId) (hne : (14 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastMixtureTable) 14 u := by
  have checked : ∀ v : TreeId, (14 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastMixtureTable) 14 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

end RadiusNonuniqueness
