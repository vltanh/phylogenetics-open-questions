import RadiusNonuniqueness.Finite.MixtureCone
import RadiusNonuniqueness.Finite.FastTables

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace RadiusNonuniqueness

theorem bme_row_0 (u : TreeId) (hne : (0 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 0 u := by
  have checked : ∀ v : TreeId, (0 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 0 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_1 (u : TreeId) (hne : (1 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 1 u := by
  have checked : ∀ v : TreeId, (1 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 1 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_2 (u : TreeId) (hne : (2 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 2 u := by
  have checked : ∀ v : TreeId, (2 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 2 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_3 (u : TreeId) (hne : (3 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 3 u := by
  have checked : ∀ v : TreeId, (3 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 3 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_4 (u : TreeId) (hne : (4 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 4 u := by
  have checked : ∀ v : TreeId, (4 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 4 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_5 (u : TreeId) (hne : (5 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 5 u := by
  have checked : ∀ v : TreeId, (5 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 5 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_6 (u : TreeId) (hne : (6 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 6 u := by
  have checked : ∀ v : TreeId, (6 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 6 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_7 (u : TreeId) (hne : (7 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 7 u := by
  have checked : ∀ v : TreeId, (7 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 7 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_8 (u : TreeId) (hne : (8 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 8 u := by
  have checked : ∀ v : TreeId, (8 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 8 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_9 (u : TreeId) (hne : (9 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 9 u := by
  have checked : ∀ v : TreeId, (9 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 9 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_10 (u : TreeId) (hne : (10 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 10 u := by
  have checked : ∀ v : TreeId, (10 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 10 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_11 (u : TreeId) (hne : (11 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 11 u := by
  have checked : ∀ v : TreeId, (11 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 11 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_12 (u : TreeId) (hne : (12 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 12 u := by
  have checked : ∀ v : TreeId, (12 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 12 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_13 (u : TreeId) (hne : (13 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 13 u := by
  have checked : ∀ v : TreeId, (13 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 13 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

theorem bme_row_14 (u : TreeId) (hne : (14 : TreeId) ≠ u) :
    PairCertificate (tableCoefficients fastBaseTable) 14 u := by
  have checked : ∀ v : TreeId, (14 : TreeId) ≠ v →
      PairCertificate (tableCoefficients fastBaseTable) 14 v := by
    unfold PairCertificate
    decide +kernel
  exact checked u hne

end RadiusNonuniqueness
