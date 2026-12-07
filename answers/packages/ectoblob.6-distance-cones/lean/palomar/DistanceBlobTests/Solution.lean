module

public import DistanceBlobTests.Proofs

public section

open DistanceBlobTests

namespace DistanceBlobTestsChallenge

/-- Max-norm ball characterization of the truncated cut ray. -/
theorem gap_cone_ball (gap x y r : ℝ) :
    (∃ t : ℝ, gap ≤ t ∧ |x-t| ≤ r ∧ |y-t| ≤ r) ↔
      cutDiscrepancy gap x y ≤ r := by
  exact DistanceBlobTests.gap_cone_ball gap x y r

/-- The contrast score cannot exceed the observation error at a null point. -/
theorem discrepancy_under_cut (gap x y trueGap : ℝ) (hgap : gap ≤ trueGap) :
    cutDiscrepancy gap x y ≤ max (|x-trueGap|) (|y-trueGap|) := by
  exact DistanceBlobTests.discrepancy_under_cut gap x y trueGap hgap

/-- Inversion of the deterministic determinant-contrast error bound. -/
theorem cutoff_radius_of_log_bound (k sigma err d : ℝ)
    (hk : 0 < k) (hsigma : 0 < sigma) (herr : 0 ≤ err) (hd : 0 < d)
    (hsmall : err < tableErrorRadius k sigma d) :
    logContrastError k sigma err < d := by
  exact DistanceBlobTests.cutoff_radius_of_log_bound k sigma err d hk hsigma herr hd hsmall

/-- An outgroup with identical cross distances adds the same offset to each sum. -/
theorem outgroup_preserves_reversed_order (ab ac bc outgroup : ℝ)
    (heq : ac = bc) (hgreater : ac < ab) :
    ac + outgroup = bc + outgroup ∧ ac + outgroup < ab + outgroup := by
  exact DistanceBlobTests.outgroup_preserves_reversed_order ab ac bc outgroup heq hgreater

end DistanceBlobTestsChallenge
