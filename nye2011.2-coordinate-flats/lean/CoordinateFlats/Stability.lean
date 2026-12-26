import CoordinateFlats.Selection

noncomputable section
namespace CoordinateFlats

/-- Positive radial-margin classes cannot switch sides under uniform errors. -/
theorem strict_center_stable (b bhat ε : ℝ)
    (hgap : ε < b) (herr : |bhat-b| ≤ ε) : 0 < bhat := by
  have h := (abs_le.mp herr).1
  linarith

/-- Strictly sticky ray classes remain at the spine under small errors. -/
theorem strict_spine_stable (b bhat ε : ℝ)
    (hgap : b < -ε) (herr : |bhat-b| ≤ ε) : bhat < 0 := by
  have h := (abs_le.mp herr).2
  linarith

/-- Maximal folded radial score changes by no more than the supremum error. -/
theorem center_depth_error (d dhat ε : ℝ)
    (herr : |dhat-d| ≤ ε) (hd : 0 ≤ d) (hhat : 0 ≤ dhat) :
    d-ε ≤ dhat ∧ dhat ≤ d+ε := by
  have hh := abs_le.mp herr
  constructor <;> linarith

/-- Squared center displacement is second order once its ray class is stable. -/
theorem inactive_center_penalty (d dhat ε : ℝ)
    (hε : 0 ≤ ε) (herr : |dhat-d| ≤ ε) :
    (dhat-d)^2 ≤ ε^2 := by
  have h := abs_le.mp herr
  nlinarith [sq_nonneg (ε-(dhat-d)), sq_nonneg (ε+(dhat-d))]

/-- A deterministic comparison: noisy maximum-gain selection incurs at most
2s times the uniform gain-error bound. -/
theorem selected_gain_regret (trueI trueJ estI estJ error : ℝ)
    (hI : |estI-trueI| ≤ error) (hJ : |estJ-trueJ| ≤ error)
    (hbest : estJ ≤ estI) : trueJ-trueI ≤ 2*error := by
  have hi := abs_le.mp hI
  have hj := abs_le.mp hJ
  linarith

/-- With baseline-center losses, inactive-coordinate displacement adds independently. -/
theorem selected_plus_inactive_regret (oracle selected baselinePenalty ε s : ℝ)
    (hg : oracle-selected ≤ 2*s*ε) (hp : baselinePenalty ≤ ε) :
    (oracle-selected)+baselinePenalty ≤ 2*s*ε+ε := by
  linarith

end CoordinateFlats
