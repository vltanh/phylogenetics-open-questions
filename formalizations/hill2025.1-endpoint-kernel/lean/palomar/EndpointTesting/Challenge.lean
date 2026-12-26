module
public import Mathlib
public noncomputable section

open MeasureTheory Set

namespace EndpointTesting

def endpointKernel (gap x : ℝ) : ℝ :=
  ((Real.sqrt (x + gap) + Real.sqrt x) ^ 2)⁻¹

end EndpointTesting

namespace EndpointTestingChallenge
open MeasureTheory EndpointTesting

theorem endpoint_log_remainder (gap eta : ℝ) (hg : 0 < gap) (he : gap ≤ eta) :
    |(∫ x in 0..eta, endpointKernel gap x) - Real.log (eta / gap) / 4| ≤ 1 := by
  sorry

end EndpointTestingChallenge
