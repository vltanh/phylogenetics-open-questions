module
public import EndpointTesting.Kernel
public noncomputable section

namespace EndpointTestingChallenge
open MeasureTheory EndpointTesting

theorem endpoint_log_remainder (gap eta : ℝ) (hg : 0 < gap) (he : gap ≤ eta) :
    |(∫ x in 0..eta, endpointKernel gap x) - Real.log (eta / gap) / 4| ≤ 1 := by
  exact EndpointTesting.endpoint_log_remainder gap eta hg he

end EndpointTestingChallenge
