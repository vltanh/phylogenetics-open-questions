module
public import TransferObservations.Model

@[expose] public noncomputable section
namespace TransferObservations

/-- A validation locus supports a candidate within twice the error tolerance. -/
def support {A : Type*} [MetricSpace A] (t : ℝ) (c x : A) : ℝ :=
  {y | dist y c ≤ 2*t}.indicator 1 x

end TransferObservations
