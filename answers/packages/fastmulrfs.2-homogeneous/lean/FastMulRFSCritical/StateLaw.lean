module
public import FastMulRFSCritical.StateDefs

@[expose] public noncomputable section
namespace FastMulRFSCritical

def stateMass {α ι : Type*} [DecidableEq α] [Fintype ι] (A B J : Finset α)
    (p : ι → ℝ) (t : ι → Option (GeneTree α)) (s : SplitState) : ℝ :=
  ∑ i, if splitState A B J (t i) = s then p i else 0

def stateConvolution (p q : SplitState → ℝ) (s : SplitState) : ℝ :=
  ∑ l, p l * ∑ r, q r * (if l.merge r = s then 1 else 0)

def flagMass (p : SplitState → ℝ) (d : Bool) : ℝ :=
  p (.mixed true true) + p (.mixed d (!d))

def acceptedMass (p : SplitState → ℝ) : ℝ :=
  ∑ s, p s * (if s.accepts then 1 else 0)

end FastMulRFSCritical
