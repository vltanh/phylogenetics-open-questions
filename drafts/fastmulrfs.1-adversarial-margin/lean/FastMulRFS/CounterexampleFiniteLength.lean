module
public import FastMulRFS.CounterexampleFiniteData

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFS.Counterexample

/-- A bounded check of the unchanged original pair-merger enumeration. -/
theorem yule_length_checked : yuleSix.length = 2700 := by decide +kernel

end FastMulRFS.Counterexample
