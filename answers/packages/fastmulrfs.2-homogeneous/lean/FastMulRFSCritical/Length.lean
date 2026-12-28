module
public import FastMulRFSCritical.Data

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FastMulRFSCritical

theorem yule_length_checked : yuleSix.length = 2700 := by decide +kernel

end FastMulRFSCritical
