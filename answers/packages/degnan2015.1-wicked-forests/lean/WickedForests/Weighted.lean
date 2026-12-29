module

public import WickedForests.Defs

set_option autoImplicit false

@[expose] public section

namespace WickedForests

set_option maxRecDepth 12288 in
set_option maxHeartbeats 300000000 in
theorem Proofs.eight_weighted_check : mixtureCheck = true := by
  decide +kernel

end WickedForests
