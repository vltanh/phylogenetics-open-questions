module

public import SimpleTriplets.LocalDefs
import all SimpleTriplets.Defs

public section

namespace SimpleTriplets
open Finset

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem local_unique : Set.InjOn overlay (orderedWords : Set (ℕ × ℕ)) := by
  apply card_image_iff.mp
  decide +kernel

end SimpleTriplets
