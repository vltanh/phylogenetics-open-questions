module

public import ThreeStateBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ThreeStateBlocks

variable {K : Type*} [Field K]

def pairCoordinates (b u v : K) : List Bool → K × K
  | [] => (1,0)
  | false :: bs =>
    let p := pairCoordinates b u v bs
    (p.1,(1-b)*p.2)
  | true :: bs =>
    let p := pairCoordinates b u v bs
    (u*v*((1-b)*p.2),p.1+(v-u)*((1-b)*p.2))

end ThreeStateBlocks
