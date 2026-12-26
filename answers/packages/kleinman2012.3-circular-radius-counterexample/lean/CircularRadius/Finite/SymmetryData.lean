module

public import CircularRadius.Finite.Certificate10

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

def starIndex : Taxon → SystemId → SystemId :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],
    ![1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 17, 18, 22, 19, 21, 20, 23, 10, 11, 13, 15, 14, 12, 16, 24, 27, 28, 25, 26, 29],
    ![9, 1, 18, 17, 23, 22, 21, 20, 19, 0, 10, 11, 16, 15, 14, 13, 12, 3, 2, 8, 7, 6, 5, 4, 28, 29, 26, 27, 24, 25],
    ![28, 22, 27, 15, 24, 5, 13, 14, 10, 23, 8, 29, 26, 6, 7, 3, 16, 21, 18, 19, 20, 17, 1, 9, 4, 25, 12, 2, 0, 11],
    ![25, 20, 12, 26, 11, 14, 16, 7, 29, 19, 24, 4, 2, 13, 5, 27, 6, 17, 21, 9, 1, 18, 22, 23, 10, 0, 3, 15, 28, 8]]

end CircularRadius
