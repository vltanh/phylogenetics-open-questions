import OneComponentNormal.ScalarDP

open OneComponentNormal.Core

-- Execute the same three-integer reference algorithm verified by
-- scalarNetworkCount_correct. The final entry also exercises the k > n - 2
-- zero boundary for normal one-component networks.
-- Expected counts for n = 4 and k = 0, 1, 2, 3, 4: [15, 48, 24, 0, 0].
#eval (List.range 5).map (scalarNetworkCount 4)
