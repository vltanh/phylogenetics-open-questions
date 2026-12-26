# Exact NJMerge by quartet compatibility and the cost of testing a proposal

A quartet proposal passes the exact NJMerge test precisely when a displaying tree can realize the pair as siblings. Every maximal sequence of accepted joins on a compatible input reconstructs a displaying tree. Removing labels whose occurrences share a fixed mate can reduce the search even when no label is private. Every pairwise-compatible quartet profile is reachable under the pairwise heuristic with unique minima from an integer strict metric. A polynomial exact next-proposal test under a compatible-history promise would imply P = NP.

The exact subset recurrence is exponential in the remaining labels. Encoding larger binary trees by quartets can take quartic space. Practical scalability remains open.

Lean verifies occurrence maps, strict integer metric forcing for typed schedules, compatible prefixes, the first incompatible update, the split recurrence, fixed-mate elimination, the cherry criterion and reconstruction for maximal histories. The paper assembles the schedule, gives the complexity reductions and explains larger tree encodings. The Python implementation and performance are external.

[Paper](../../../answers/packages/njmerge.3-reachable-compatibility/docs/paper.pdf) · [Proof map](../../../answers/packages/njmerge.3-reachable-compatibility/docs/formalization.md)
