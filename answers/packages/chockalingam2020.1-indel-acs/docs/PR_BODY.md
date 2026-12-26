## Partial answer to `chockalingam2020.1`

For each exact anchor and budget `k`, the `k+1` left/right budget splits produce feasible source intervals whose subintervals are precisely the closure of all anchored feasible alignments. Literal edit-transcript cuts handle unequal target lengths. The `k+1` bound is necessary for every `k`, even against arbitrary feasible interval representations. A prefix-maximum sweep combines anchors and dominates the same-anchor mismatch baseline.

The interval theorem applies to the source-subinterval closure of alignments through a supplied anchor family. The frontier engine, suffix index, Python refinement and tree accuracy lie outside the Lean proof.

AI review checked source-coordinate cuts through insertions, independent endpoint choices, attainment, domination and the universal sharp example. Lean verified the library and Solution with only standard axioms.
