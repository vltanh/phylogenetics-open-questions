# nanuq.6

## Inferring NANUQ quartets from aligned sequences with finite-sample guarantees

[Estimator](../../../answers/packages/nanuq.6-sequence-quartets/checks/infer.py) · [Assumptions](../../../answers/packages/nanuq.6-sequence-quartets/docs/REPORT.md)

On a rooted binary level-one network with at least four taxa, displayed rooted pair supports determine every NANUQ quartet class. Independent blocks of aligned sequences give simultaneous confidence sets under a weak law on population pair frequencies and consistent point calls under strict separation as the sum of squared block weights tends to zero. For polarized single-change markers with known asymmetric reading errors the full observation law implies the required signal. Both estimators use the original quartet distance and recover the labelled frontier of NANUQ Theorem 34 in the consistency limit.

This resolves the alternative of replacing Steps 1 and 2 by inference of supported quartet networks from sequences. The block method permits dependence within each block and prespecified normalized weights. Its finite-sample error bound for point decisions requires a margin at the chosen radius. Confidence sets permit exact ties. The independent marker model requires positive mass on every parent choice and marked vertex, with the false positive and false negative probabilities summing to less than one at each taxon. The target forgets the root, contracts small cycles and loses four-cycle directions. A separate rooted-triple distance is outside this result.

[Paper](../../../answers/packages/nanuq.6-sequence-quartets/docs/paper.pdf) · [Proof map](../../../answers/packages/nanuq.6-sequence-quartets/docs/FORMALIZATION.md)
