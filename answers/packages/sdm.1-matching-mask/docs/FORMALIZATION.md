# Correspondence of the Lean draft to the manuscript

The finite vertex carrier has $2n-2$ vertices. The graph uses unique simple vertex paths, and the edges on each such path give the metric. A topology isomorphism preserves taxon labels and adjacency. A mask describes the observed off-diagonal entries of the symmetric table. Its edge-complement condition is degree at most one.

| Paper result | Draft Lean declaration |
| --- | --- |
| Lemma 1, two available sums | `SparseSDMChallenge.two_sums_available` |
| Lemma 1, decoder comparison and error threshold | `SparseSDMChallenge.two_sum_decoding` |
| Theorem 2, exact universal identifiability | `SparseSDMChallenge.identifies_iff_matching` |
| Theorem 2, unique topology with bounded error | `SparseSDMChallenge.stable_topology` |
| Theorem 3, adversarial radius | `SparseSDMChallenge.sharp_radius` |

The paper and Python code carry out the full insertion with linear work per iteration. The positive binary graph representation, distance and topology definitions, exact mask criterion, quartets and both noise statements have Lean declarations. The deterministic insertion and its operation count are not yet formalized. All five proof bodies are unfinished in the draft Solution. This includes the relation between positive graph paths and the quartet pair sums, identification from the quartet restrictions and the two graft constructions. Processing the five draft statements through Lean or Comparator was deferred.
