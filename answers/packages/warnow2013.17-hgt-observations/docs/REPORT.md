# Draft formalization inventory

| Declaration | Manuscript correspondence |
| --- | --- |
| `indexExact` | Lemma 1, exact split length on an additive metric and zero on other nontrivial splits. |
| `indexPerturbation` | Lemma 1, the signed quartet index varies by less than twice the uniform distance error. |
| `retainLong` | Theorem 2, certified contraction given the edge inclusion guarantee for the candidate tree. |
| `jcClose` | Theorem 3, the analytic distance error bound from a lower fidelity and a mismatch error. |
| `firstTransfer` | Theorem 4, binary quartet genealogy built from an ordered list of terminal-window transfer events. |
| `attainable` | Theorem 4, all probability vectors resulting from an unknown distribution over transfer groups. |
| `thresholds` | Theorem 4, exact two-model and three-model overlaps of the observable regions. |

The draft represents a binary tree by a maximal compatible set of splits oriented away from a common anchor. Edge weights give the additive leaf distances. The quartet model implements ancestral lineages at four terminal locations and merges them backward under each directed transfer. The first-event Poisson probabilities and conversion of the no-event thresholds to intensity, the link to the published Daskalakis–Roch algorithm, and site-concentration and runtime bounds stay in the manuscript. Each of the seven draft library proofs uses `sorry`. Lean and Comparator compilation were deferred.
