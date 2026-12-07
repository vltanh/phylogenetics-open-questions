# Research record: ng2000.3

## Primary sources checked

1. Ng, Steel and Wormald, *The difficulty of constructing a leaf-labelled tree including or avoiding given subtrees*, Discrete Applied Mathematics 98 (2000), 227-235. DOI: https://doi.org/10.1016/S0166-218X(99)00160-2. Publisher full-text result and author-hosted published PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf. The open problem is at the end of Section 4; it concerns **exact** probabilities, all bounded below by the confidence level.
2. Earlier author technical report, consulted to cross-check definitions: https://ir.canterbury.ac.nz/server/api/core/bitstreams/53acbf04-47bb-4b0c-9001-b2dd4a369a3b/content. This is a 1995 report, not the final publication. Its theorem numbering differs.
3. Opatrný, *Total Ordering Problem*, SIAM Journal on Computing 8 (1979), 111-114. DOI: https://doi.org/10.1137/0208008. This supplies the published NP-completeness of BETWEENNESS.

Searches used both available engines, with exact phrases `c-EXPECTED SUBTREES`, `expected subtrees` plus complexity/NP/half/coherent, and probabilistic rooted-triple formulations. No matching positive-confidence classification was found. This is a bounded literature search, not a proof of historical priority.

## Result

Endpoint triple probabilities constrain the middle label through the two endpoint indicators. Balanced anchor probabilities force exactly one endpoint to be shallower at every positive-mass tree. Anchor pairs are local to each constraint, and ties between labels in no common constraint can be resolved by label index.

The reduction gives NP-completeness for every fixed **rational** `0 < c ≤ 1/2`, with all prescribed probabilities exactly `1/2`, subtree size three, and a linear-size reduction. On its hard family, arbitrary coherence is equivalent to a mixture of two equally likely caterpillars. The same reduction gives NP-hardness under a valid-input promise for any fixed real `c ≤ 1/2`; no claim of an algorithm for comparing rational inputs to a noncomputable confidence constant is made.

## Confidence range

The two requested topologies of an anchor pair are disjoint. Assigning each more than one half violates normalization, so this reduction applies only through one half.

## Formal scope

The Lean formalization derives the equivalence from literal prefix-free tree addresses and finite real mixtures. The manuscript explains how to obtain an ordinary rooted binary tree by suppressing unary vertices in the prefix trie. The NP-certificate bit bound and complexity-class machinery are stated and proved in the manuscript.
