# Research record: ng2000.3

## Why this question

The question has been open in the catalogue since its source paper in 2000. It asks a computational classification rather than an empirical improvement. Existing repository work on `ng2000.1` concerns fixed-distance bi-rooted quartet consistency and does not address probability coherence. No existing `ng2000.3` directory or matching recent PR was found during the coordinating selection audit.

## Primary sources checked

1. Ng, Steel and Wormald, *The difficulty of constructing a leaf-labelled tree including or avoiding given subtrees*, Discrete Applied Mathematics 98 (2000), 227–235. DOI: https://doi.org/10.1016/S0166-218X(99)00160-2. Publisher full-text result and author-hosted published PDF: https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf. The open problem is at the end of Section 4; it concerns **exact** probabilities, all bounded below by the confidence level.
2. Earlier author technical report, consulted to cross-check definitions: https://ir.canterbury.ac.nz/server/api/core/bitstreams/53acbf04-47bb-4b0c-9001-b2dd4a369a3b/content. This is a 1995 report, not the final publication. Its theorem numbering differs.
3. Opatrný, *Total Ordering Problem*, SIAM Journal on Computing 8 (1979), 111–114. DOI: https://doi.org/10.1137/0208008. This supplies the published NP-completeness of BETWEENNESS.

Searches used both available engines, with exact phrases `c-EXPECTED SUBTREES`, `expected subtrees` plus complexity/NP/half/coherent, and probabilistic rooted-triple formulations. No matching positive-confidence classification was found. This is a bounded literature search, not a proof of historical priority.

## Established result and strengthening

The initial reduction used two four-leaf rooted caterpillars per betweenness constraint. It was strengthened to rooted triples: endpoint triple probabilities rule out the middle label being first, while balanced anchor-pair probabilities force it not to be last. The initial global anchor scheme had quadratic many queries; it was strengthened again to local anchor pairs, giving exactly eight raw query records per constraint. Arbitrary support trees can now have tied depths on unrelated labels; deterministic tie-breaking preserves the required strict comparisons.

The final result is NP-completeness for every fixed **rational** `0 < c ≤ 1/2`, with all prescribed probabilities exactly `1/2`, subtree size three, and a linear-size reduction. On its hard family, arbitrary coherence is equivalent to a mixture of two equally likely caterpillars. The same reduction gives NP-hardness under a valid-input promise for any fixed real `c ≤ 1/2`; no claim of an algorithm for comparing rational inputs to a noncomputable confidence constant is made.

## Attempted extension and stopping point

A simple probability-padding route does not work above one half: the paired requested topologies are incompatible, so assigning more than one half to both violates normalization immediately. Adding a common baseline tree also cannot make both incompatible requests simultaneously true. We did not find a sound alternative high-confidence gadget. There is **no** hardness or tractability conclusion here for `1/2 < c < 1`. The known `c = 1` endpoint remains polynomial.

## Scope of formalization

The Lean draft derives the reduction from literal prefix-free tree addresses and finite real mixtures. It does not assume a tree-display oracle, a caterpillar extraction theorem, or the target reduction as a hypothesis. The graph interpretation of a prefix trie is explained explicitly in the paper. The NP-certificate bit bound and conventional complexity-language machinery are paper proofs, outside the formal targets.

The draft was not compiled. Static agreement, exact checks and source review are recorded separately. Publication should retain `partial` status for the full catalogue question.
