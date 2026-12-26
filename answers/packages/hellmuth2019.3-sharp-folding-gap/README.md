# A sharp parsimony gap for terminal-arc folding of event-labeled gene trees

**Result status: Partial.** The sharp hybrid-vertex gap of the specified folding construction is established in the draft. Other optimization criteria and a complete characterization of construction outputs remain open.

**Question:** `hellmuth2019.3` — quantitative hybrid-vertex optimality of the network produced from an event-labeled gene tree via the source's MUL-tree and terminal-arc folding construction.

**Result:** For every species count s ≥ 3, a binary well-behaved input with exactly two genes per species has a binary folded output with s hybrid vertices, while the optimum over all finite multi-arc-free reconciling species networks is exactly one. The universal positive-optimum approximation factor s and additive gap s−1 are therefore sharp. This advances the hybrid-vertex part of the question for the specific construction of Hellmuth–Huber–Moulton; it does not settle every property or every folding choice in the outlook question.

## Verification and reproduction

Lean, NanoDa and verified Con-Ron accepted both original targets. They verify the two explicit binary networks, the exact lower bound over finite multi-arc-free reconciling networks, the two copies per species, and the universal terminal-hybrid inequalities. The full source reconciliation rule permits both same-child alternatives. The manuscript shows how the explicit folded family and terminal-hybrid bound specialize the published construction.

```sh
python3 -B checks/verify.py
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
```

The standalone package is `submission.zip`. The Lean project is pinned to v4.37.0-rc1. The finite Python checker runs the published terminal-arc fold and monochromatic cleanup, validates both networks, and checks the full binary reconciliation rule on cases with 3 through 15 species.

## Source and scope

Marc Hellmuth, Katharina T. Huber and Vincent Moulton, *Reconciling Event-Labeled Gene Trees with MUL-trees and Species Networks*, Journal of Mathematical Biology 79 (2019), 1885–1925, [DOI](https://doi.org/10.1007/s00285-019-01414-8). The exact algorithms are Definitions 5, 7 and 10; Propositions 3–4 provide feasibility of the cleaned output. Full general source algorithms are cited interfaces, not newly formalized generic procedures. Our concrete folded family is given explicitly; the manuscript identifies it with the algorithm output. The general terminal-hybrid graph bound is fully stated and proved in Lean.

The metric is the number of hybrid vertices. It agrees with indegree excess on the binary witnesses. Optimization is over multi-arc-free networks, matching the formal graph validity predicate. No temporal-consistency restriction is imposed because the source question does not impose one.

Prepared 29 November 2026 with AI assistance. Original-author endorsement has not been requested. Apache-2.0, matching the reference project.
