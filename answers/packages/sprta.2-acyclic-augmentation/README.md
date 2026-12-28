# Fixed and free attachment points for SPRTA network summaries

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal targets use actual nonempty closed walks. The weighted threshold reduction preserves the selected index set and its retained weight. The binary-tree encoding and complexity transfer are paper arguments. Fixed attachment points and freely orderable pendant ports are different models. Acyclicity certifies a directed augmentation, without enforcing every additional phylogenetic or support constraint.

**Status: Partial. question `sprta.2`.** The result concerns the simultaneous
compatibility of supplied alternative placement arcs. It does not settle joint
phylogenetic likelihoods or calibrated posterior uncertainty.

## Results

- **Exact compatibility criterion.** For a fixed subdivided backbone, build an
  interaction digraph on proposals: `e → f` when the head of `e` reaches the tail
  of `f` along the unchanged backbone, including a zero-length walk. A retained
  set gives an acyclic union exactly when its interaction digraph is acyclic.
- **Hardness with fixed attachment points.** Maximum-weight compatible retention
  is NP-hard, even with unit weights, a binary backbone, distinct attachment
  points, and individually legal terminal-subtree SPR proposals. The explicit
  construction preserves every selected subset and its weight.
- **A positive result when pendant attachment order is free.** Put outgoing
  ports before incoming ports on each pendant stem. Every proposal can then be
  retained in one binary tree-based network of linear size, displaying the
  backbone and each proposed single move. Fixed-point hardness does not apply
  to this more flexible representation problem.
- **Exact solver for interacting uncertainty regions.** Strongly connected
  components of the interaction graph can be solved separately. Runtime is
  `O(N + m² + Σ_C |C|² 2^|C|)` arithmetic operations; the exponential part depends
  on the largest interacting component rather than backbone size.

The maximum-acyclic-subgraph/feedback-set methods are classical. The contribution
is their precise placement-network formulation, restricted binary reduction, and
the fixed-versus-free attachment boundary. **Weights are supplied nonnegative
scores; no realization by actual SPRTA likelihoods is assumed.**

## Paper and proof

[Paper source](docs/paper.tex) · [Paper PDF](docs/paper.pdf) ·
[Literature and repository audit](docs/RESEARCH.md) ·
[Lean definitions](lean/SprtaAugmentation/Defs.lean) ·
[Lean proof](lean/SprtaAugmentation/Main.lean)

The Lean library proves the closed-walk interaction criterion, exact port-chain
cycle correspondence, weight-preserving threshold reduction, and free-order
acyclicity theorem. It has no proof placeholders or extra axioms in the
implementation.

The binary scaffold attachment and suppression argument, displayed-tree
interpretation, the cited NP-completeness premise, and runtime proof are supplied
in the manuscript. They are not claimed to be separately formalized Lean tree or
complexity libraries. Every numbered manuscript statement is paired with its
exact Lean graph statement; this boundary is explicit in the paper and metadata.

| Paper | Lean declaration |
|---|---|
| Theorem 1: compatibility | `interaction_criterion` |
| Theorem 2: fixed port reduction | `port_reduction` |
| Corollary 3: exact threshold reduction | `weighted_threshold_reduction` |
| Theorem 4: free pendant order | `free_pendant_ports_acyclic` |

## Reproduce

```sh
python3 checks/verify.py
python3 algorithm/retain.py algorithm/example.json
python3 lean/scripts/check_sources.py
```

The independent checker passed **4,164 binary-port subsets**, **7,904 generic
backbone subsets**, and **75 weighted solver instances** against exhaustive
search. It also checks the free-order construction and binary degree conditions.
These finite checks supplement the unrestricted mathematical arguments.

The solver accepts a JSON rooted-tree edge list and proposals with `tail`,
`head`, and `weight` fields. Ports must already be vertices of the backbone.
The example has three pairwise compatible proposals that collectively form a
cycle; it retains weight 13 and discards the weight-4 proposal. Rational strings
such as `"3/7"` are supported exactly.

## Prior work and remaining problem

[SPRTA](https://doi.org/10.1038/s41586-025-09567-x) and the
[MAPLE README](https://github.com/NicolaDM/MAPLE) already describe alternative
placement output and a possible network interpretation. The paper credits
that existing capability. It addresses globally acyclic retention with fixed
points and gives a complete free-order construction for pendant alternatives.
Tree-based networks, maximum compatible binet hardness, and earlier
tree-to-network inference are also credited in the manuscript.

Open work includes general free-order internal-subtree alternatives, likelihood
realizability of proposal weights, jointly calibrated support, and avoiding
duplicate displayed topologies. The returned retained scores are not joint
probabilities.

## Palomar package

`lean/palomar/SprtaAugmentation/` contains self-contained Challenge definitions,
a separate Solution, Comparator configuration, and v0.4 `formalization.yaml`.
The project path is `sprta.2-acyclic-augmentation/lean`. The only
intentional placeholders are the Challenge theorem goals.

[Submission archive](submission.zip) · [Submission instructions](SUBMISSION.md) ·
[Payload manifest](MANIFEST.json) · [Archive checksum](SHA256SUMS).
The standalone archive includes a pinned dependency manifest and the license.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Rebuild the deterministic archive with `python3 checks/build_submission.py`.
