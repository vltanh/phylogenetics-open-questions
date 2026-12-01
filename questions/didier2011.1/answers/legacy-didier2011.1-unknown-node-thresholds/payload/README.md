# Didier 2011, question 1: unknown-node threshold complexity

**Status: Claimed mathematical specialization with 15 locally verified Lean targets.** The formal targets cover the finite mathematical components of the algorithm.

For a rooted unit-edge tree with **N total vertices and m unknown vertices**, this package gives an exact **O(N + m²) arithmetic** algorithm for every vertex's two binary-parsimony state-availability thresholds. Observations may occur at internal vertices; degrees are unbounded; unary vertices and flat zero intervals are handled. The cost is the number of 0→1 changes plus λ times the number of 1→0 changes, for every λ > 0.

Didier’s own cursor-count analysis gives a separate bound of **O(N(m + 1))** for the published algorithm. The manuscript derives this bound from Section 4.4 and gives the O(N + m²) algorithm and implementation. [Didier (2011), Section 4.4](https://doi.org/10.1007/s11538-010-9574-8)

## What the literature already answers

The generic clipped-message method is **published prior art**, not a new algorithm claimed here. Kolmogorov, Pock and Rolinek, *Total Variation on a Tree* (2016), Sections 2 and 4, give the message mechanism, the binary parametric reduction, and stronger algorithms for quadratic tree total variation. Their framework substantially answers the generic optimization behind this catalogue question. Our claimed contribution is the explicit reduction with arbitrary observed phylogenetic vertices, the O(N + m²) unknown-node accounting, exact all-node marginal intervals, and a reproducible formal/executable package. We did not locate an earlier explicit statement of this particular phylogenetic parameterization; this is a search result, not a claim of exclusive priority.

An O(N + m log m) specialization using the published quadratic algorithm is developed as a handwritten checkpoint in [RESEARCH_EXTENSION.md](RESEARCH_EXTENSION.md), including marginal lifting along suppressed unary paths. That faster route is unimplemented and unformalized, so it is not the main packaged result. See [AUDIT.md](AUDIT.md) for repository and literature searches.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact solver](checks/thresholds.py), [independent exhaustive checks](checks/verify.py), and [example input](checks/example.json).
- [Lean definitions](lean/UnknownThresholds/Defs.lean), [finite-input reduction](lean/UnknownThresholds/Reduction.lean), [actual labeling DP](lean/UnknownThresholds/Core.lean), and [knot certificates](lean/UnknownThresholds/Breakpoints.lean).
- Independent Palomar [Challenge](lean/palomar/UnknownThresholds/Challenge.lean), [Solution](lean/palomar/UnknownThresholds/Solution.lean), [comparator configuration](lean/palomar/UnknownThresholds/comparator.json), and [v0.4 metadata](lean/palomar/UnknownThresholds/formalization.yaml).
- [Submission instructions and exact scope](PALOMAR.md), [static package audit](checks/audit.py), and [verification record](checks/results.json).
- [Deterministic submission archive](palomar-submission.tar.gz) with [file checksums](SHA256SUMS), including the separate [faster specialization checkpoint](RESEARCH_EXTENSION.md).

## Mathematical idea

Delete unknown pendant subtrees: every optimum copies the attachment state when λ > 0. Normalize with θ = (λ−1)/(λ+1). Absorb fixed observations into unary costs, leaving a forest on k ≤ m unknown vertices with energy

`constant(θ) + Σv (a_v + b_v θ) x_v + Σuv |x_u − x_v|`,

where `b_v ≥ 0`. The signed subtree cost difference obeys

`M_v = a_v + b_v θ + Σchild clip(M_child, −1, 1)`.

Its clipped function has at most twice the number of vertices in its subtree as knots. Two traversals share the full incoming sum at each vertex and subtract one contribution per outgoing direction. This makes the computation quadratic in k even with unbounded original degree. A full-root cost difference H_v identifies state 1 as possible exactly where H_v ≤ 0, and state 0 exactly where H_v ≥ 0. Scanning the whole zero interval preserves ties and returns both thresholds.

This computes **marginal** availability. Independently choosing an available state at every vertex need not produce a jointly optimal assignment.

## Exact formal boundary

The paper's numbered statements map to the Lean declarations listed in its Section 5 and the Palomar metadata. The drafts prove:

1. Positive-parameter edge normalization and the exact optimum equivalence for deleting one unknown leaf.
2. Compression on arbitrary finite directed graphs, including energy equality, optimizer equivalence, and lifting every optimum.
3. Lower bounds and actual attaining labelings for the recursive tree dynamic program; exact cost differences and both state criteria.
4. Monotonicity, continuity, and linear knot certificates on nonnegative-slope recursive trees.
5. The shared-sum identity and the explicit arithmetic bound `W(k,e) ≤ 26k² + 8k` when e ≤ k.

The full O(N + m²) pipeline additionally uses **handwritten representation/implementation bridges**: iterating pendant deletion on the indexed input tree; constructing its unknown components as `CoreTree` values and deriving nonnegative slopes; connecting both traversal directions to rerooted subproblems; zero-scan endpoint conventions; and refining the Python list operations to the abstract work count. These are not claimed as a single end-to-end Lean theorem. The generic KPR faster algorithm is not assumed as an axiom by any formal target.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/audit.py
python checks/thresholds.py checks/example.json
```

The solver uses only Python's standard library and exact rational arithmetic. The audit additionally uses PyYAML and jsonschema when available to validate the included pinned v0.4 schema. The recorded checks passed on 6,597 tree/observation instances, 18,475 exact parameter cells, 28,641 normalization assignments, 2,504 piecewise-affine evaluations, and six large cases, including a 100,000-vertex star. A separate agent checked another 168 instances with 923 exact rational probes against direct minimization. Finite tests support the implementation; the unbounded argument is in the paper.

The pinned Lean build and default-kernel Comparator accepted all 15 targets. The axiom audit checked 156 declarations and found only `propext`, `Classical.choice` and `Quot.sound`. [Verification commands](PALOMAR.md)

## Remaining work

NanoDa replay and independent mathematical review remain outstanding. The principal formal gap is the graph, traversal and list refinement described above. The stronger handwritten O(N + m log m) checkpoint still needs implementation, formalization and independent review.

AI agents wrote and cross-reviewed this draft. No human line-by-line review or endorsement by the cited authors is asserted.
