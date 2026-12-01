# Bounded-indegree network isomorphism

**Status: Claimed.** This draft resolves question `cardona2014.2`: isomorphism of
tree-sibling time-consistent networks with bounded hybrid indegree is in P, even
with unbounded tree outdegree. The mathematical result is stronger: it applies
to every finite sink-labelled DAG of bounded indegree, and to every uniquely
anchored digraph in which all vertices reach an anchor.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof draft](lean/BoundedIndegree/Main.lean) and [exact formal scope](FORMAL_SCOPE.md).
- [Independent Challenge](lean/palomar/BoundedIndegree/Challenge.lean),
  [Solution](lean/palomar/BoundedIndegree/Solution.lean), and
  [submission instructions](PALOMAR_SUBMISSION.md).
- [Exact reference semantics](checks/port_reduction.py),
  [independent checks](checks/verify.py), and [results](checks/results.json).

## Result

For every fixed indegree bound `d`, the reduction computes automorphism
generators and isomorphism witnesses in deterministic polynomial time. The
isomorphisms are returned as a coset, and their number can be computed. There
is no restriction on number of taxa, depth, reticulation count, outdegree,
tree-sibling structure or temporal consistency. The polynomial exponent may
depend on `d`; no fixed-parameter claim is made.

Starting from the labelled sinks, expose all their predecessors layer by layer.
An old vertex has at most `d` new incoming ports. Lift its current permutation
group by independent permutations of these small fibers, stabilize equality of
port targets, and descend to the new vertices. A final adjacency filter retains
every arc, including arcs between new vertices. Each group lies in Luks's
bounded-composition-factor class, so his classical colour-stabilizer algorithm
applies. The domains have quadratic size and there are at most linearly many
layers.

The original source's ordinary bounded-total-degree observation does not by
itself give this reduction. The full colour-stabilizer algorithm and group
closure are credited to Luks (1982). The explicit literal port quotient,
converse lift and layer correspondence are supplied here.

## Verification status

The pinned full Lean build and all 22 original target audits pass. Comparator accepts the independent Solution with both Lean and NanoDa kernels. Complete axiom audits cover 100 library declarations and 100 independent Solution declarations, with only `propext`, `Quot.sound` and `Classical.choice` as dependencies.

All 34 original theorem headers and the comparator configuration are unchanged. The literal graph, port and layer definitions retain their original bodies. Repairs supply three finite/decision instances for transparent subtype aliases, make equivalence/subtype rewrites explicit, and pass the missing inequality to the reachability induction hypothesis. No target is weakened. The library and Solution contain no admissions or custom axioms; the independent Challenge retains its 22 intentional holes.

The main complexity theorem is a hand-proved corollary using Luks's published algorithms. Lean covers the new graph/port/group-lift identities and layer bounds. Generator encoding, stage assembly, machine costs and the coset/counting consequences remain paper arguments. See [FORMAL_SCOPE.md](FORMAL_SCOPE.md) for the exact boundary.

The reference backend enumerates groups for validation and is exponential. It
is not advertised as the polynomial implementation. Against an independent
literal permutation oracle, all 1,099 forward-ordered DAGs through five vertices,
150 reachable anchored digraphs with possible cycles, 3,186 stage comparisons
and 600 isomorphism pairs pass. A 1,000-leaf star tests unbounded outdegree.
Integration review on 1 December 2026 reran the exact checks, verified the original source conjecture and Luks background, validated the official v0.4 metadata schema and checked the exact Challenge/Solution alignment. The refreshed PDF was rendered and visually reviewed. The submission
archive contains the final PDF and proof sources, with per-file checksums in
`SOURCE_MANIFEST.json` and archive checksums in `SHA256SUMS`.

```sh
python3 checks/verify.py
python3 lean/scripts/sync.py --check
python3 checks/package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/BoundedIndegree/comparator.json
```

The Python checks, pinned Lean build, enforcing axiom audits and both Comparator kernels were run successfully. Dependencies match the Fischer reference layout:
Lean/Mathlib `v4.37.0-rc1`, with the full dependency manifest pinned.

## Remaining work

The source conjecture's mathematical scope is fully addressed by the draft.
Specialist review, a practical permutation-group backend,
precise dependence on `d`, canonization and informative biological metrics
remain. A targeted literature screen found no duplicate resolution, but priority
is provisional; the group machinery is classical. See [RESEARCH.md](RESEARCH.md).

## Credits and license

The-Anh Vu-Le directed the project. OpenAI Codex developed the proof, manuscript,
Lean draft and checks with parallel agent review. No person has checked this
draft line by line. Apache-2.0; see [LICENSE](LICENSE).
