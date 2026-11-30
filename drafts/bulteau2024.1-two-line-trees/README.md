# Exact inference from two rooted line trees

**Status: Claimed.** Proposed complete solution of [`bulteau2024.1`](https://doi.org/10.1016/j.jcss.2024.103546), subject to independent mathematical and formal review.

For two rooted binary caterpillar trees on the same `n` taxa,

\[
h(T_1,T_2)=h_{\mathrm{tc}}(T_1,T_2)
=n-\operatorname{mast}(T_1,T_2).
\]

Here `mast` is the maximum number of taxa in an isomorphic **rooted** restriction. This covers disjoint bottom cherries and unrestricted taxon counts. It gives a polynomial answer to Bulteau and Zhang's question asking whether the two-line-tree problem remains NP-hard.

The [paper](docs/paper.pdf) proves the formula by joining the ordered non-singleton components of an acyclic agreement forest. An exact `O(n log n)` algorithm computes the value, a maximum agreement subtree, and an optimal forest consisting of that subtree with the root marker plus singleton omitted taxa. Existing constructive agreement-forest results then recover an optimal tree-child network in polynomial time.

## Run

```bash
python algorithm/solve.py algorithm/example.json
python checks/verify.py
python checks/audit_package.py
```

Input lists run from the root towards the terminal cherry; the final two entries are unordered. Each taxon occurs once, and both lists have the same nonempty taxon set. The CLI emits an optimal forest certificate and exact reticulation number. It does not emit a network graph.

## Proof and formalization

| Paper argument | Lean declarations |
|---|---|
| Closed spine intervals and common component order | `unclipped_before`, `SpineForest.left_separation`, `SpineForest.right_separation`, `SpineForest.leaf_separation` |
| Joining all components with one terminal deletion per nonfinal block | `SpineForest.kept_aligned`, `SpineForest.kept_before_last`, `SpineForest.extract` |
| Root marker and hybridization lower bound | `agreement_erase_root`, `forest_compression`, `forest_cost_lower_bound` |
| Root-containing MAST plus singleton completion | `singletonForest_cost`, `two_line_optimum` |
| One real taxon: MAST size one and optimum zero | `mast_singleton`, `singleton_two_line_optimum` |
| Eligible LIS endpoint characterization | `eligible_endpoint_extends`, `agreement_has_endpoint`, `mast_prefix_formula` |

The Lean statements use finite caterpillar spine coordinates, including the actual clipped parent coordinate of a terminal leaf. The finite minimum theorem has both a lower bound for every forest and an explicitly constructed attaining forest. The translation from graph AAFs to these coordinates is explained in the paper. The established general network–AAF identity and two-tree equality `h_tc = h` are cited inputs; no custom axiom asserts them in Lean. General graph construction, Python execution, and machine-cost semantics are outside the formal development.

**Lean source was reviewed but not compiled**, as requested. This is a complete proof draft, not a kernel-verified formalization. Implementation and Solution contain no `sorry`, `admit`, custom axioms, or native evaluation shortcuts. Intentional holes occur in the independent Challenge. Comparator and NanoDa are configured but have not been run.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: five-page draft paper.
- `lean/TwoLine/`: finite definitions and complete proof bodies.
- `lean/palomar/TwoLine/`: standalone independent Challenge/Solution, comparator, v0.4 metadata.
- `algorithm/`: practical exact value and optimal-forest implementation.
- `checks/`: three independent mathematical checks, source/package audit, reproducible archive builder.
- `docs/VERIFICATION.md`, `docs/SOURCES.md`: precise review scope, provenance, and prior-work exclusions.
- `submission.zip`, `MANIFEST.sha256`: deterministic Palomar handoff package.

The package is prepared for the requested subsequent formal-checking/submission stage. It has not been submitted to Palomar, accepted, endorsed by the source authors, or reviewed by a human.
