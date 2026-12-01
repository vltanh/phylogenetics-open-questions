# An exact false bridge from a specified NANUQ–Neighbor-Net pipeline

**Question status: Partial. Scoped negative theorem: Claimed.** The broader theoretical behavior beyond level 1 is not settled. The claim is the explicit counterexample for the stated 2007 recurrence and tie convention, supported by exact arithmetic checks and source-reviewed, uncompiled Lean drafts.

**Question:** [`tinnik.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), the behavior beyond level 1 of estimating the tree of blobs by contracting the NANUQ splits graph. The source is [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2).

This directory gives a literal six-taxon **level-3 network under the NMSC with independent inheritance**. Every edge has positive finite length and every quartet is nonanomalous: each absent displayed-quartet topology has lower probability than every displayed topology. Nevertheless, its original categorical NANUQ distance is noncircular.

For the **2007 Neighbor-Net recurrence with the canonical lexicographic convention defined in the paper**, the unique real nonnegative least-squares fit adds the false internal bridge `ce | abdf`, of weight `1/4`. The true internal bridge `ab | cdef` remains. Contracting blobs in a frontier-minimal splits graph therefore returns the wrong tree of blobs. Strict concordance-factor inequalities make this persist on an open positive-parameter neighborhood.

This is a version-specific negative result. Exhausting admissible ties yields four circular orders: two add the false bridge, two recover the correct bridge set. It does not claim failure for every tie rule or a current SplitsTree/phangorn release. It does not settle the whole catalogue question.

A bounded follow-up found that direct quartet validation and contraction overlap existing split-testing and ECToBlob results. Simple taxon-duplication screens did not remove the dependence on ordering. No general corrective algorithm or true-bridge-preservation theorem is claimed; these barriers and the decision to park further work are recorded in [RESEARCH_RECORD.md](RESEARCH_RECORD.md).

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/FalseBridge/Defs.lean) and [main finite statement](lean/FalseBridge/Main.lean), with **34 complete source-reviewed target proof drafts**.
- [Independent Palomar Challenge](lean/palomar/FalseBridge/Challenge.lean), [matching Solution](lean/palomar/FalseBridge/Solution.lean), [Comparator configuration](lean/palomar/FalseBridge/comparator.json), and [v0.4 metadata](lean/palomar/FalseBridge/formalization.yaml).
- [Literal model](checks/witness.json), [complete ordering transcript](checks/ordering_trace.json), [exact projection certificate](checks/projection.json), and [all four ordering outcomes](checks/all_orders.json).
- [Exact checker](checks/verify.py), including an independently written [network-to-quartet audit](checks/independent_network.py).

## What is established

| Stage | Exact result |
|---|---|
| Actual network | 17 vertices, 19 arcs, three hybrids in one blob; sole internal split `ab | cdef` |
| Coalescent | All 15 quartet laws computed exactly; all eight displayed-tree switchings audited |
| Quartet information | All quartets nonanomalous; smallest B-row minimum gap `33/2048 > 1/64` |
| Categorical distance | Explicit integer 6×6 matrix; no Kalmanson order among all 60 circular orders |
| Specified ordering | Raw output `(f,d,e,c,a,b)`, canonical order `(a,b,f,d,e,c)` |
| NNLS fit | Exact real sum-of-squares identity; unique global optimum; squared residual `9` |
| Contracted graph | Internal bridges `ab | cdef` and false `ce | abdf`, latter weight `1/4` |
| Practical diagnostic | False bridge crosses the B-quartet `acde`; the finite input-consistency filter removes it |

The full claim-to-proof mapping and interpretation boundaries are in [COVERAGE.md](COVERAGE.md). The continuous-time NMSC is reduced to a literal finite first-merger experiment in the paper; Lean formalizes that experiment, not a complete continuous-time stochastic process. The generic split-graph bridge theorem is cited. Open-neighborhood and sampling consequences are analytic corollaries, while exhaustive tie enumeration is checked in exact Python.

## Verification and submission

From this directory:

```sh
python3 checks/verify.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_palomar.py --check
```

The finite checks use only Python's standard library. The metadata audit additionally uses `PyYAML` and `jsonschema`. No numerical optimizer is needed to recheck the certificates.

Lean and Mathlib are pinned at `v4.37.0-rc1`, with exact dependency commits in `lean/lake-manifest.json`. **Lean compilation, executable axiom audit, Comparator/NanoDa execution, and Palomar submission have not been performed.** Solution sources contain no `sorry`, `admit`, `axiom`, or `native_decide`. The Challenge has exactly 34 intentional target holes, one per independent interface.

For a later kernel/submission check, the reference-layout commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FalseBridge/comparator.json
```

The submission project path is `tinnik.1-neighbornet-false-bridge/lean`. A successful run is not asserted here. See [VERIFICATION.md](VERIFICATION.md) and [REVIEW.md](REVIEW.md) for checks actually performed, and [RESEARCH_RECORD.md](RESEARCH_RECORD.md) for selection, prior work and parked directions.

## Credits

The-Anh Vu-Le directed the work. OpenAI ChatGPT collaborating agents developed the construction, manuscript and proof draft; a separate agent independently checked the literal model, exact laws and projection and audited the recurrence against its primary source. No human peer review is claimed. License: [Apache-2.0](LICENSE).
