# Circular orders beyond outer-labeled planarity

Research draft for **rhodes2025.7**, extending blob circular order beyond the outer-labeled planar case. Reference layout: `fischer2025-perfect.3-fixing-taxon-extremum`.

## Status: Claimed mathematics; Partial formalization

**Claimed** is the status of the original question. It asks whether a meaningful extension exists; the manuscript supplies one, proves agreement with the authors' order on the original class, gives a recognizer for its domain, and identifies its positive-distance meaning. This is a proposed mathematical resolution supported by the stated proofs and reviews, awaiting independent human and novelty review.

**Partial** is the status of the Lean formalization. Its 22 finite tree and algebraic targets have complete source proofs; the graph oracle, graph/model interfaces and explicit family remain handwritten. The source has not been compiled. The distinction is also recorded in the manuscript and Palomar metadata.

## Result

Given an arbitrary rooted binary phylogenetic DAG with **n taxa and v vertices**, the algorithm recognizes whether **all displayed trees have a common circular order** in **O(v⁴) total time and space**, without enumerating switchings. A signed graph on the **n − 2 internal vertices** of one displayed tree describes every order. If it is consistent and has **c components**, there are exactly **2^(c − 1)** orders modulo reflection. If it is inconsistent, the implementation returns an odd-parity closed-walk obstruction with displayed-quartet labels.

The quartet recurrence depends only on its four current/frozen token positions, including pair identities and completion sentinels. **One memo table serves all quartet queries.** An O(n²) LCA table supplies each base-tree quartet and its two branch vertices in constant time; the resulting O(n⁴) signed constraints fit within the O(v⁴) total bound.

The order set agrees with the original authors' order for outer-labeled planar blobs. When nonempty, it equals the Kalmanson order set of **every strictly positive displayed-tree mean distance**. Conversely, a fixed order works for every positive displayed-tree parameter choice exactly when every displayed tree admits it. The paper gives a finite-error support-recovery bound and explicit blobs of arbitrarily large level, without outer-labeled planar embeddings, with a unique order.

The network recognition and parameter-uniform characterization are the proposed contribution. Circular split theory, signed-graph equations, two-tree layout flips, positive mixtures and the authors' qualitative funnel construction are credited background. Novelty is a researched assessment, not a guarantee against all unpublished work.

## Deliverables and verification status

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with complete handwritten proofs and an explicit formalization boundary.
- `lean/DisplayedOrder/`: six Lean modules, including a main import, for literal tree pruning, rotations, anchored reflection, parity components and distance algebra.
- `lean/palomar/DisplayedOrder/`: independent Challenge, Solution, Comparator configuration, 22 targets and v0.4 metadata.
- `checks/recognize.py`: exact standard-library Python recognition prototype.
- `checks/verify.py` and `checks/results.json`: independent switching, quartet, rotation, order-set and family checks.
- `COVERAGE.md`: statement-by-statement scope; `REVIEW.md`: review findings; `RESEARCH_RECORD.md`: selection and novelty audit; `VERIFICATION.md`: reproducible checks and limits.

**The Lean draft is source-reviewed and uncompiled.** No kernel verification, executable axiom audit, Comparator acceptance, NanoDa acceptance, or Palomar submission is claimed. The proof library and Solution contain no `sorry`, `admit`, custom axioms or native evaluator escapes. The Challenge has 22 deliberate target holes.

The literal finite tree and algebraic targets have complete source proofs. The **DAG oracle, switching-to-fork bridge, embedding interpretation, runtime proof, and explicit non-outer-planar family are handwritten mathematics with executable checks**, not Lean graph theorems. That remaining interface is stated in the paper, metadata and review record.

## Run the prototype

```sh
python3 checks/recognize.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/generate_palomar.py --check
python3 checks/audit_sources.py
```

An input JSON object has `vertices` (numbered 0 through v − 1), `edges` (directed pairs), and `leaves` (vertex-to-distinct-label map). The example has six taxa and five hybrids in one blob. Successful output gives one order, its exact ambiguity count, and the component-flip rule for all orders. Unsuccessful output gives the signed obstruction. The program accepts a supplied graph; it does not estimate one from sequences.

The prototype uses an explicit search stack and a shared memo table. Its tree-word traversal is also iterative and appends each leaf once. It was checked on a 2,409-vertex example requiring 1,207 search states, beyond ordinary Python recursion depth. No large-network performance benchmark is claimed.

The exhaustive verification uses seed 9041 and checks 336 networks, 14,112 quartet-oracle answers, 4,704 LCA-indexed quartet extractions, 353,808 literal rotation cases, complete order sets totaling 801 orders, 140 odd certificates and 48 explicit non-outer-labeled planar family members. Shared memoization evaluates 86,579 states across this collection; repeat queries evaluate no additional states. The parent agent independently reran the complete revised suite, including the additional lookup/cache/long-path checks, and reproduced every total.

## Palomar preparation

The Lean project pins the reference layout's Lean/Mathlib versions. `lean/palomar/DisplayedOrder/Challenge.lean` imports only Mathlib and copied bare model definitions. It does not import the proof library. `Solution.lean` imports the library and supplies identically generated theorem headers.

`lean/scripts/generate_palomar.py` copies an explicit allowlist of definitions and emits the 22 target headers in both files. Proof-producing equivalence helpers are excluded from the independent definitions. `checks/audit_sources.py` checks synchronization, proof-source escapes, imports, target correspondence and the vendored official v0.4 metadata schema. It does not invoke Lean.

When compilation is desired, run `lake build` inside `lean/`, then the pinned project's normal Comparator/NanoDa workflow. `lean/scripts/Audit.lean` lists the target axiom queries for that later stage. Compilation and submission remain separate from preparation of this uncompiled package.

## Model scope

The population-distance result uses strictly positive displayed-tree weights and positive internal lengths. The common-inheritance MSC corollary assumes a constant substitution rate per coalescent unit. The finite-error guarantee needs a positive lower bound on every nonzero quartet mass. No result is claimed for unrestricted independent-lineage MSC, logDet distances, or identification of the full explicit network.

The construction can be applied to one representative of each taxon block of a supplied blob. It is an extension of the circular order of those blocks; it does not manufacture an outer-labeled planar embedding for the original graph.

License: Apache-2.0. Draft date: November 29, 2026.
