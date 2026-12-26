# Resistance metrics that are Kalmanson under every positive weighting

**Question:** `forcey2020-networks.3`  
**Catalogue status:** **Partial**  
**Result:** Complete characterization for a prescribed circular terminal order and **all** positive edge weights.

For a finite connected graph, effective resistance is Kalmanson in the prescribed order for every positive conductance assignment **if and only if no vertex-disjoint paths join alternating terminals**. A crossing linkage can be extended to a spanning two-forest. Give its edges conductance `1` and every other edge conductance `1/(2^m+1)`, where `m` is the number of edges: both Kalmanson inequalities of that quartet fail strictly. Equivalently, the edge resistances are the positive integers `1` and `2^m+1`.

This yields an exact support characterization, rational obstruction certificates, and polynomial recognition through the classical undirected two-disjoint-paths algorithm. The supplied Python implementation is an exhaustive small-instance certificate prototype; it does not implement that polynomial algorithm.

The original question asks for necessary conditions on a weighted network more broadly. That question remains **Partial** here. A single weighting can satisfy the inequalities even when a crossing linkage exists: unit-conductance `K4` is equilateral. The order is fixed before weights are quantified. No claim is made about interchanging these quantifiers or identifying a favorable order for a given weighted graph.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: draft paper with all proofs, provenance, and scope.
- `lean/ResistanceKalmanson/`: exact graph definitions and complete proof-source bodies.
- `lean/palomar/ResistanceKalmanson/`: independent Challenge, Solution, comparator configuration, and `formalization.yaml`.
- `checks/classify_uniform.py`: exact certificate generator, with a `K4` example.
- `checks/verify.py` and `checks/results.json`: independent exact arithmetic verification.
- `docs/coverage.md`: paper-to-Lean statement and proof map.
- `docs/research-log.md`: original source, prior-art screen, and excluded earlier candidates.
- `VERIFICATION.md` and `SUBMISSION.md`: verification boundary and Palomar handoff.
- `palomar_submission.zip`: deterministic submission bundle; regenerate with `python checks/package.py`.

## Verification

The independent checker passes all **766 connected labeled graphs** on four or five vertices, **11,034 quartet/order cases**, **5,445 strict obstruction certificates**, and **6,211 exact grounded-Laplacian calculations**. It compares direct disjoint-path search, spanning-forest enumeration, and a separate voltage calculation using rational Gaussian elimination.

The Lean draft has been source-reviewed, including the actual linkage-to-forest graph proof. **Lean has not been compiled or kernel-checked**, as permitted by the request. The standard equivalence between the Kirchhoff forest quotient and electrical effective resistance is cited background; the draft adopts that quotient as its resistance definition. It does not assume the new linkage criterion. There are no proof holes in the implementation or Solution; the independent Challenge intentionally has 11 placeholders.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/classify_uniform.py checks/example_k4.json
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_source.py
python checks/package.py
```

The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference layout. Later kernel verification can use `lake build` and `lake env lean scripts/Audit.lean` from `lean/`; neither command was run for this draft.

## Primary sources

Forcey and Scalzo's [2020 paper, Section 5.3](https://doi.org/10.3389/fgene.2020.586664) poses the source question. Forcey's [2023 paper](https://doi.org/10.1137/22M1473844) already proves circular planar sufficiency. The forest identity is standard background from [Chaiken's all-minors matrix-tree theorem](https://doi.org/10.1137/0603033). Polynomial recognition uses [Shiloach's two-paths algorithm](https://doi.org/10.1145/322203.322207). The novelty screen also includes [Gorbounov and Kazakov (2025)](https://arxiv.org/abs/2501.01383), their [2026 extended abstract](https://arxiv.org/abs/2601.08465), and [Tarasov's 2026 thesis abstract](https://www.hse.ru/en/edu/vkr/1162697106). No explicit all-weight arbitrary-support linkage characterization was found in that screen; priority is provisional, particularly because the full thesis text was unavailable.
