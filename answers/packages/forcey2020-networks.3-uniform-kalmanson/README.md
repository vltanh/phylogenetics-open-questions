# Resistance metrics that are Kalmanson under every positive weighting

**Question:** `forcey2020-networks.3`  
**Catalogue status:** **Partial**  
**Result:** Complete characterization for a prescribed circular terminal order and **all** positive edge weights.

For a finite connected graph, effective resistance is Kalmanson in the prescribed order for every positive conductance assignment **if and only if no vertex-disjoint paths join alternating terminals**. A crossing linkage can be extended to a spanning two-forest. Give its edges conductance `1` and every other edge conductance `1/(2^m+1)`, where `m` is the number of edges: both Kalmanson inequalities of that quartet fail strictly. Equivalently, the edge resistances are the positive integers `1` and `2^m+1`.

This yields an exact support characterization, rational obstruction certificates, and polynomial recognition through the classical undirected two-disjoint-paths algorithm. The Python prototype generates certificates for small instances by exhaustive path search.

The original question asks for necessary conditions on a weighted network more broadly. That question remains **Partial** here. A single weighting can satisfy the inequalities even when a crossing linkage exists: unit-conductance `K4` is equilateral. The order is fixed before weights are quantified. Finding a favorable order for a given weighted graph remains open here.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: manuscript with the proofs and scope.
- `lean/ResistanceKalmanson/`: Lean graph definitions and proofs.
- `lean/palomar/ResistanceKalmanson/`: independent Challenge, Solution, comparator configuration, and `formalization.yaml`.
- `checks/classify_uniform.py`: exact certificate generator, with a `K4` example.
- `checks/verify.py` and `checks/results.json`: independent exact arithmetic verification.
- `docs/coverage.md`: paper-to-Lean statement and proof map.
- `docs/research-log.md`: original source, prior-art screen, and excluded earlier candidates.
- `VERIFICATION.md` and `SUBMISSION.md`: verification record and Palomar coordinates.
- `palomar_submission.zip`: deterministic submission bundle; regenerate with `python checks/package.py`.

## Verification

The [verification record](VERIFICATION.md) describes the independent mathematical review, the exact graph and voltage checks, the pinned Lean build, and the kernel replay. Lean proves the graph and forest results using the standard Kirchhoff forest quotient.

## Reproduce

From this directory:

```sh
python checks/verify.py
python checks/classify_uniform.py checks/example_k4.json
python lean/scripts/sync_challenge_defs.py --check
python checks/audit_source.py
python checks/package.py
```

The Lean project pins `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The build and Comparator commands are in [SUBMISSION.md](SUBMISSION.md).

## Primary sources

Forcey and Scalzo's [2020 paper, Section 5.3](https://doi.org/10.3389/fgene.2020.586664) poses the source question. Forcey's [2023 paper](https://doi.org/10.1137/22M1473844) already proves circular planar sufficiency. The forest identity is standard background from [Chaiken's all-minors matrix-tree theorem](https://doi.org/10.1137/0603033). Polynomial recognition uses [Shiloach's two-paths algorithm](https://doi.org/10.1145/322203.322207). The novelty screen also includes [Gorbounov and Kazakov (2025)](https://arxiv.org/abs/2501.01383), their [2026 extended abstract](https://arxiv.org/abs/2601.08465), and [Tarasov's 2026 thesis abstract](https://www.hse.ru/en/edu/vkr/1162697106). No explicit all-weight arbitrary-support linkage characterization was found in that screen; priority is provisional, particularly because the full thesis text was unavailable.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex assisted with the manuscript, proof sources, and independent review.
