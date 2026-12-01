# Sharp global stability of leaf pruning

**Status: Partial — source-reviewed, uncompiled Lean proof draft.**

Addresses [`grindstaff2019.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv): extend extension-space stability beyond the original supporting orthants and local distance restrictions. The result is uniform in the number of taxa.

## Results

Deleting `m` taxa by ordinary length-summing pruning has the **sharp universal BHV Lipschitz factor `√(m+1)`**. The proof covers every polygonal path through arbitrary orthants. A coordinate-erasure proof establishes that the retained-leaf subcomplex has exactly its intrinsic BHV distance, so the reduced distance is not silently replaced by an ambient shortcut.

The package also provides an all-orthant split-coordinate relaxation, its all-radius neighborhood bound, target perturbation stability, exact finite LP constraints, and candidate rejection certificates. Zero-length edges and unresolved trees are allowed. The simultaneous LP statement uses a common retained anchor; the single-projection result allows any retained anchor.

**Two exact source-audit findings:**

- A 64-taxon family has pruning expansion `√62 > 6 = log₂64`, so that logarithmic factor is not universal.
- A positive binary four-taxon example changes two concatenating edges by `1/6`. Its BHV distance is `√2/6 < 1/4`, but its projected residual is `1/3 > 1/4`. The target has edge lengths `2,1,1`, so the claimed small-radius condition is satisfied.

These comparisons concern the retrieved **2018 arXiv v1** of Grindstaff and Owen. The final 2019 publisher PDF was not obtained; its wording is not assumed identical. Zairis et al.'s separate source gives a **depth-dependent** factor and is not credited with the logarithmic claim.

## Existing literature and remaining scope

Valdez Cabrera and Willis (2025) already give an algorithm for distances between two extension spaces, searching across orthant pairs and beyond earlier compatibility restrictions. That result is **prior work**, not a claim of this PR. Their 2026 Towering space uses different `L²` edge merging. See [literature-audit.md](docs/literature-audit.md).

The original question remains **Partial**. This package does not settle inverse neighborhood bounds, efficient global orthant search, or the full geometry of simultaneous extension spaces. Its finite LP procedure is exact but has no polynomial global running-time guarantee.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean proof library](lean/GlobalPruning.lean), with literal split coordinates and polygonal paths.
- [Independent Challenge](lean/palomar/GlobalPruning/Challenge.lean), [matching Solution](lean/palomar/GlobalPruning/Solution.lean), Comparator and v0.4 metadata.
- [Formal scope and statement map](docs/formal-scope.md).
- [Exact independent checker](checks/verify.py) and [results](checks/results.json).
- [Submission instructions](SUBMISSION.md) and [status](STATUS.md).

## Verification

Executed checks compare literal graph pruning and degree-two suppression against split fibers, including all 124 binary labeled trees on three through six taxa. They cover **2,908 graph restrictions**, **13,740 fibers**, **8,724 rational signed-energy inequalities**, **832 unresolved supports**, **8,320 LP rows**, and **65 sharp families**. Both concrete obstructions use exact rational calculations.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The source checker confirms identical definitions and all 24 Challenge/Solution statement headers. Proof-bearing files contain no `sorry`, `admit`, added axioms, `unsafe`, or `native_decide`. Only Challenge targets have intentional holes.

**No Lean compilation, kernel verification, runtime axiom audit, Comparator or NanoDa execution has been performed.** The package is prepared for formal checking; it has not been submitted to or accepted by Palomar. No human or source-author endorsement is claimed.

## Layout and attribution

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/`, `lean/`, `checks/`, and Palomar files under `lean/palomar/GlobalPruning/`. Its pinned Lean/Mathlib configuration and enforcing audit infrastructure are adapted from that reference.

The-Anh Vu-Le directed the research. OpenAI Codex researched the sources, developed the results and source-level Lean proof draft, and prepared the checks and manuscript. License: Apache-2.0, as in the repository.
