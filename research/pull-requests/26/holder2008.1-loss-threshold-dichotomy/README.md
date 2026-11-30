# The one-half complexity threshold for asymmetric phylogenetic consensus

**Question:** [`holder2008.1`](https://doi.org/10.1080/10635150802422308), Holder, Sukumaran, and Lewis (2008), “Per Branch Loss Functions That Emphasize Power,” p. 819.

For every **fixed rational penalty `0 < α < 1/2`**, minimum posterior expected per-branch loss is NP-hard even for an explicitly supplied **uniform sample of binary trees**. The decision version is NP-complete. At and above one half, strict support thresholding gives an optimum. The reported tree is allowed to be unresolved, as in the original decision problem.

The new part is fixed positive penalties below one half with actual binary posterior inputs. The original paper already recognizes hardness at zero penalty; Phillips and Warnow (1996) already prove asymmetric median tree hardness and discuss hardness of the shifted-support Nelson basis objective. The majority-rule result is also prior work.

## Stronger consequences

- The graph of incompatible positive-gain splits can be planar, have maximum degree six, and have any prescribed fixed lower bound on its girth.
- Every fixed rational phylogenetic gamma-centroid parameter greater than one is NP-hard, using `alpha = 1 / (gamma + 1)`.
- The proof gives an exact optimizer extraction, not merely a comparison of two specially selected reports.

The input model is finite empirical posterior postprocessing. The construction does **not** establish realizability under one fixed biological likelihood, prior, and alignment. That stronger restriction remains open here.

## Proof idea

Replace each graph edge by two odd paths with opposite cycle orientations. The resulting graph has independence number `2 * ell * edge_count + independence_number(original_graph)` and an explicit regular cover by dominating independent sets. Private taxa and edge-marker taxa turn graph adjacency into split incompatibility.

Each independent set gives a coarse phylogenetic tree. Domination ensures that a missing candidate split cannot appear in any refinement. Cyclic caterpillar refinements make all input trees binary while keeping every additional split below the chosen positive penalty. Candidate splits retain the exact common support `ell / (2 * ell + 1)`, so minimizing expected loss is exactly maximum independent set.

## Files

| File | Purpose |
|---|---|
| [`docs/paper.tex`](docs/paper.tex), [`docs/paper.pdf`](docs/paper.pdf) | Complete paper proof and explicit formalization boundary |
| [`docs/research_notes.md`](docs/research_notes.md) | Source screening, discarded routes, and remaining questions |
| [`lean/LossThreshold/Main.lean`](lean/LossThreshold/Main.lean) | Entry point for proof-source drafts |
| [`lean/LossThreshold/Defs.lean`](lean/LossThreshold/Defs.lean) | Actual posterior loss, finite clades, graph encoding, and endpoint scores |
| [`lean/LossThreshold/Cycle.lean`](lean/LossThreshold/Cycle.lean) | Explicit rotated cycle cover: regularity, independence, domination |
| [`lean/LossThreshold/Dilution.lean`](lean/LossThreshold/Dilution.lean) | Unique cyclic starts, incidence counting, and mixture bound |
| [`lean/LossThreshold/Refinement.lean`](lean/LossThreshold/Refinement.lean) | Exact candidate preservation and optimizer extraction |
| [`lean/palomar/LossThreshold/Challenge.lean`](lean/palomar/LossThreshold/Challenge.lean) | Eighteen matching statement targets; imports theorem-free definitions only |
| [`lean/palomar/LossThreshold/Solution.lean`](lean/palomar/LossThreshold/Solution.lean) | Proofs of the same targets from the library |
| [`lean/palomar/LossThreshold/formalization.yaml`](lean/palomar/LossThreshold/formalization.yaml) | Palomar v0.4 metadata, including exact scope and uncompiled status |
| [`lean/palomar/LossThreshold/comparator.json`](lean/palomar/LossThreshold/comparator.json) | Target and permitted-axiom configuration |
| [`checks/verify.py`](checks/verify.py), [`checks/results.json`](checks/results.json) | Independent exact graph, path, cycle, and actual binary posterior checks |

## Verification status

**Mathematical and source review completed; Lean compilation and kernel verification have not been run.** The library and supplied solution contain no `sorry`, `admit`, custom `axiom`, or `native_decide`. The challenge intentionally contains one hole per target. Source inspection is not a compiler check, and elaboration/API errors may remain.

The exact formal layer covers expected loss, majority thresholding, the explicit graph-to-clade representation, regularity and domination of rotated odd-cycle sets under their stated color-map hypotheses, path upper bounds, endpoint-score cleanup, refinement preservation, cyclic counting, optimizer extraction, and the gamma-centroid objective equivalence. The manuscript states these same results with the same assumptions.

The full NP-completeness theorem is a paper proof. Its remaining construction wrappers—instantiating the doubled subdivision and its color map, building binary tree objects from the child partitions, and complexity theory—are **not** presented as a fully formal Lean theorem. The package's challenge targets this delimited formal layer. This is an explicit scope limitation, not a hidden realizability assumption.

Run the completed checks from this directory:

```sh
python checks/verify.py
python lean/scripts/check_package.py
```

The exact checker passed 24 endpoint cases, 92 graph-gadget instances, 1,104 cyclic designs, 2,401 rational constant choices, and four complete binary posterior samples. The latter contain 100–370 taxa and 225–963 trees. All candidate frequencies, extra-support bounds, binary split counts, and expected losses were checked with integer and rational arithmetic. A second independently written binary-posterior checker is also supplied.

The dependency manifest pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the reference layout's Lean toolchain. The following verification steps remain for the submitting environment; they were not run here:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the Palomar comparator with `palomar/LossThreshold/comparator.json`. No Palomar upload, acceptance, or independent human review is claimed.

The exact repository/project coordinates and commands are in [SUBMISSION.md](lean/palomar/LossThreshold/SUBMISSION.md).

## Sources

- Holder, Sukumaran, and Lewis (2008), [doi:10.1080/10635150802422308](https://doi.org/10.1080/10635150802422308).
- Phillips and Warnow (1996), [doi:10.1016/S0166-218X(96)00071-6](https://doi.org/10.1016/S0166-218X(96)00071-6).
- Hamada et al. (2011), [doi:10.1371/journal.pone.0016450](https://doi.org/10.1371/journal.pone.0016450).
- Hamada and Asai (2012), [doi:10.1089/cmb.2011.0197](https://doi.org/10.1089/cmb.2011.0197).
- Garey, Johnson, and Stockmeyer (1976), [doi:10.1016/0304-3975(76)90059-1](https://doi.org/10.1016/0304-3975(76)90059-1).

The maintainer directed the research; agents wrote the draft proof, code, checks, and manuscript. Source authors have not been contacted.
