# Counting distinct softwired clusters

**Catalogue status: Partial. Scoped result: Claimed. Lean: source-reviewed and uncompiled.**

Question `nakhleh2005-networks.1` asks to count the trees and clusters induced by a phylogenetic network. The tree-counting half already has a published hardness result. This package supplies a new proposed result for **distinct softwired clusters**:

> Exact counting is #P-complete even for simple binary temporal normal networks, with contemporaneous leaves and at most two reticulations on any root-to-leaf path.

The result gives #P-hardness for arbitrary networks. Membership of the unrestricted problem in #P is **not** asserted. That remaining distinction, and the already-published tree result, are why the catalogue question remains Partial.

## Exact construction and reduction

For a loopless multigraph `G` with `n` vertices and `m` named edge occurrences, a concrete network `N_G` has `n+m+2` leaves and `n+m` reticulations. Its number of distinct nonempty proper clusters is

```
2 * sum_{A subset V(G)} 2^{cut_G(A)} + sum_{v in V(G)} 2^{degree_G(v)} + m.
```

This counts taxon sets once, regardless of how many switchings realize them. Root-inclusive counts add one. The proper-cluster convention matches the original paper's clusters induced by tree edges.

A triangle construction turns a source graph `H` into `G`; parallel occurrences in `G` become different reticulation/leaf gadgets, so the resulting network has no parallel arcs. With `k=|V(H)|+2`, one count `C` recovers the number of independent sets of `H` by

```
floor((C - sum_v 2^{degree_G(v)} - 3*k*|E(H)|) / 2^{2*k*|E(H)|+2}).
```

The construction, integer sizes, and decoding all take polynomial time. Polynomial Cluster Containment for tree-child networks gives #P membership on the restricted class; the reduction supplies hardness.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: complete mathematical argument, source conventions, explicit scope and theorem map.
- `lean/SoftwiredCounting/`: literal switching arcs, path/descendant equivalence, time and acyclicity certificates, shortcut exclusion, exact unary-contraction transfer, duplicate-free cluster coding, and one-query reduction.
- `checks/verify.py`: independent adjacency-list construction and all-switching oracle; `checks/results.json` records the results.
- `STATUS.md`, `PRIOR_WORK.md`, `SELECTION.md`, and `PROOF_SCOPE.md`: research and verification boundaries.
- `lean/palomar/SoftwiredCounting/`: standalone Challenge/Solution and registry metadata.
- `SUBMISSION.md` and the deterministic submission archive: reproducible Palomar handoff.
- [Submission archive](palomar-submission.zip), [source hashes](SHA256SUMS), and
  [independent review](REVIEW.md), including a second all-switching checker.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## Verification

Run `python checks/verify.py --output checks/results.json` from this directory. It checks 86 graph instances, 48,238 actual switchings, and 1,100 independent-set reductions. The graph oracle does not evaluate the claimed counting formula. Binary degree profiles, acyclicity, tree-child status, absence of shortcuts, temporal times and suppression invariance are checked independently.

Lean was reviewed mathematically and at source level. **No Lean compilation, kernel check, executed axiom audit, Comparator/NanoDa run, or external Palomar submission is claimed.** The proof library contains no `sorry`, `admit`, or added axioms. `PROOF_SCOPE.md` identifies the standard external complexity facts and the compact-network interpretation.

## Primary sources

Nakhleh and Wang (2005), [original question and network definitions](https://www.cs.rice.edu/~nakhleh/Papers/LNCS_TCSB05.pdf); Linz, St. John and Semple (2013), [published tree-counting hardness](https://doi.org/10.1137/12089394X); van Iersel, Semple and Steel (2010), [polynomial tree-child cluster membership](https://www.math.canterbury.ac.nz/~c.semple/papers/ISSa10.pdf); Gambette, Huber and Kelk, [earlier level-one cluster counts](https://doi.org/10.1007/s00285-016-1068-3). The novelty search and already-solved older candidates are documented in `PRIOR_WORK.md`.
