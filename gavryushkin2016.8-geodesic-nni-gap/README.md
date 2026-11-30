# Partial: a robust linear gap between t-geodesic itineraries and ordinary NNI

Question: **gavryushkin2016.8**, “Metric geometry and geodesic algorithms,” further work in Gavryushkin–Drummond (2016), Section 5.2, p. 207. The source row is preserved in `checks/source-question.tsv`.

## Result

For every number n≥3 of taxa, take the opposite common-anchor caterpillars. Fix any strictly increasing positive initial divergence times. Outside finitely many explicit hyperplanes in the chamber of decreasing final times:

- The unique **global Euclidean t-geodesic** is the affine path in common-star coordinates, including against paths outside the caterpillar family.
- Its itinerary has exactly **(n−1)(n−2)/2 genuine rooted-NNI topology changes**.
- The ordinary rooted-NNI endpoint distance D satisfies **n−2≤D≤2n−5**, proved with actual binary-tree moves and a literal recursive shortcut.
- Its itinerary is therefore a factor **Θ(n)** longer than an ordinary-NNI shortest path. For n≥5 it is strictly longer.
- For **every** generic pair sharing a supporting taxon tree G, if r counts its mismatched proper clades, K≤r(r+1)/2 and K/D≤(r+1)/2≤(n−1)/2. Thus the worst-case inflation over this entire class is Θ(n). This includes every generic caterpillar-to-arbitrary-tree pair; general-G rank-only events are omitted from K.
- These statements persist under an arbitrary fixed positive height cap. Explicit rational witnesses have distinct event times 1/(1+2^i+2^j) and polynomial-size encoding.

The common-star CLI `checks/gap.py` computes the exact metric distance and all collision events in O(n log n+K log(K+1)) arithmetic operations and O(n+K) storage, where K is the output inversion count. Full tree output is optional and has an additional stated output/reconstruction cost. Simultaneous events are grouped honestly.

The paper is `docs/paper.pdf`, with complete source in `docs/paper.tex`.

## What is new, and what was answered earlier

**The reversed family and its quadratic RNNI distance were already proved** by Collienne–Gavryushkin 2021, Corollary 1. General caterpillar RNNI inversion formulas are in Collienne et al. (2021), Theorem 4. We claim no new discrete RNNI theorem. The proposed contribution is the continuous Euclidean-geodesic bridge, its robust exact event count, the explicit simple-crossing times, and the quantitative comparison with unrestricted rooted NNI.

The original broad investigation is still **Partial**. General t-geodesic computation, arbitrary-topology transition bounds, and a full criterion for ordinary-NNI shortestness remain open here. `PRIOR_WORK.md` records repository and primary-literature checks. The contemporaneous common-apartment work in PR 307 is credited; the calibration needed here is proved self-containedly.

## Formal and computational validation

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The pinned Lean/Mathlib version is v4.37.0-rc1. There are **75 independent Palomar theorem targets**, covering the matrix/path algebra, literal tree moves and minimum cost, crossing formulas and adjacency, full-measure genericity, explicit family and ratio bounds, and affine clade separation with active-path isolation.

**Lean is source-reviewed and uncompiled.** The Solution repeats all definitions and proofs and imports only Mathlib; it does not import the Challenge or canonical project library. Exact source replay/signature checks passed. Canonical sources and Solution have no proof holes or custom axioms. No elaboration, kernel replay, executable axiom audit, Comparator, NanoDa or external Palomar submission was performed.

The concrete t-space quotient and partition-flag construction, supporting-tree/hierarchy-group counting, metric-injectivity interpretation, and crossing-to-tree interpretation are mathematical proofs in the paper, with their formal boundary stated in `REVIEW.md`; this is not advertised as a complete formal library of t-space.

Run the non-compilation checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
python3 checks/build_archive.py --check
python3 checks/gap.py 8
```

Independent exact checks include 2024 simple geodesic transitions, 484 shortcut edges, 152 permutation profiles, 1386 genericity fixtures, 152 common-prefix block profiles, three degenerate cases, and BFS distances for n=3,…,7. A separate direct-forest suite checks 700 general common-support pairs, 2926 genuine NNI events, 1305 rank-only events and 81 same-topology cases. See `checks/results.json`.

The deterministic complete package is `palomar-submission.zip`, with a source manifest and SHA-256 sidecar. Submission instructions are in `SUBMISSION.md`.
