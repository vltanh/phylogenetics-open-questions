# Quadratic endpoint compression for weighted noncollinear anchoring

**Question:** `darling2004.1`, Mauve (2004), maximum-weight noncollinear anchoring with a minimum LCB weight. This directory is a research draft following the fixing-taxon reference layout.

The result reduces the entire weighted anchoring instance to at most

\[
\frac{n(n+1)}2
\]

endpoint candidates, for any number of genomes. For each feasible endpoint pair, keep one maximum-score collinear chain. Replacing a block by that chain preserves its interval conflicts and improves its score. The resulting candidate packing has **exactly the original optimum** in the standard preprocessed, all-genome strip-cover formulation.

All endpoint values are computed in **O(G n² + n³)** arithmetic/comparison operations. They work simultaneously for every nonnegative block threshold. Scores may be arbitrary rational numbers, including negative individual scores; the source's positive integer anchor lengths are included. Heavy singleton blocks are handled explicitly. The exact binary model has at most **G n interval constraints**, although its written incidence matrix can have **O(G n³)** entries.

## Contents

- [Draft paper](docs/paper.pdf), [LaTeX](docs/paper.tex), [theorem map](THEOREM_MAP.md).
- [Exact solver and binary-model exporter](solver/anchors.py), with [example input](solver/example.json).
- [Lean sources](lean/EndpointAnchoring/), independent [Challenge](lean/palomar/EndpointAnchoring/Challenge.lean), complete [Solution](lean/palomar/EndpointAnchoring/Solution.lean), and 22 synchronized targets.
- [Submission instructions](SUBMISSION.md), [archive](submission.tar.gz), [verification record](VERIFICATION.md), [independent review](REVIEW.md), and [literature audit](LITERATURE.md).
- [Question selection and exclusions](RESEARCH_SELECTION.md), [parked route](CHECKPOINT.md).

```sh
python solver/anchors.py solver/example.json
python solver/anchors.py solver/example.json --lp /tmp/anchors.lp
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package.py --check
```

The example has optimum **19** and retains anchors 1, 3, 4, and 6. The returned `block_cover` can contain neighboring blocks that merge in the maximal LCB decomposition; their merged score remains feasible.

## Scope and status

This is an exact candidate-compression theorem and an implemented exponential-time exact solver, with an approximation-preserving reduction. Existing MSR hardness, prestrip/interval packing, and split-interval approximation results are credited. The proposed improvement is the quadratic endpoint family for arbitrary weights and thresholds; no exhaustive novelty certification is claimed.

Input anchors must occur once in every genome and have been made nonoverlapping. Duplicate-occurrence resolution, subset anchors, anchor discovery, and genome-scale performance are outside this result. The standard equivalence between maximal common-adjacency LCBs and hull-disjoint block covers is explained mathematically and credited as background. Lean formalizes the concrete block-cover problem and its signed-score coarsening lemma; it does not separately formalize that genome-component library.

**Lean is source-reviewed and uncompiled.** The implementation and Solution contain no proof admissions. Kernel checking, runtime axiom inspection, Comparator, NanoDa, and external Palomar submission remain pending. No human expert endorsement is claimed. See [VERIFICATION.md](VERIFICATION.md) for the checks actually performed.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex agents developed and internally reviewed the argument, sources, solver, and package. Apache-2.0; [LICENSE](LICENSE).
