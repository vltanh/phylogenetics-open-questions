# Sharp labeled RF diameters and an exact caterpillar class

**Verification.** The pinned Lean build and axiom audit passed for 249 project declarations. Lean and NanoDa accepted all 11 Comparator targets.

Research draft for **sanchez2024.3**, the ELRF/LRF diameter question in López Sánchez et al. (WABI 2024; expanded journal version, 2025).

For unrooted trees with `n ≥ 3` distinct leaves, no degree-two internal vertices, and two internal labels, the paper gives the exact diameters:

- **ELRF: `3n − 8`.** Opposite alternating labels on quartet-opposed binary caterpillars attain the bound for every `n ≥ 4`; differently colored stars handle `n = 3`.
- **LRF: `2n − 5`.** This also holds for any internal-label alphabet with at least two symbols. The lower-bound witnesses have disjoint internal splits and are monochromatic in different labels.
- **An exact ELRF algorithm for a larger class.** If two caterpillars have endpoint pairs displaying conflicting quartets and internal color words `w,v`, their distance is `|w| + |v| − 2 + min(r₀(w)+r₀(v), r₁(w)+r₁(v))`, where `rᵢ` counts monochromatic runs. The class includes nonbinary caterpillars. The formula and a witnessing edit list take linear time.
- **A general lower certificate.** Any discordant quartet gives RF split disagreement plus the same minimum run penalty as a lower bound on arbitrary ELRF edit paths.

The lower bound handles interleaved expansions and contractions, temporary splits, and neutral branches. It does not assume that an optimal path passes through a full star. It derives a star in the **four-leaf restriction** and charges its color change using the central path.

## Prior work and precise scope

The upper bounds are due to López Sánchez et al. The 2020 ELRF paper of Briand et al. already gives the `e+e′+m` upper bound, claims a sharp `m=9` example, and solves optimal contraction of a mixed tree to a star. The 2022 LRF paper already supplies an exact island formula and a general linear-time algorithm. This draft contributes the arbitrary-detour quartet obstruction, the exact opposed-caterpillar formula, and a uniform diameter proof with explicit extremizers. It does not claim a new general LRF algorithm or settle polynomial-time computation of general ELRF.

These are the published **unrestricted labeled-tree spaces**. Intermediate trees are not required to reconcile with one fixed species tree.

## Paper, Lean, and verification status

- [Draft manuscript](docs/paper.tex) and [rendered manuscript](docs/paper.pdf).
- [Canonical definitions](lean/LabeledRF/Defs.lean), [word calculus](lean/LabeledRF/Words.lean), [constructive collapse](lean/LabeledRF/Collapse.lean), [quartet obstruction](lean/LabeledRF/Quartet.lean), [split/color accounting](lean/LabeledRF/Accounting.lean), and [main imports](lean/LabeledRF/Main.lean).
- [Exact correspondence and boundaries](docs/ALIGNMENT.md).
- [Independent checks and review](docs/AUDIT.md).
- [Palomar Challenge](lean/palomar/LabeledRF/Challenge.lean), [Solution](lean/palomar/LabeledRF/Solution.lean), [comparator](lean/palomar/LabeledRF/comparator.json), and [metadata](lean/palomar/LabeledRF/formalization.yaml).

**The Lean sources are source-reviewed drafts and have not been compiled.** The proof modules and Solution contain no `sorry`, `admit`, new axioms, or `native_decide`. Only the Challenge has intentional holes. Eleven target signatures are synchronized directly from the proof source. The prepared audit commands have not been run by Lean.

The formal scope consists of the concrete four-terminal core, primitive word edits and optimal word collapse, arbitrary core-trace obstruction, finite split accounting, label accounting, and extremal arithmetic. The **full-tree-to-quartet projection**, realization of full caterpillar extremizers, and runtime argument are proved in the paper and independently checked in Python; they are explicitly not claimed as Lean theorems. Thus the complete diameter theorem is a paper proof with a substantial Lean proof draft for its combinatorial core, not a completed kernel-verified graph theorem.

## Reproduce the completed checks

From this directory:

```bash
python checks/caterpillar_formula.py
python checks/quartet_projection.py
python lean/scripts/sync_challenge.py --check
```

The first checker builds the complete literal edit graphs for `n=3,4,5,6` with `2,14,162,2622` colored states. Breadth-first search verifies all-pairs ELRF diameters through `n=5`, 336 opposed-caterpillar color pairs through `n=6`, and the LRF witnesses. At six leaves, the state graph is complete but distance sources are restricted; the global upper bound is theoretical.

The second checker independently constructs graph restrictions and checks all local edits on 4–6 leaves: 2,798 colored states, 7,112 topology edits, 9,910 flips, and 1,860 star/shape transitions. Its implementation is separate from the rooted tuple edit-graph checker and from the Lean core.

Lean/Mathlib are pinned to `v4.37.0-rc1`. A later compilation can be requested with `lake build` from `lean/`; no compilation is required or represented as completed in this submission draft.

## Primary sources

- López Sánchez et al. (2024), [WABI paper](https://doi.org/10.4230/LIPIcs.WABI.2024.20), Proposition 9.
- López Sánchez et al. (2025), [journal paper](https://doi.org/10.1186/s13015-025-00284-8), Proposition 2 and following discussion.
- Briand et al. (2020), [ELRF paper](https://doi.org/10.1186/s12864-020-07011-0), Lemmas 5 and 7, Figure 4.
- Briand et al. (2022), [LRF paper](https://doi.org/10.1093/sysbio/syac028), Corollary 1 and Theorem 2.

## Submission package

[Submission guide](SUBMISSION.md) · [Source archive](palomar-submission.zip) · [Archive checksum](submission.sha256) · [Source manifest](manifest.sha256) · [Package review receipt](checks/package_verification.json).
