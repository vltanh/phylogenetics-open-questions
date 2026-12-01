# Fixed-gap minimum-increment additive tree fitting

The pinned Lean build and local axiom audit passed for `OneSided.gap`. This formal variant verifies the scaled and padded witness matrix obtained from the direct reduction in #500 and #519. [Earlier direct reduction](../farach1995.1-one-sided-hardness-pr-500/README.md), [midpoint proof](../farach1995.1-min-increment-hardness/README.md).

The 1995 question of Farach, Kannan and Warnow asks whether one-sided minimum-increment additive fitting in the infinity norm admits a polynomial-time exact algorithm. Ma, Wang and Zhang (1999) report NP-completeness and prove a quadratic-time 3-approximation. Prior repository notes (PR #26) did not close the exact one-sided reduction from the better-known two-sided hardness. We use the variable–clause geometry of Agarwala et al. (1999) to give a direct, bounded-integer one-sided gap construction instead of subtracting pendant lengths.

For every separated 3-CNF, the constructed matrix has entries 1–2001 off diagonal, a satisfying formula admits budget 400, and an unsatisfiable formula admits no fit at budget 402. NP-completeness and NP-hardness of approximation at ratio 201/200 follow. The original model permits nonnegative dissimilarities; hardness for triangle-inequality input is not claimed. No first-resolution or priority claim is made.

## Package

* [Draft manuscript](docs/paper.md) — complete construction, proof, complexity consequences and provenance.
* [Definitions](lean/OneSided/Defs.lean), [soundness](lean/OneSided/Sound.lean), [ray lemmas](lean/OneSided/Rays.lean), [completeness and main theorem](lean/OneSided/Main.lean).
* [Palomar Challenge](lean/palomar/OneSided/Challenge.lean), [Solution](lean/palomar/OneSided/Solution.lean), [Comparator](lean/palomar/OneSided/comparator.json), [metadata](lean/palomar/OneSided/formalization.yaml).
* [Independent checks](checks/verify.py) — small exhaustive placement bounds, not a substitute for proof.

The Palomar target is `OneSided.gap`; the Challenge imports Mathlib only and repeats the definitions verbatim. The theorem encodes the full gap equivalence using the standard metric/four-point characterization. Standard complexity-theory consequences and the classical tree-metric characterization are not mechanized. Lean verifies the construction as a triangle- and four-point-satisfying distance, the explicit witness bounds and the two fixed-budget equivalences. The metadata validates against schema v0.4. Comparator and NanoDa validation remain pending.

## Reproduce / validate

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Lean/mathlib pin follows the reference package, v4.37.0-rc1. Comparator may need bubblewrap and an installed comparator tool. The proposed Palomar project path is this directory's `lean/`.

## Source audit

* [Earlier repository investigation](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/research/notes/GENE_TREE_ESTIMATION_ROUND2.md) identified the failure of the naive shift proof; this is a completion of that investigation, not a new unrelated question.
* Original source: DOI 10.1007/BF01188585.
* Two-sided hardness: DOI 10.1137/S0097539795296334; adaptation from Section 5.
* One-sided NP-completeness reported and 3-approximation proved: DOI 10.1023/A:1009837726913.
* The cited Wu–Chao–Tang conference paper's exact hardness argument was not independently recovered. This direct proof does not depend on that attribution.

The user directed the research and packaging; GPT-6.2 drafted the proof, paper, Lean source and metadata. Independent human review remains pending.
