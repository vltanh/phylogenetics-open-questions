# When distances recover a species tree under gene duplication and loss

[Question](../../../questions/disco.3.json) · [Draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](PROOF_MAP.md)

A normalized product moment of gene copy counts consistently recovers rooted topology under a branching model with positive internal variance increments. With homogeneous positive duplication and loss on an ultrametric tree, the four-species filter in ASTRID-DISCO can force every greedy balanced minimum evolution order to the same wrong topology. For MiniNJ and ASTRID-multi, distinct examples of unfiltered distances give the wrong quartet under branch-dependent rates.

The proposed internode rules have additive regimes and fail in general. Exchangeable survival can preserve filtered additivity. With pure loss on internal edges, terminal duplication and loss contribute through survival probabilities and pendant corrections to the unfiltered metric. All the exact reconstruction rules are consistent at sufficiently low positive rates on a fixed tree. The negative examples use exact gene trees without incomplete lineage sorting. The multicopy examples weight covering families equally and distinguish the alternative lengths assigned to an isolated pair.

## What the examples separate

* At loss rate one and duplication rate at most `10⁻⁷` on the specified ultrametric tree, the filtered distance matrix favors the three-cherry tree. Its boundary BME advantage is `5/56` and the unique wrong optimum persists under the stated perturbation.
* With one unfiltered contribution per covering family, the stem duplication model yields `AD|BC` in place of `AB|CD` for the minimum and the mean. The survival probabilities depend on whether a two-leaf restriction has length one or two.
* The count estimator uses families with at least one reported copy. Its ascertainment correction does not extend to the four-species filter.

## Verification

Lean checks the copy-count moment identity and strict node increments for a nonempty taxon set, ratio convergence, linkage and error inequalities, half-edge formulas, exact filtered matrices and BME comparisons, the homogeneous perturbation estimates, and the multicopy coefficients, tail and strict quartet inequalities. The manuscript supplies the branching and coupling arguments, path and search geometry, interpretation of the masks, and correspondence to the mathematical algorithms.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run with Python 3.10 or later, PyYAML and the pinned Lean toolchain. The archive checker verifies the interface headers, metadata alignment and archive contents. The kernel audit runs separately.

```sh
python3 checks/verify.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Lean guide](lean/README.md) · [Challenge](lean/palomar/DiscoCount/Challenge.lean) · [Solution](lean/palomar/DiscoCount/Solution.lean) · [Lean source archive](disco-count-palomar.zip)
