# Claimed — yule1925.3: exact recovery after a cataclysm

**Question.** Yule (1925), Section IV, pp. 59–60: find the genus-size distribution after a mass extinction and further evolution. [Catalogue](../../../../questions.tsv) · [Original paper](https://doi.org/10.1098/rstb.1925.0002).

**Resolution.** Exact generating function for Yule's original finite-time expected-frequency law with arbitrary independent survival probability p > 0, species birth rate s, genus birth rate g, pre-event age T, and recovery duration t. The entire distribution is identified, not just a moment or asymptotic tail. Conditional on survival a geometric cohort with excess mean r has excess mean rp+u+rpu after recovery, where u=exp(st)-1. Its survival weight is p(1+r)/(1+rp). Integrating the updated cohorts and adding the new genus age mixture gives the result. Complete extinction p=0 has no normalized live-genus distribution.

**Prior work.** Related live/fossil genus-size models and generating functions appear in [Reed–Hughes 2002](https://doi.org/10.1006/jtbi.2002.3009) and [2007](https://doi.org/10.1186/1742-4682-4-12). The latter model is not identical to Yule's per-genus founding process, and we make no novelty or priority assertion beyond the exact derivation here. Catalogue row had status open and no draft; PR search for yule1925 (all states) and default-branch search for cataclysm returned no matches. The question yule1925.2 (quality of a fitted two-parameter approximation) remains separate and is not claimed.

**Scope.** Claimed means the mathematical question is answered under its original assumptions. The normalized expected counts convention is Yule's, not expectation of the realized empirical ratio. The manuscript and Lean draft use identical definitions and proofs for six named real-function statements; the usual birth-process/PGF interpretation is given in prose, not as a formal probability-space construction. No human review or Lean compilation was performed. The Solution has no intentional sorry or extra axioms; this is a self-reviewed draft, not a kernel-verification receipt.

| Result | Lean declaration |
|---|---|
| Composition | geom_comp |
| Thinning | thin_geom |
| Survival | survival_geom |
| Thinning and growth | thin_grow |
| Positive normalizer | survivors_pos |
| Exact recovery law | recovery_formula |

## Files and reproduction

- [Draft paper (LaTeX)](docs/paper.tex)
- [Challenge](lean/palomar/YuleRecovery/Challenge.lean), [Solution](lean/palomar/YuleRecovery/Solution.lean)
- [Comparator](lean/palomar/YuleRecovery/comparator.json), [Palomar metadata](lean/palomar/YuleRecovery/formalization.yaml)
- [Exact arithmetic checks](checks/verify.py)

```sh
python3 checks/verify.py
cd docs && latexmk -pdf paper.tex && cd ..
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/YuleRecovery/comparator.json
```

The Lean project is pinned to the reference package's Mathlib version v4.37.0-rc1. Comparator replay requires its usual installation and sandbox. Commands are provided for future verification; only the exact arithmetic cohort checks were executed here.

Layout adapted from fischer2025-perfect.3-fixing-taxon-extremum. Submission source is staged under lean/; no Palomar submission has been made.
