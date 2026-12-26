# Missing-data Gelfand–Ghosh deviance

**Catalogue question: `lewis2014.2`. Overall status: Partial. Scoped mathematical results: Claimed.**

This directory studies the missing-data question in Lewis et al. (2014), *Posterior Predictive Bayesian Phylogenetic Model Selection*, Discussion p. 318, [DOI 10.1093/sysbio/syt068](https://doi.org/10.1093/sysbio/syt068).

## Results

- Exact expected-augmentation score and unique optimizing reference histogram for the original categorical deviance, including the pseudocount convention implemented in Phycas.
- Fractional completion is exact **if and only if the completed bin-count vector is deterministic** on the positive-probability support. Otherwise it omits a positive entropy correction.
- An explicit two-tip, positive-branch JC example reverses model ranking under both raw deviance and the inspected Phycas convention.
- An executable algorithm combines at most 16 ordinary pruning calls per DNA site with binwise count recursion. It preserves shared posterior-parameter dependence by mixing after the conditional recursion.
- A separately defined score matches replicated observation masks and is invariant under equality of observed posterior predictive laws. Completely missing strata contribute zero.

The broader question remains **Partial**: expected completion loss and observed-data loss assess different targets. Calibration, model-selection consistency, nonignorable missingness, and the best choice of target are unresolved here. The exact conditional reference algorithm is not a production-performance claim.

## Files

| Path | Purpose |
|---|---|
| `docs/paper.pdf`, `docs/paper.tex` | Seven-page research draft, statements, proofs, sources, boundaries |
| `RESEARCH.md` | Repository/literature audit and selection decisions |
| `VERIFICATION.md` | Paper–Lean–code alignment and precise verification status |
| `code/missing_gg.py` | Standard-library reference implementation and tree/evidence interface |
| `checks/verify.py`, `checks/results.json` | Independent enumeration and exact rational-log certificates |
| `lean/MissingGG/` | Proposed Lean proofs |
| `lean/palomar/MissingGG/` | Independent Challenge, Solution, metadata, comparator configuration |
| `palomar-submission.zip` | Reproducible submission bundle; not submitted or accepted |

## Reproduce

From this directory:

```bash
python code/missing_gg.py
python checks/verify.py
python lean/scripts/package.py --check
python lean/scripts/package.py --archive
```

The probability inputs are exact `fractions.Fraction` values; final logarithms use floating point. The counterexample also has independent exact rational logarithm bounds. Use `phylogenetic_score(weights, models, observations, masked=False, convention="raw")` for expected augmentation, or `masked=True` for the observed-mask criterion. A model is `(tree, root_prob)`, a tree is a tip name or `(left, Pleft, right, Pright)`, and observations are tip-to-state-bitmask dictionaries. DNA uses `A=1, C=2, G=4, T=8`; missing entries or `15` mean missing. Posterior weights must already condition on the whole observed alignment.

```python
from fractions import Fraction as F
from missing_gg import equal_input, phylogenetic_score

P = equal_input(4, F(3, 5))
models = [(('a', P, 'b', P), [F(1, 4)] * 4)]
score = phylogenetic_score([F(1)], models, [{'a': 1}], convention='phycas')
print(score['score'])  # approximately 2.5361777558
```

Put `code/` on `PYTHONPATH` for the example import. The lower-level interface accepts site-specific categorical probability tables. The high-level tree wrapper uses one set of tree transition matrices per draw; it streams draws and supports arbitrary known/missing masks. It accepts general ambiguity sets for augmentation, while masked scoring requires known states or wholly missing cells.

## Verification status

**Lean has not been compiled or kernel checked.** The user requested an uncompiled draft. Sources were reviewed against the pinned Mathlib API, definitions/statements are synchronized, and proof files contain no admissions or custom axioms. Only the independent Challenge has intentional holes. Comparator, Nanoda, and Palomar acceptance have not been run. The package is prepared for submission; it is not a certification claim.

Independent checks pass for 1,944 tree-state enumeration comparisons, 1,101 count distributions, 270 direct expected-loss comparisons, 8 interface cases, and 26 rational log arguments. See `VERIFICATION.md` for what those checks do and do not establish.

The general GG framework, incomplete-data invariance warning, and earlier pattern-class algorithms are credited in the paper and audit. This package does not claim those antecedents as new results.
