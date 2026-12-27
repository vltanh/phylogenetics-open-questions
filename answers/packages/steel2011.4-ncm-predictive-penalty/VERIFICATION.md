# Verification

Run from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

The reference checks the compact-box corners in symmetric quartet
models, compares the affine optimism and paired scores, and evaluates
the replicated binary mismatch-count identity. The independent check
enumerates reset forests, checks equality of the mixed training
product law with a fixed interior law, and compares their predictive
risks using high-precision logarithms. It checks tiny positive
rational probabilities, zero fitted support, and large binomial
replicate counts.
[Independent results](checks/independent-results.json)

Run the pinned formal checks from `lean/`.

    lake build
    lake env lean scripts/Audit.lean

[Lean](lean/NCMAIC/Main.lean) verifies composition of symmetric edge kernels, the boundary
inequality given a separating-pair marginal bound, and the
infinite-risk step given a positive-probability zero-fit event. It also
verifies affine endpoint fitting, the strict quadratic optimism
and midpoint risk gap, equality of the training laws under the
two parameter priors, the absolute-error comparison, and the paired
score identities. The
manuscript derives the pair marginals from the tree, proves the
compact-box divergence and uniform minimax lower bound, and
gives the binomial correction and its asymptotic limit.
[Formalization scope](lean/palomar/NCMAIC/formalization.yaml)

Lean, NanoDa, and verified Con-Ron accept the
[Comparator targets](lean/palomar/NCMAIC/comparator.json) from the
extracted [source archive](submission.zip).
