# Verification

Run from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

The reference check compares pruning with exhaustive vertex assignments,
and evaluates the published independent pairwise formulas on ordered
words. It checks root-length coefficients for varying insertion origins,
compares exact and truncated erasure with latent paths, and computes
anchored and erased two-column ranks over rational numbers.
[Reference results](checks/results.json)

The independent replay derives scalar first-passage probabilities for
the persistent one-edge model. It compares both exact closure and
truncation at the endpoints of the deletion range as well as at
interior values, including a high-persistence case. It checks the
all-hidden model, zero mass for a word with an all-gap column, and
rejection of a negative truncation cap.
[Independent results](checks/independent-results.json)

Run the pinned formal checks from `lean/`.

    lake build
    lake env lean scripts/Audit.lean

Lean verifies row normalization and positivity of termination for
the tensor law given stochastic emissions, mask stationarity and
adjacent deletion dependence, the conditional root coin, and the
anchored dimension lower bound. The anchored proof builds the
coordinatewise inverse and derives the dimension obstruction from
the rank of the two-column law. The manuscript covers tree emission
pruning, the geometric root-length distribution, erasure,
normalization on visible words, the truncation error, and the
erased dimension lower bound.
[Formalization scope](lean/palomar/IndelColumns/formalization.yaml)

Lean, NanoDa, and verified Con-Ron accept the
[Comparator targets](lean/palomar/IndelColumns/comparator.json) from
the extracted [source archive](palomar-source.zip). The axiom audit
covers the [model](lean/IndelColumns/Model.lean),
[verified proofs](lean/IndelColumns/Verified.lean), and
[Solution](lean/palomar/IndelColumns/Solution.lean).
