# Claimed: reversible cubic differentiation of GradME

**Question:** `penn2023.6`, Penn et al., *Leaping through Tree Space* (2023),
[DOI 10.1093/gbe/evad213](https://doi.org/10.1093/gbe/evad213).

This directory supplies an explicit algorithm computing the GradME value and all nontrivial
row derivatives in **O(n³) scalar operations and O(n²) storage**, including zero weights and
deterministic simplex vertices. The reverse sweep recovers each previous matrix from its
successor, with no history of intermediate matrices.

**Status: Claimed.** The mathematics, exact implementation checks, and paper–Lean source
correspondence have been reviewed. The Lean draft is uncompiled: elaboration, kernel replay,
axiom-audit execution, Comparator, and NanoDa have not been run. The prepared Palomar archive
has not been submitted or accepted.

## What is new, and what was already answered

The authors' original code already uses `jax.value_and_grad`, as does the current Phylo2Vec
implementation. Classical reverse differentiation therefore already supplies cubic gradient
arithmetic complexity; this is explicitly credited, including in the proposed PR text.
Reversing invertible layers is also standard. The claimed improvement is the concrete
GradME inverse, its explicit full adjoint, uniform treatment of simplex boundaries, and
quadratic storage guarantee. Neither faster-than-cubic evaluation nor global tree
optimization is claimed. See [the source audit](docs/SOURCES.md) and
[the repository selection audit](docs/selection-audit.md).

For an old pair, the multiplier is `a = 1 − (w_i + w_j)/2`, which lies in `[1/2,1]` on every
stochastic row. Dividing the current pair by `a` reconstructs its old value. This permits
an in-place backward sweep using only the current state, current adjoint, and output array.
The full derivative is for the authors' recurrence extended polynomially off the row
simplices. It has the correct feasible and normalized-parameter derivatives; gradients of
the alternative unnormalized tree-mixture polynomial can differ by constants within rows.

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Executable evaluator](checks/reversible_gradme.py), exact forward-differential checks,
  and an independently written literal-tree enumeration checker.
- [Proof modules](lean/ReversibleGradME/Main.lean), with concrete forward and reverse
  recurrences, analytic derivatives, finite-sum adjoints, full reverse induction, and counts.
- [Paper–Lean map](docs/FORMAL_CORRESPONDENCE.md) and [verification record](docs/VERIFICATION.md).
- [Palomar instructions](SUBMISSION.md), independent Challenge/Solution, comparator
  configuration, v0.4 metadata, pinned dependency manifest, and `submission.zip`.

## Reproduce the executed checks

From this directory, using Python 3.12 or later:

```sh
python checks/verify.py
python checks/independent_graph_check.py
python lean/scripts/sync_palomar.py --check
python scripts/check_package.py
python scripts/package.py
```

The evaluator and mathematical checks use only the Python standard library. The metadata
check additionally uses PyYAML and jsonschema. These commands do not run Lean. The independent
graph check may take a few seconds because it enumerates 35,478 concrete trees.

The checked inputs include rooted and unrooted trees, signed asymmetric costs, mixed zero
rows, and one-hot vertices. The exact checks establish implementation agreement on their
finite test set; the arbitrary-size proof is the accompanying mathematical induction.
Floating-point support is provided, but numerical stability and GPU performance have not
been benchmarked. Rational arithmetic complexity here counts scalar operations, not bits.
