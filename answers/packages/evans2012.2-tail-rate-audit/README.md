# Partial: a tail-rate literature audit and spectral-gap obstruction

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The tail theorem transfers a supplied density estimate. The positive star construction verifies a physical family, and no_uniform_half_error chooses the gap separately at each evaluation point. The relative estimate concerns fixed spectra satisfying the density input and a simple leading eigenvalue. Near collision of leading values, the prefactor can invalidate any uniform decaying relative guarantee.

**Question:** `evans2012.2`, Phylogenetic metagenomics, Evans and Matsen (2012),
Section 3.1, p. 580. What is the convergence rate in the largest-eigenvalue
asymptotic for the finite weighted chi-squared Gaussian functional?

**Literature finding:** Jaschke, Klüppelberg and Lindner (2004), Theorem 3.1,
already supplies a relative density error `O(x^(-1/2))`. After matching its
parameters and integrating, it gives the same relative survival error for
every fixed finite spectrum with a simple largest eigenvalue. This is an
answer from earlier literature, **not a new convergence-rate discovery**.

**Additional result:** the leading approximation has no uniform relative-error
cutoff across such spectra. A positive three-tip star realizes the spectrum
`λ, λ(1−ε), 0`; at each threshold, taking `ε` sufficiently small makes the
leading expression arbitrarily larger than the actual tail probability.
Spectral-gap control cannot simply be omitted.

## Deliverables

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), and
  [prior-work audit](docs/SOURCE_AUDIT.md).
- [Lean definitions](lean/TailRate/Defs.lean),
  [integration and rate proofs](lean/TailRate/Transfer.lean), and
  [normalization, star, and gap proofs](lean/TailRate/Gap.lean).
- [Exact statement map](checks/theorems.json),
  [Palomar Challenge](lean/palomar/TailRate/Challenge.lean),
  [Solution](lean/palomar/TailRate/Solution.lean),
  [metadata](lean/palomar/TailRate/formalization.yaml),
  [Comparator configuration](lean/palomar/TailRate/comparator.json), and
  [submission archive](palomar-package.zip).

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

## What is and is not formalized

The formal targets correspond to the numbered statements in the paper. The actual integral monotonicity argument, explicit
eventual bound, covariance matrix arithmetic, and probability-event obstruction
are proved in source. The pointwise Gaussian density rate and Mills bounds are
**cited external analytic inputs**, visible as the hypotheses of `TailInputs`.
They are not introduced as Lean axioms or disguised as formal conclusions.

The Challenge contains the statements to be proved by the Solution.

The word **Partial** applies to the broader practical objective: this package
does not obtain sharp central rates, numeric spectrum-dependent constants,
validated tail software, an infinite-rank theorem, or error bounds for replacing
the permutation distribution by its Gaussian approximation. The finite-spectrum
existence of a rate is supplied by the literature. No novelty priority is claimed
for the elementary spectral-gap observation.

## Reproduce

From this directory:

```bash
python3 checks/verify.py
python3 checks/validate_metadata.py
python3 checks/package.py
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The independent checks use exact rational arithmetic for positive-star covariance examples, characteristic determinants, relative-error composition and gap witnesses. Static checks compare the definitions and theorem signatures.

Run the following in `lean/`.

```bash
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TailRate/comparator.json
```

The toolchain and Mathlib manifest are pinned to `v4.37.0-rc1`.
The Comparator invocation follows the reference layout and needs its usual
runtime dependencies. A submission should use
`evans2012.2-tail-rate-audit/lean` as the project path, with the metadata and
Comparator configuration in `palomar/TailRate/`.

## Credits and license

Apache-2.0, as in the repository.
