# Partial: a tail-rate literature audit and spectral-gap obstruction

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

All eight numbered statements in the paper have exactly matching Lean targets
(twelve declarations). The actual integral monotonicity argument, explicit
eventual bound, covariance matrix arithmetic, and probability-event obstruction
are proved in source. The pointwise Gaussian density rate and Mills bounds are
**cited external analytic inputs**, visible as the hypotheses of `TailInputs`.
They are not introduced as Lean axioms or disguised as formal conclusions.

The draft has been manually reviewed and checked against Mathlib source APIs.
**Lean has not been compiled.** Neither an axiom audit nor Comparator has run.
The proof development and Solution contain no proof holes or added axioms;
the twelve Challenge holes are intentional. Source review is not kernel
verification. Human mathematical review and a Lean build remain pending.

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

The independent checks use exact rational arithmetic: 15 positive-star
covariance examples, 105 characteristic determinants, 144 relative-error
compositions, and 27 gap witnesses. Static checks compare shared definitions
and all twelve source/Challenge/Solution signatures exactly.
These checks support the arithmetic and packaging; they are not substitutes
for the general proofs or the external analytic theorems.

For a later Lean/Palomar verification, from `lean/`:

```bash
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TailRate/comparator.json
```

The toolchain and Mathlib manifest are pinned to `v4.37.0-rc1`.
The Comparator invocation follows the reference layout and needs its usual
runtime dependencies. No submission has been made. A submission should use
`evans2012.2-tail-rate-audit/lean` as the project path, with the metadata and
Comparator configuration in `palomar/TailRate/`.

## Credits and license

OpenAI Codex generated the research audit, manuscript, proof drafts, and checks
at the user's request. No human authorship or endorsement is asserted.
Apache-2.0, as in the repository.
