# A sharp four-leaf obstruction to all-alphabet Fitch dominance

**Catalogue question:** `yang2011.1`  
**Question status: Partial.**  
**Finite equal-edge four-leaf characterization: Claimed.**  
**Lean status:** source-reviewed, uncompiled proof draft.

For the complete rooted binary tree with four leaves, with the same symmetric
`r`-state channel on every edge, let `x` be edge retention and use uniform root
tie breaking. The exact accuracy gap between ordinary Fitch and one leaf is

```
AA_r(x) − L_r(x) = (r−1) x² (1−x) H_r(x) / (3r³)
H_r(x) = −2(r−2)²x³ + 6(r−1)(r−2)x² − r(r−5)x + 5r−4.
```

An interior counterexample exists **if and only if `r ≥ 123`**. For every such
alphabet, the common retention `x=1/12` is a witness. For alphabets 2 through 122,
Fitch strictly outperforms each single leaf whenever `0<x<1`. At 123 states:

- Single-leaf accuracy: `133/8856`.
- Fitch accuracy: `62585921305/4167389316096`.
- Exact deficit: `210023/4167389316096`.

The fixed-retention deficit approaches `407/4478976`, with an explicit error
at most `50743/(4478976r)`. No approximate root finder is used in the proof.

## Scope and originality

The source paper focuses on large complete trees. This result obstructs a
universal **finite-height** comparison; it does not settle the fixed-alphabet,
fixed-channel infinite-height interpretation or the separate unambiguous
accuracy crossover conjecture. The sharp 123 cutoff is for **height two only**.

The known [twenty-state ultrametric counterexample by Kaiwen Jin](https://clopen.solutions/submissions/aim-paper-main-43/v1/)
uses a three-leaf tree. Existing repository work in
`herbst2019.2-fitch-ancestral-reconstruction` treats broader ultrametric/general
comparisons. Those results are credited and are not claimed again here.

See [selection audit](docs/selection-audit.md), [source audit](docs/source-audit.md),
[research record](RESEARCH_RECORD.md), and [coverage](COVERAGE.md).

## Files

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean project](lean/): literal Fitch sets, canonical Markov histories,
  exact histogram computation, polynomial formula, and sharp threshold proof.
- [Independent Palomar Challenge/Solution](lean/palomar/EqualEdgeFitch/),
  Comparator configuration and official v0.4 metadata.
- [Exact checks](checks/verify.py) and
  [independent child-state audit](checks/independent_review.py).
- [Submission instructions](SUBMISSION.md) and deterministic archive in
  [submission/](submission/).

## Reproduce the performed checks

From this directory, with Python 3, SymPy, PyYAML, and jsonschema available:

```bash
python checks/verify.py
python checks/independent_review.py
python lean/scripts/sync_palomar.py --check
python checks/check_sources.py
python checks/build_package.py
```

The exact checks cover all 877 canonical histories, 98 histogram cells, 67,170
labelled histories for the colour-multiplicity bridge, 78 rational probability
cases, and 42 independently computed child-state cases. The normalization,
sharp-cutoff certificates, and large-alphabet deficit identity are also checked
symbolically. These finite checks supplement the universal algebraic proofs.

Lean and Mathlib are pinned to `v4.37.0-rc1`. To perform the checks not run here:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
# Run Comparator/NanoDa against palomar/EqualEdgeFitch/comparator.json.
```

No Lean compilation, kernel replay, executed axiom audit, Comparator, NanoDa,
Palomar submission, acceptance, or human peer review is claimed. The exact
canonical-history model is formalized; the elementary equivalence with a
conventional labelled probability space is explained in the paper and checked
on small alphabets, rather than mechanized as a separate probability-space
isomorphism.
