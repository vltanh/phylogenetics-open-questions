# Reversible triple spectra under the multispecies coalescent

**Question:** [`smrt.2`](../../questions.tsv), DeGiorgio–Degnan (2010), analytic
site-pattern extensions beyond CFN. **Status:** a complete explicit
three-taxon reversible-model formula; partial scope relative to the full
question. Historical priority for equivalent formulas is not claimed.

The formula evaluates every spectral moment for any finite-state stationary
reversible generator, including JC, HKY and GTR. It allows different internal
and ancestral population sizes, arbitrary terminal mutation exposures, and
different scalar mutation rates by population. Finite tensor inversion gives
all site-pattern probabilities. It also handles finite rate categories,
including invariant sites.

The proof separates an early AB coalescence from the three possible first
coalescences above the species root. A finite-state detailed-balance identity
reduces each gene-tree moment to one exponential; the four genuine history
integrals then evaluate explicitly. A continuous Laplace window handles zero
and negative spectral differences. The evaluator uses its symmetric divided
difference to avoid growing intermediate exponentials.

## Read and run

- [Manuscript PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact proof outline](PROOF_OUTLINE.md) and [sources/attempt ledger](SOURCES_AND_ATTEMPTS.md).
- [Theorem correspondence](theorem-map.json).
- [Analytic evaluator](checks/evaluator.py), with a complete GTR example.
- [Independent verification](checks/verify.py) and [observed results](checks/results.json).
- [Palomar package](lean/palomar/ReversibleTriples/) and [submission archive](submission.zip).

```sh
python checks/evaluator.py --output example.json
python checks/verify.py
python lean/scripts/audit_source.py
python checks/build_submission.py
```

Python dependencies are pinned in `checks/requirements.txt`. The evaluator uses
NumPy and SciPy; its floating-point outputs are not interval-certified.
The independent reference integrates ordinary gene-tree likelihoods computed
with matrix exponentials and does not use the closed spectral formula.

## Results checked

All 190 patterns across CFN, JC, a GTR model with unequal populations and scalar
clocks, an exact three-state resonance, and a negative spectral difference agree
with independent genealogy quadrature to at most 1.53e-16 in the recorded run.
Additional checks cover zero/long internodes, no mutation, finite mixtures,
stationary marginals, cherry symmetry, inversion, and 3, 4, 5, 8 and 20 states.

The formal source has 22 proved-library theorem declarations and 15 Palomar
targets covering every numbered result of the paper. The Challenge's definitions
are copied verbatim; all Challenge/Solution/library signatures match. The only
intentional proof holes are the 15 independent Challenge statements.

**Formal status: source-reviewed, uncompiled draft.** No Lean kernel run,
executed axiom audit, Comparator, NanoDa, or external Palomar submission is
claimed. The prepared audit checks every project declaration against the three
standard axioms once run after compilation. The coordinating agent independently derived the formula, reviewed all four
Lean modules against the numbered results, and visually inspected all six PDF
pages; see [review record](checks/review-results.json). No independent human
review was performed.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ReversibleTriples/comparator.json
```

The project pins Lean/Mathlib `v4.37.0-rc1`, with the Mathlib commit pinned by
`lake-manifest.json`. Comparator/NanoDa require a supported runner.
From `docs/`, `latexmk -pdf paper.tex` rebuilds the manuscript.

## Formal boundary

Lean proves the finite transition-kernel contraction, the actual real history
integrals, and finite tensor inversion. Eigenfunction, detailed-balance, and
basis-completeness identities are explicit hypotheses. The finite-dimensional
spectral theorem and a stochastic-process construction of the MSC are standard
background, not re-formalized. Python is independently checked, not extracted
certified code. Formula availability does not by itself prove GTR SMRT-ML
consistency. General taxon counts and populations with different eigenbases
remain outside this package.

## Prior work and credits

The manuscript credits DeGiorgio–Degnan, Chifman–Kubatko, Richards–Kubatko,
SNAPP, Lohse–Harrison–Barton, and Tian–Kubatko. This is not presented as the first
general coalescent-likelihood method. The-Anh Vu-Le directed the work; OpenAI
Codex agents derived and independently compared the formulas and prepared the
proofs, evaluator, manuscript and submission files.

Apache-2.0, as in the repository license.
