# Shape calibration of deep-coalescence scoring

Question [`than2013.4`](https://doi.org/10.1109/TCBB.2012.133), posed by Than and Rosenberg
in 2013, asks whether normalizing each gene tree's deep-coalescence cost by its maximum
possible cost improves the estimator's statistical behavior.

This directory gives an exact quartet answer and a constructive correction. The model is
the multispecies coalescent (MSC), with four sampled species, one lineage per species,
positive internal branches, and correctly observed rooted gene topologies.

## Results

1. **Gene-shape weights alone cannot restore consistency.** Every positive weighting
   of caterpillar and balanced gene trees fails on the same positive-length species tree.
   The two internal lengths can both be `log(10/9)` coalescent units.
2. **The proposed diameter normalization strictly enlarges the quartet strict anomaly zone.**
   At both internal lengths `log(5/4)`, ordinary MDC uniquely favors the true caterpillar,
   while gene-diameter-normalized MDC uniquely favors an incorrect balanced tree.
3. **A two-sided correction recovers every rooted quartet at the population level.**
   Give caterpillar and balanced gene trees integer factors `2` and `3`, respectively;
   give caterpillar and balanced candidate species trees factors `4` and `5`, respectively.
   Multiply both factors by the extra-lineage
   reconciliation cost. The true species topology uniquely minimizes expected loss
   for both quartet shapes and every pair of positive internal branch lengths.
4. **The correction is unique within the multiplicative shape-weight class.**
   True-tree optimality for both species shapes at all positive branch lengths forces
   precisely those ratios. Equivalently, the corrected loss is proportional to
   `dc(G,S) / (geneDiameter(G) × uniformMeanCost(S))`.
5. **The statistical conclusion uses the explicit finite MSC law.** For pairwise
   independent, identically distributed gene topologies, corrected empirical minimization
   eventually recovers the true quartet almost surely. Gene-only weighting eventually
   favors the wrong balanced rival at the universal counterexample.

These statements do not claim consistency of a direct corrected MDC objective on five
or more taxa, or robustness to gene-tree estimation error or reticulation.

## Exact phase boundary

For the true species tree `(((A,B),C),D)`, let `X = exp(-x)` and `Y = exp(-y)` be survival
probabilities on the `AB` and `ABC` branches. Give caterpillar gene trees weight `a > 0`
and balanced gene trees weight `b > 0`. Only the true tree and `((A,B),(C,D))` can minimize.
Their expected-score difference is

\[
\frac{a(5XY^3+6XY+12Y-18)+b(-XY^3-3XY+6Y)}{18}.
\]

A negative difference selects the true caterpillar; a positive difference selects the
balanced tree. Zero gives exactly these two minimizers. This is proved against all 15
rooted quartet candidates, using factored positive differences within each shape.

A strict anomaly means that an incorrect candidate has a strictly smaller expected score
than the true tree. Ordinary MDC has a strict anomaly exactly where
`4XY³ + 3XY + 18Y − 18 > 0`; gene-diameter normalization has one exactly where
`7XY³ + 3XY + 42Y − 36 > 0`. The second region strictly contains the first.

## Files and model boundary

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex): draft paper,
  motivation, related work, hand proofs, and theorem-to-code mapping.
- [`lean/NormalizedMDC/Defs.lean`](lean/NormalizedMDC/Defs.lean): binary trees, recursive
  extra-lineage cost, all 15 rooted quartet representatives, and the exact finite MSC event law.
- [`lean/NormalizedMDC/CriterionDefs.lean`](lean/NormalizedMDC/CriterionDefs.lean): shared,
  theorem-free definitions of the corrected loss, balanced event law, probability vectors,
  and empirical criteria.
- [`lean/NormalizedMDC/Main.lean`](lean/NormalizedMDC/Main.lean): full weighted phase
  characterization, universal obstruction, and strict enlargement under normalization.
- [`lean/NormalizedMDC/Correction.lean`](lean/NormalizedMDC/Correction.lean): corrected
  loss and the exact positive gaps for both species-tree shapes.
- [`lean/NormalizedMDC/Kernel.lean`](lean/NormalizedMDC/Kernel.lean): mass and
  nonnegativity of the finite branch-event probabilities.
- [`lean/NormalizedMDC/Uniqueness.lean`](lean/NormalizedMDC/Uniqueness.lean): complete
  characterization of the multiplicatively separable shape weights.
- [`lean/NormalizedMDC/FiniteLaw.lean`](lean/NormalizedMDC/FiniteLaw.lean) and
  [`lean/NormalizedMDC/Statistical.lean`](lean/NormalizedMDC/Statistical.lean): explicit
  categorical laws, expectation identities, and the almost-sure empirical conclusions.
- [`lean/NormalizedMDC/Interpretation.lean`](lean/NormalizedMDC/Interpretation.lean): the
  exact expression as gene-diameter and candidate-mean normalization.
- [`lean/NormalizedMDC/Relabeling.lean`](lean/NormalizedMDC/Relabeling.lean): invariance
  of recursive costs, corrected losses, sample sums, and expectations under injective
  taxon relabeling.
- [`checks/verify.py`](checks/verify.py): independent exact rational enumeration of trees,
  coalescent pair choices, costs, witnesses, and the executable integer quartet estimator
  `infer_counts`.
- [`checks/explore_five_taxa.py`](checks/explore_five_taxa.py) and
  [`docs/five-taxon-obstruction.md`](docs/five-taxon-obstruction.md): an exact rational
  counterexample to the direct five-taxon extension, preserved as an exploratory result
  whose Lean proof remains open.
- [`lean/palomar/NormalizedMDC/`](lean/palomar/NormalizedMDC/): independent Challenge,
  matching Solution, comparator configuration, and submission metadata.

The MSC is represented by its standard finite merging-event probabilities. The code
computes scores from merging events and recursive tree costs; it does not assume the
expected-score formula. The formal topology type contains the fifteen canonical rooted
quartet representatives. This is not a formalization of arbitrary continuous-time
population genealogies or a larger-taxon assembly pipeline.

## Reproduce

Lean and Mathlib are pinned at `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/NormalizedMDC/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Palomar project path is `than2013.4-normalized-mdc/lean`. The only intended `sorry`
declarations are the theorem holes of the independent Challenge. The Solution imports the
proved library and restates exactly those theorem signatures. Both use the same canonical
definitions. The synchronization script checks the eleven target signatures and ensures
that the Challenge's local dependencies contain definitions without theorem proofs,
custom axioms, or proof holes.

The [ILS proofs workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/.github/workflows/ils-proofs.yml) requires the full
Lean build, standard-axiom audit, definition fidelity, and independent exact
checks. It also compares all eleven Palomar statements and checks their proofs
with Lean and NanoDa in a sandbox. Project modules are rebuilt from source;
pinned dependency build caches are trusted and reused. Comparator JSON reports
are retained as CI artifacts. Current results are recorded in the PR and CI.

## Interpretation and remaining work

The 2013 proposal changes gene-shape weights. The impossibility result covers every
positive relabeling-invariant choice of such weights on quartets, and therefore rules out
universal consistency by that mechanism. Correcting candidate-species shape as well
changes the outcome: it removes every rooted-quartet population anomaly under the stated
MSC model.

The direct five-taxon extension already fails in the accompanying exact computation;
its finite coalescent law and normalization checks still require a Lean certificate.
Finite-sequence effects, larger-taxon inference using quartet restrictions, and empirical
accuracy against existing consistent inference methods remain separate questions. No
human review or original-author endorsement has been recorded. The-Anh Vu-Le directed
the work; OpenAI ChatGPT agents developed the derivations, code, and draft.

## License

Apache-2.0, as in the repository.
