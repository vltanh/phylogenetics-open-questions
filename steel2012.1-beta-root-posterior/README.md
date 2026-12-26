# steel2012.1 — Exact root posteriors for beta-splitting trees

**Status: Partial.** This directory gives an exact conditional rooting algorithm for every finite parameter `beta > -2`. It does not settle general unconditional or asymptotic rooting accuracy. The Lean proofs are **source-reviewed, uncompiled drafts**; no kernel verification is claimed.

## Result

Given a labelled unrooted binary tree with `n` leaves and a fixed beta-splitting parameter, the implementation computes all `2n - 3` root-edge posterior probabilities in **O(n) exact arithmetic operations and O(n) space**. It returns every MAP edge and the best conditional probability of exact recovery. Sorting the posterior gives a smallest-cardinality set reaching any requested posterior coverage, in O(n log n) comparisons. Rational parameters use exact fractions; these operation counts do not bound integer bit complexity.

The proof derives the scoring recurrence from the actual labelled Gibbs split normalizer, telescopes the full tree likelihood, and propagates scores along literal root moves. With `b = beta + 2`,

```
psi[2] = b
psi[n+1] = (b+n-1) * psi[n] / (2*b+n-2+psi[n]).
```

The factors decrease above `beta = -3/2`, equal `1/2` at that value, and increase below it. The corresponding formal certificates prove optimality from supplied centroid component counts in the central regime, uniform posterior at PDA, and an explicit improving move from every internal-root configuration in the peripheral regime. The paper's numbered results use precisely the literal candidate traversal and component-size hypotheses of the Lean development. No all-maximizer graph converse or centroid-existence theorem is claimed as formalized.

## Question and literature status

[Steel (2012), Section 3, p. 347](https://doi.org/10.1016/j.ympev.2012.06.022) asks how accurately one can recover the exact or approximate original root edge under beta-splitting away from PDA. `question.json` records the catalogue row.

The Yule special case was already studied by Steel and McKenzie (2001). PDA root invariance and its uniqueness under sampling consistency are Steel's existing results. The Gibbs product representation (Proposition 4, equations (8)–(9)) and the normalizer recurrence (a specialization of equation (12)) are due to McCullagh, Pitman and Winkel (2008). These are credited, not claimed as new. A primary-literature and repository-history audit found no previous treatment of this exact general-parameter algorithm and certificate combination; this is a provisional novelty assessment. See [SOURCES.md](SOURCES.md).

## Contents

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): draft paper with exact formal scope.
- [checks/root_posterior.py](checks/root_posterior.py): standard-library exact evaluator.
- [checks/verify.py](checks/verify.py) and [checks/verification.json](checks/verification.json): independent likelihood comparison on every labelled unrooted binary tree through seven leaves, across six parameters.
- [lean/BetaRooting](lean/BetaRooting): literal definitions and source-reviewed proof drafts.
- [lean/palomar/BetaRooting](lean/palomar/BetaRooting): independent Challenge/Solution, Comparator configuration, axiom-audit commands, and v0.4 metadata.
- [VERIFICATION.md](VERIFICATION.md): verification results and limitations.
- [SUBMISSION.md](SUBMISSION.md): prepared submission package and pending external checks.

## Run the evaluator and checks

From this directory:

```sh
python checks/root_posterior.py --demo --beta=-1 --coverage=9/10
python checks/verify.py
python checks/sync_palomar.py --check
python checks/validate_metadata.py
python checks/package.py --check
```

For a user tree, provide JSON such as `{"edges": [["a","x"],["b","x"],["c","x"]]}` and run `python checks/root_posterior.py tree.json --beta=-7/4`. All vertex identifiers are treated as strings. Degree, connectivity and acyclicity are checked.

The independent checks passed **6,414 graph–parameter pairs, 68,778 root likelihood comparisons, and 474 normalizer comparisons through n = 80**. The proof source and generated Palomar files contain no admissions or custom axioms; the 30 Challenge holes are intentional. Source checks do not replace Lean elaboration or kernel checking.

## Remaining work

The original question remains Partial. Still open in this work are general unconditional/large-n accuracy, bounded-radius approximate-root regions, uncertainty in the parameter or observed topology, and separate handling of the comb and infinite-parameter endpoints. Compilation, executed axiom audit, Comparator/NanoDa checking, expert review, and external Palomar submission have not been performed.
