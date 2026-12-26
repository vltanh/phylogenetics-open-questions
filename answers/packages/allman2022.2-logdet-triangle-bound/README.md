# Replicated-sample bounds for phylogenetic logDet triples

**Catalogue target:** `allman2022.2`; also relevant to `allman2022.1`.

**Status: partial progress.** The finite-law theorem, including its matrix, determinant, and logDet consequences, is verified in Lean. Applying it to the original network multispecies coalescent (NMSC) requires a sampling-consistency and leaf-replication bridge explained in the paper but **not formalized here**. This directory does not claim a complete formal resolution of the source question.

## Result

Let `A` be the sister–sister site-pattern matrix, `B` the sister–outgroup matrix, and `D = diag(p)` the common marginal matrix with every `pᵢ > 0`. Suppose that for every positive integer `n` there is an actual probability law for `n` sisters and one outgroup with these same pairwise matrices. Then

\[
A-BD^{-1}B^{\mathsf T}\succeq0,
\qquad
(\det B)^2\leq\det A\det D.
\]

The determinant conclusion assumes `det B ≠ 0`. If `det B > 0`, the sister determinant is positive and

\[
d_{LD}(a,b)\leq2d_{LD}(a,c).
\]

Consequently, when the total distance is positive, the sister coordinate of the normalized triple `(dAB, dAC, dAC)` is at most **1/2**. This is the boundary relevant to the dashed extension in Figure 13 of [Allman, Baños and Rhodes (2022)](https://doi.org/10.1007/s00285-022-01734-2).

The formal hypothesis consists of nonnegative, normalized weights on the finite set `(Fin n → states) × states`, with explicit pairwise moment identities. The proof derives the positive semidefinite inequality from expectations of squared sums. It does not assume a determinant inequality, conditional independence, a latent-variable representation, or an infinite probability space.

The stronger matrix statement provides exact rejection certificates: every principal minor of the Schur residual must be nonnegative. For DNA, there are only 15 nonempty principal minors. The accompanying exact rational screen can reject examples that satisfy the weaker determinant bound.

## Scope of the original question

The source already proves that every normalized sister coordinate in `(0, 1/2)` is attainable by a network with a `3₂`-cycle (Proposition 9). Thus some `3₂`-cycles were already detectable. The question left by its Figure 13 concerns values beyond `1/2`.

The paper describes an auxiliary experiment that replaces the sister cherry by arbitrarily many identically attached lineages. Pair-merger rates, hybrid routing, lineage-independent mutation rates, and stationary root distributions suggest the required sampling consistency. The structured coalescent process and its restriction law are outside the Lean definitions in this package. Establishing that bridge mechanically remains the principal unfinished step. The endpoint `1/2` under the source's strictly positive biological parameters and a calibrated finite-sample topology test also remain unclassified here.

## Files

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex): every numbered statement follows the verified finite-law definitions and proof.
- `lean/LogDetBound/Defs.lean`, `LogDefs.lean`: shared theorem-free definitions.
- `lean/LogDetBound/Moments.lean`: exact second moment and the Archimedean argument.
- `lean/LogDetBound/MatrixBound.lean`: symmetry, block positivity, Schur inequality, principal minors, determinant bound.
- `lean/LogDetBound/Main.lean`: positive determinants, logDet, normalized bound, obstruction.
- `lean/palomar/LogDetBound/`: independent Challenge, Solution, comparator configuration, submission metadata.
- `lean/scripts/Audit.lean`: axiom audit; `sync_challenge_defs.py --check`: checks theorem-free definition closure and all ten exact theorem statements.
- `checks/screen.py`: standard-library exact rational compatibility screen.
- `checks/verify.py`: exact finite-law regressions and numerical NMSC/GTR-mixture checks.
- [Source audit and deferred targets](docs/source-audit.md).

## Verification

Pinned to **Lean 4.37.0-rc1 / Mathlib v4.37.0-rc1**. From `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config=palomar/LogDetBound/comparator.json
```

The library and Solution contain no `sorry` and no added axioms. Challenge has ten intentional holes. The axiom audit permits only the standard `propext`, `Classical.choice`, and `Quot.sound`. Native compilation and the text alignment check are recorded separately from the sandboxed comparator; comparator status is reported by the enclosing PR's clean CI.

## Run the exact screen

Python 3.10+ is sufficient for the screen. Rational or decimal inputs should be quoted strings so their intended value is exact:

```sh
python3 checks/screen.py checks/example-rejected.json
python3 checks/screen.py checks/example-boundary.json
```

The first example returns the negative principal minor `-3/80`, an exact certificate against replicability. The second passes the necessary conditions with determinant margin zero. Passing is not a sufficient realizability test. These are population-pattern compatibility checks; the program does not calculate a finite-sample p-value.

For the independent regression suite:

```sh
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
```

The suite enumerates five genuine replicated binary laws, checks the second-moment identity with exact fractions, demonstrates why two-sister exchangeability alone is insufficient, exercises three exact screen cases, and checks 120 temporal one-triangle networks with mixtures of three distinct GTR classes. A finite positive-parameter example has normalized sister coordinate approximately `0.4999708546`. The Python code is an unverified reference implementation and provides no substitute for the remaining NMSC model bridge.

## Provenance

Prepared with OpenAI Codex / GPT-6 Astra Pro. No original author endorsement or external mathematical review is claimed. The finite-law theorems use standard probability and matrix arguments; the new research application is their connection to the source's logDet boundary, with the formal scope stated above.
