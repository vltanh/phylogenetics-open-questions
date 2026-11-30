# Distinct-row lower bounds for directed perfect phylogeny

**Question:** `gusfield1991.1`, asked in 1991 in Dan Gusfield's
[*Efficient algorithms for inferring evolutionary trees*](https://doi.org/10.1002/net.3230210104),
Section 1.3: does the linear input-query lower bound survive when all objects
have different character vectors?

The answer is yes throughout the nontrivial parameter range. For every
`n ≥ 3` and `m ≥ n − 1`, an explicit compatible matrix with distinct rows has

**`m(n − 2) − 1` cells that every correct deterministic algorithm must inspect.**

The result also applies to positive certificates and to randomized algorithms
with a finite uniform seed space. With error at most `ε` on each promised
input, expected query cost on the same matrix is at least
`(1 − 2ε)[m(n − 2) − 1]`. In particular, the lower bounds are `nm/6` for
deterministic algorithms and `nm/18` for randomized error at most `1/3`.

The dimensional restriction is necessary. A compatible matrix with distinct
rows has `n ≤ m + 1`. For `n > m + 1` the promise problem has the constant
answer no; for `n ≤ 2` it has the constant answer yes. Thus this resolves the
entry-query question over the full parameter range, with the trivial regimes
separated explicitly. It does not determine the exact optimal number of
queries.

## What is proved

The input is a dense binary matrix, and each query reads one selected entry.
Algorithms may query adaptively. Rows are promised distinct; columns may
repeat. The lower bound does not assert a cost for sparse-list encodings or
for machine operations reading several bits at once.

The paper and Lean define compatibility by **laminar column supports**:
any two supports are nested or disjoint. The classical equivalence with
directed perfect phylogeny is cited from Gusfield and Jansson; that
graph-theoretic equivalence is not newly formalized. The question concerns
the directed model with the all-zero ancestor.

For randomization, Lean proves the exact integer inequality

`r × s ≤ total_queries + 2 × error_seeds × s`,

where `s = m(n − 2) − 1`, `r` is the number of seeds, and the error bound
holds on every distinct-row input. Dividing by positive `r` gives the
expectation statement in the paper. The formalized random model is a finite
uniform seed space, not an unspecified probability distribution.

## Proof

Take columns with supports `{0}`, `{0,1}`, …, `{0,…,n−2}` and fill additional
columns with copies of `{0}`. These columns are nested and distinguish every
row. A cell in row `i` and a column ending at `t` is critical when
`t ≥ 2` and `i < t`, or when `i > t + 1`.

Changing a critical cell produces three conflicting patterns with the
preceding or following prefix column. It preserves all row distinctions.
Each column contributes `n − 2` critical cells, except the unique column
ending at `1`, which contributes one fewer. Any correct algorithm must
distinguish the original matrix from each one-cell change. The randomized
extension couples both runs with the same seed and counts seed-cell pairs.

## Paper and theorem map

The complete draft is [docs/paper.pdf](docs/paper.pdf), with source
[docs/paper.tex](docs/paper.tex). Every numbered combinatorial statement has
a corresponding Lean result, and the proofs follow the same arguments.

| Paper | Lean declaration(s) |
| --- | --- |
| Theorem 1, certificate bound | `certificate_lower_bound` |
| Theorem 1, deterministic bound | `deterministic_lower_bound` |
| Theorem 1, randomized bound | `randomized_lower_bound`, `randomized_one_third_lower_bound` |
| Corollary 2, uniform constants | `criticalCells_sixth`, `deterministic_uniform_lower_bound`, `randomized_uniform_lower_bound` |
| Proposition 3, trivial regimes | `distinct_compatible_dimension`, `too_many_rows_incompatible`, `at_most_two_rows_compatible` |
| Lemma 4, hard matrix | `staircase_compatible`, `staircase_distinct` |
| Lemma 5, promise-preserving changes | `critical_flip_distinct`, `critical_flip_incompatible` |
| Lemma 6, number of changes | `criticalCells_count` |
| Lemma 7, adaptive deterministic queries | `sensitive_subset_certificate`, `sensitive_query_bound` |
| Lemma 8, randomized queries | `randomized_sensitive_bound` |

All declarations are in namespace `DistinctPhylogeny`. The public parameter
choices `n=k+3` and `m=k+2+e` range over every nontrivial pair of dimensions.
`staircase_hard_family` packages the compatibility, row promise, exact count,
and incompatible one-cell alternatives into one theorem.

## Prior work and novelty scope

Gusfield's original unrestricted adversary repeats many rows and explicitly
leaves the distinct-object question open. The 1995 algorithm of Agarwala,
Fernández-Baca and Slutzki improves sparse input handling; it does not
contradict an entry-query bound on dense matrices. Jansson's 2008 survey
presents the classical compatibility test and the unrestricted lower bound.
The manuscript records the literature checked. No later resolution of this
specific qualification was found in that audit; this is not a claim that
every possible publication has been excluded.

## Verification

Lean and Mathlib are pinned to `v4.37.0-rc1`. All seven proof modules,
the independent Challenge, and its Solution have been compiled successfully
with Lean. The 17 declarations in `scripts/Audit.lean` depend only on
`propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx`.
The copied-definition synchronization check also passes. Verification used
sequential direct compiler invocations, with `autoImplicit=false` and one
compiler worker; a fresh `lake build` is not claimed as a separate check.

To reproduce the source checks after installing the pinned toolchain:

```sh
cd lean
lake update
lake exe cache get
python3 scripts/verify.py
python3 scripts/compare_exports.py --report ../checks/comparator-report.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

`verify.py` compiles the modules in dependency order and checks the axiom
audit. `compare_exports.py` uses the bundled `leanexport` and Comparator's
documented export-input mode, with the sandbox retained and NanoDa enabled.
Source compilation and exported-proof comparison are separate checks; their
recorded outcomes are in [checks/verification.md](checks/verification.md).
Challenge/Solution export, statement comparison, and permitted-axiom checking
passed. Independent Lean-default and NanoDa replay was blocked before kernel
startup by a container restriction on Bubblewrap's network setup; the exact
JSON report is included. The sandbox was retained. This additional replay
check remains to be run in a compatible environment.

The only deliberate `sorry` placeholders are the eight independent Challenge
statements. The Solution imports the proved results without importing the
Challenge. The supplementary Python check verifies 96 parameter pairs and
7,912 critical changes; it is not used as a substitute for the uniform Lean
proofs. The five-page PDF has been compiled and visually checked.

## Palomar package

Use project path `gusfield1991.1-distinct-row-query-complexity/lean`.
The submission directory `lean/palomar/DistinctPhylogeny/` contains the
standalone Challenge, matching Solution, comparator configuration, and
`formalization.yaml`. Public definitions are copied verbatim from
`lean/DistinctPhylogeny/Defs.lean`; the synchronization script checks that
identity. The package is prepared for submission; no external submission or
author endorsement is implied.

## Credits and license

The-Anh Vu-Le directed the project. OpenAI Codex developed the argument,
formalization, checks, and draft. Kernel verification checks the formal
statements; no human review or original-author endorsement is claimed.
Apache-2.0, under the repository's [LICENSE](../../../../docs/LICENSE).
