# Simultaneous RNA folding with a common branching pattern and unrestricted alignment

For fixed $r\ge2$ RNA sequences of length at most $n$, an exact dynamic program minimizes the sum of fold energies and alignment cost in $O(n^{3r})$ operations and $O(n^{2r})$ table space. The folds share Sankoff’s ordered branching pattern. All sequence alignments are allowed, including those that separate corresponding external and multiloop-accessible pairs.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/sankoff1985.1.json) · [Supplied folds](../sankoff1985.1-accessible-external-pairs/README.md)

## Why the folds stay coupled

Every alignment of the input sequences is feasible for every equivalent tuple of folds. The optimal column score can therefore be computed separately. The folds still have to agree on their ordered branching pattern, which can force some rows away from their individual optima.

## Verification

[Definitions](lean/FreeEndpoints/Defs.lean) model noncrossing arcs, the ranks of their marked endpoints and ordered columns. The [auxiliary forest proof](lean/FreeEndpoints/Forest.lean) and the enumeration routines in [check.py](check.py) adapt the [endpoint-constrained package](../sankoff1985.2-relaxed-loop-alignments/README.md). The zero-score auxiliary alignment certifies feasibility. Only the ordinary sequence alignment contributes to the edit cost. [Factored tables](lean/FreeEndpoints/Data.lean) permit faster evaluation.

`free_optimum` gives an attained minimum. `groups_fast` and `folds_fast` give the recurrence identities. The proof of the resource bounds in the paper counts candidate evaluations and storage under a table lookup model. Lean checks the exponent inequalities. The ancestral label result assumes the supplied column scores are minima over assignments extending the observed labels.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/FreeEndpoints/Solution.lean). The independent [Challenge](lean/palomar/FreeEndpoints/Challenge.lean) imports the definitions and contains statement placeholders.

Run `python3 -B check.py` with Python 3.10 or later for independent checks. The [script](check.py) compares the factored recurrence with direct enumeration of noncrossing matchings and independent prefix alignment. It checks the numerical example with and without mandatory endpoint matches.

## Proof map

| Declaration in `FreeEndpointsChallenge` | Manuscript or source |
|---|---|
| `tables_exact` | Sections 2 and 3, auxiliary alignment and common forest |
| `reconstruct_ancestral_columns` | Section 2, ancestral assignments |
| `schedule` | Lemma 2, ordered endpoint schedule |
| `auxiliary` | Lemma 2, ordered endpoint schedule |
| `quiet` | Section 2, decomposition with zero auxiliary column costs |
| `muted_value` | Section 2, decomposition with zero auxiliary column costs |
| `free_optimum` | Theorem 1, existence and attained optimum |
| `contraction` | Section 4, contraction over distinct rows |
| `groups_fast` | Section 4, optimized recurrences |
| `folds_fast` | Section 4, optimized recurrences |
| `external_example` | Section 5, arc removal examples |
| `multiloop_example` | Section 5, arc removal examples |
| `resource_exponents` | Section 4, resource exponents |
