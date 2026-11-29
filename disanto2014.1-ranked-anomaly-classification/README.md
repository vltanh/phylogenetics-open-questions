# An ancestral-cut test for ranked gene-tree anomalies

Question **disanto2014.1** asks which *ranked* species-tree topologies admit anomalous ranked gene trees (ARGTs) for some positive branch lengths. This directory proposes a complete hand classification, a quadratic classifier with explicit witnesses, and precise uncompiled Lean certificates supporting the argument.

## Result

Cut the ranked species tree after its first `e` speciation mergers. Read the matching first `e` gene mergers. If an event occurs in a current population with `c` remaining lineages, record `c−1` and decrement that population's lineage count.

- **Some cut word increases at adjacent positions:** exchanging those two incomparable ranks gives an ARGT for explicit positive finite intervals. The entire unranked labeled topology is preserved.
- **Every cut word is nonincreasing:** the matching ranked gene tree is uniquely most probable for every positive interval vector. Its probability exceeds every rival by at least `∏(1−exp(−τₑ))`.

The test takes `O(n²)` node/count operations and `O(n)` working storage. Witness survival parameters are positive rational numbers of polynomial bit length. The model has one sampled lineage per species, a common coalescent clock, and pair-merger rate one.

The full tree/process proof is in [EXTENSIONS.md](EXTENSIONS.md). The [paper](docs/paper.pdf) ([source](docs/paper.tex)) makes the stronger hand result prominent but keeps all six numbered theorem statements within the exact Lean scope. Specialist review of the new classification and publication priority remains outstanding.

## First case beyond the earlier test

For taxa `a,b,c,d,e,f`, give singleton masks `1,2,4,8,16,32`. The species ranking

```text
3,12,28,35,63 = ab, cd, cde, abf, abcdef
```

passes **every sibling-only maximally-probable-node test** used in the 2012/2014 analysis. Its third ancestral cut nevertheless has populations `ab,cde,f` and word `(1,2,1)`.

Swapping the first two ranks gives the rival `12,3,28,35,63`. At survival parameters

```text
(999/1000, 999/1000, 1/100, 999/1000)
```

its advantage is exactly

```text
106899598332035967659770327667 / 8000000000000000000000000000000
```

or approximately `0.01336244979`. The uniform constructive recipe instead returns short-interval survival `51839/51840`, long-interval survival `1/5159780352`, and a guaranteed advantage of at least `1/144`.

This is a structural extension of the earlier NMP-subtree criterion. The 2019 theorem that *some* globally most probable ranked gene tree has the species tree's unranked topology is prior work and is not claimed here.

## Use the classifier

From this directory:

```bash
python3 checks/classify.py --taxa 6 --mergers 3,12,28,35,63 --all-cuts
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The CLI validates binary merger masks and returns a JSON classification. On failure it includes the first bad cut, adjacent rank exchange, exact boundary probabilities, a positive rational survival vector, and a guaranteed probability gap. `--all-cuts` includes the cuts examined up to the first obstruction.

The witness formula has no small-order singularity: an increasing pair requires two distinct populations with at least two and three leaves, so a bad cut forces `n≥5`.

## What the Lean draft proves

[Defs.lean](lean/CutAnomaly/Defs.lean) contains genuine finite populations, ranked histories, cut words, and the exact rational exponential-transition recurrence. [Main.lean](lean/CutAnomaly/Main.lean) supplies 16 complete theorem proof drafts:

| Paper | Formal content |
|---|---|
| Theorem 1 | Fractional largest-token selection, sorted-prefix bound, arbitrary distinct-token selection |
| Theorem 2 | Population and forest pair-rate telescoping; derived prefix-hazard bound |
| Theorem 3 | Exponential density domination, lower-integral comparison, additive exclusive-region gap |
| Theorem 4 | Exact strict adjacent-exchange formula |
| Theorem 5 | Short logarithmic length bound, exact long-tail budget, finite perturbation margin |
| Theorem 6 | Literal six-taxon valid rankings and cut obstruction, exact rational likelihoods, constructive-vector margin |

The all-`n` tree-to-token encoding, event-time domain inclusion, continuous-time density interpretation, probability of the exclusive region, finite/boundary process coupling, and classifier correctness are hand proofs in `EXTENSIONS.md`. They are **not assumed as custom Lean axioms** and are not represented as completed formal theorems.

The proof scripts and statement correspondence have been reviewed as source. **Lean has not been compiled or run.** Therefore no elaboration, kernel verification, executed axiom audit, Comparator, or NanoDa result is claimed. Implementation files and Solution have no `sorry`, `admit`, custom axioms, or native evaluation. Intentional placeholders occur only in the independent Challenge specification.

## Independent checks

The checker uses direct lineage-partition counts independently of the classifier's ancestor-pointer implementation. It also reuses the exact polynomial transition recurrence from the earlier `degnan2015.2-ranked-wicked-forests` package, with attribution, as a standalone implementation.

All checks pass:

- 49 distinct ranked-shape boundary and finite-positive witnesses through seven taxa.
- 749 feasible population-count-vector comparisons against the sorted-prefix rate bound.
- Exact normalization of all 2,700 six-taxon ranked probabilities at the convenient witness.
- Exact six-taxon likelihoods and the uniform recipe's `1/144` lower gap.

| Taxa | Labeled ranked trees | Admit an ARGT | Admitting trees with no NMP subtree |
|---:|---:|---:|---:|
| 2 | 1 | 0 | 0 |
| 3 | 3 | 0 | 0 |
| 4 | 18 | 0 | 0 |
| 5 | 180 | 30 | 0 |
| 6 | 2,700 | 1,080 | 180 |
| 7 | 56,700 | 35,910 | 5,670 |

These enumerations check the general argument; they do not replace it. Reproducible output is in [checks/results.json](checks/results.json).

## Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `lean/palomar/CutAnomaly/Challenge.lean`: independent Mathlib-only specification.
- `lean/palomar/CutAnomaly/Solution.lean`: identical definitions/statements, proved from Main.
- `lean/palomar/CutAnomaly/comparator.json`: all 16 targets; standard axioms only.
- `lean/palomar/CutAnomaly/formalization.yaml`: v0.4 metadata and explicit scope map.
- `lean/scripts/sync_challenge_defs.py`: exact definition/statement synchronization and hole scan.
- `lean/scripts/Audit.lean`: future axiom audit for every target.
- Pinned Lean/Mathlib `v4.37.0-rc1`, with a Lake manifest.

The package is prepared for later compilation and submission review. It has not been submitted. To continue formalization, first run the source drafts in the pinned environment, then formalize the explicit tree and stochastic bridges described above.

## Sources

1. Degnan, Rosenberg and Stadler (2012), *A characterization of the set of species trees that produce anomalous ranked gene trees*, [DOI](https://doi.org/10.1109/TCBB.2012.110).
2. Disanto and Rosenberg (2014), *On the number of ranked species trees producing anomalous ranked gene trees*, [DOI](https://doi.org/10.1109/TCBB.2014.2343977). Original question.
3. Disanto, Miglionico and Narduzzi (2019), *On the unranked topology of maximally probable ranked gene tree topologies*, [DOI](https://doi.org/10.1007/s00285-019-01392-x).
4. Degnan, Rosenberg and Stadler (2012), *The probability distribution of ranked gene trees on a species tree*, [DOI](https://doi.org/10.1016/j.mbs.2011.10.006).
