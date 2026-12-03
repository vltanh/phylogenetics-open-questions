# Certified branch-length starts from unequal-rate reversible distances

This package answers the fixed-topology initialization in `waddell1997-timereversible.3`. It applies Waddell and Steel's rate correction with a spectral guard, fits nonnegative weighted least squares to the usable pairs, and returns branch estimates and error intervals in expected changes per site. The error theorem assumes the specified stationary frequencies and mean-one rate law are the true model inputs. A three-tip example shows that imputing parsimony ancestors can bias the alternative edgewise initializer even at the population level.

- [Draft manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Source audit](docs/sources.md) and [credits](docs/CREDITS.md).
- [Initializer](scripts/rate_start.py) and [numerical checks](checks/verify.py).
- [Draft Lean targets](lean/RateStart/Core.lean) and [standalone Palomar archive](palomar-source.zip).

## Run the example

Use Python 3.14 with the pinned dependencies. The checker writes a reproducible four-tip alignment when invoked with `--example`.

```sh
python -m pip install -r requirements.txt
python checks/verify.py --example quartet.json
python scripts/rate_start.py quartet.json
python checks/verify.py
```

The JSON input gives the unrooted tree as an `edges` array of endpoint pairs, `alignment` as a map from leaf names to complete aligned sequences, `stationary` frequencies in alphabet order, and `rates`. The default alphabet is `ACGT` and the default simultaneous risk is `0.05`. A continuous rate law uses `{"type":"gamma","shape":1.25,"invariant":0.13}` or the same fields with `"inverse_gaussian"`. The type `"constant"` has one rate. A discrete law uses `{"type":"discrete","classes":[[probability,rate],...]}`. Each input law is normalized to mean one across all sites.

The output identifies which corrected pairs pass the guard. The program returns `rank_deficient` when those rows cannot identify all edge lengths, or returns a fit with the interval for each branch and an unrooted Newick tree. The Newick lengths can initialize BASEML with `fix_blength=1` and the same units. The intervals express a sampling bound under the stated model. Floating-point eigensolvers and NNLS are used without interval-arithmetic roundoff guarantees.

## Lean and Palomar

Nine Lean proofs are unfinished. Lean and Mathlib are pinned. The standalone archive includes both drafts, Comparator configuration and metadata, the manuscript, Python files, dependency pins and a SHA-256 manifest. Lean compilation and Comparator were deferred.
