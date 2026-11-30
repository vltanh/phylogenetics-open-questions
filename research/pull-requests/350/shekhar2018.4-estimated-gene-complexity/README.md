# Finite-sequence requirements for estimated-gene-tree ASTRAL

**Status: Partial.** This draft addresses `shekhar2018.4`: Shekhar, Roch and Mirarab's request to account for gene-tree inference in ASTRAL's sample complexity. The main result is a sufficient bound for a concrete finite-sequence pipeline, with explicit model assumptions. It does not claim to settle the unrestricted question.

## Result

Generate independent gene trees by the multispecies coalescent, infer each gene tree by neighbor joining from CFN-corrected empirical distances, then solve the maximum quartet support problem exactly (`ASTRAL*`). For any number `n ≥ 4` of species, bounded species-tree height, equal population sizes, and mutation rates in a fixed interval `0 < μ_min ≤ μ ≤ μ_max < 1/4` per coalescent time unit, the pipeline succeeds with probability at least `1 − δ` using

- `m = O(f^−2 log(n/δ))` loci;
- `L = O(n^10 f^−2)` sites per locus;
- total data `mL = O(n^10 f^−4 log(n/δ))`.

Here `f` is the shortest unrooted internal species branch. Total data `mL` counts aligned sites per taxon; counting all sequence entries gives `nmL`. Constants depend on the height and mutation-rate bounds. Mutation rates may vary between branches, lineages, and loci. For fixed `n`, this rigorously realizes the authors' proposed `f^−4` sufficient scaling in the stated model. The power of `n` is conservative.

The [paper](docs/paper.pdf) gives explicit constants and also a polynomial bound for every fixed finite upper CFN rate: choose `0 < α ≤ 1` with `4α μ_max < 1`, giving locus length proportional to `f^(−2/α)`. These high-rate bounds are not asserted to be sharp.

### Why the proof needs more than an error channel

Random gene trees can have arbitrarily short edges and arbitrarily deep roots. The proof couples global coalescence events to independent exponential integrated-hazard clocks. The shortest gene edge is bounded below by the smallest clock, and gene-root height is bounded above by the species-root height plus their sum. A joint small-ball estimate retains the dependence between those two quantities. It gives a mean whole-gene-tree estimation error of order `L^−1/2` in the low-rate regime. Even a biased quartet error reduces a correct-label probability gap by at most twice that error; no symmetry or within-locus quartet independence is assumed.

## What remains open

The result does not cover general substitution models, maximum-likelihood gene inference, unequal population sizes, or ASTRAL's heuristic constrained search space. It gives a weaker polynomial guarantee at high CFN rates and no matching lower bound or optimal allocation of sites among loci. The full continuous-measure and graph-level Lean instantiations remain unfinished.

## Prior-work audit

[NOVELTY-AUDIT.md](NOVELTY-AUDIT.md) records the repository and primary-literature search. The original question was not previously approached in the audited repository snapshot. The earlier fixed-locus-length inconsistency theorem of Roch, Nute and Warnow is credited, as are METAL's direct-sequence result, Chan et al.'s quartet error exponents, and Zhang–Mirarab's MSC+Error model. None is presented as a new result of this draft.

## Lean status and exact scope

**Source-reviewed draft; uncompiled.** The source and Palomar Solution contain no proof holes or new axioms. This is not a claim of kernel verification. The Challenge intentionally has one `sorry` per submitted theorem.

The Lean draft proves the deterministic clock recurrence and edge-span inequalities; the scalar clipped-exponential tail bound from exact exponential marginal tails; the joint finite-union bound with an explicit independence/Fubini transfer hypothesis; the finite Gaussian-bin estimate; the taxon-constant telescope; the arbitrary-error margin and its sharpness; and the budget implications. [THEOREM-MAP.md](THEOREM-MAP.md) lists every paper result and the remaining analytic interfaces. The submitted Palomar statements exactly match those conditional/core results. The full stochastic pipeline theorem is proved in the manuscript and is not represented as fully formalized.

## Reproduce

```sh
python3 checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode paper.tex
```

Future Lean validation, not run for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/EstimatedGenes/comparator.json
```

The independent checks cover 500 MSC genealogies with 4–32 taxa, scalar exponential inequalities, exact integer-mass quartet comparisons, and the explicit sampling budgets. See [checks/RESULTS.json](checks/RESULTS.json) for the recorded output. These are diagnostics, not a probability proof or a Lean build.

## Layout

| Path | Contents |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained manuscript with source attribution and limitations |
| `lean/EstimatedGenes/` | Shared definitions and source-reviewed proofs |
| `lean/palomar/EstimatedGenes/` | Challenge, matching Solution, comparator, registry metadata |
| `lean/scripts/` | Definition synchronization and future axiom audit |
| `checks/verify.py` | Standard-library independent checks |
| `THEOREM-MAP.md` | Exact paper-to-Lean scope and explicit interfaces |
| `NOVELTY-AUDIT.md` | Repository exclusions and literature audit |
| `SUBMISSION.md`, `submission.zip`, `MANIFEST.json` | Submission instructions, complete archive and source hashes |

The package is prepared for local Palomar validation and submission after compilation and review; it has not been submitted. The project path is this directory's `lean/` subdirectory. Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the reference layout.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, sources, manuscript and checks. A separate agent reviewed the mathematics and supplied the sharper polynomial taxon bound. No human peer review or kernel validation is claimed. Apache-2.0, under the repository's license.
