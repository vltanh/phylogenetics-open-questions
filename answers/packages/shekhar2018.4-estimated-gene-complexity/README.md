# Finite-sequence requirements for estimated-gene-tree ASTRAL

**Partial answer to `shekhar2018.4`.** Under the multispecies coalescent, infer each gene tree by neighbor joining on CFN-corrected distances and maximize quartet support exactly. With bounded height, pair rates in $[1,\rho]$ and mutation rates in a fixed positive interval below $1/4$, $O(n^4\log n\, f^{-4}\log(n/\delta))$ sites per taxon suffice for error at most $\delta$. Here $f$ is the shortest internal unrooted species edge in coalescent units. The bound allows collapse at a fixed nonparametric bootstrap cutoff below one.

Theorem 8 in the [paper](docs/paper.pdf) measures time using a lower bound on the pair coalescence rate. Write $s=4\overline\mu$ for four times the upper mutation rate. In the site budget, replace $f^{-4}$ by $f^{-4}\log^2(e/f)$ at $s=1$ and by $f^{-2-2s}$ at $s>1$. The number of loci remains of order $f^{-2}\log(n/\delta)$.

## Why both height and edge length matter

A short gene edge limits distance resolution. A deep root attenuates pair correlations. Following a lineage from birth gives a lower bound on its lifetime using an independent exponential clock. Truncating the height before summing over edges charges the large-height event once. The fraction of failed bootstrap fits controls the loss of any true split simultaneously.

The sufficient bound concerns CFN sites, independent loci and exact quartet optimization. The heuristic search, sharpness and other substitution models remain open.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves deterministic clock and edge inequalities, a conditional small-ball estimate, finite Laplace sums, an exponential cap, the quartet margin and budget implications. The tagged lineage coupling, continuous probability arguments, neighbor joining guarantee and bootstrap transfer use manuscript arguments.

See [the theorem map](THEOREM-MAP.md) and [the literature audit](NOVELTY-AUDIT.md).

## Reproduce

```sh
python3 checks/verify.py
cd docs
latexmk -pdf -interaction=nonstopmode paper.tex
```

Local verification commands

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/EstimatedGenes/comparator.json
```

The [diagnostics](checks/RESULTS.json) exercise the coalescent clocks, the quartet margin and the site budgets on both sides of the critical rate.

## Layout

| Path | Contents |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained manuscript with source attribution and limitations |
| `lean/EstimatedGenes/` | Shared definitions and proofs |
| `lean/palomar/EstimatedGenes/` | Challenge, matching Solution, comparator, registry metadata |
| `lean/scripts/` | Definition synchronization and axiom audit |
| `checks/verify.py` | Standard-library independent checks |
| `THEOREM-MAP.md` | Exact paper-to-Lean scope and explicit interfaces |
| `NOVELTY-AUDIT.md` | Repository exclusions and literature audit |
| `SUBMISSION.md`, `submission.zip`, `MANIFEST.json` | Submission instructions, complete archive and source hashes |

The project path is this directory's `lean/` subdirectory. Lean and Mathlib are pinned to `v4.37.0-rc1`, matching the reference layout.

## Credits

Apache-2.0, under the repository's license.
