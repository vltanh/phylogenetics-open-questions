# An unrealizable unique optimum for substitution-count phylogeny scores

Research draft for catalogue question **holder2011.2**, from Holder and Steel (2011), Section 2.3, p. 165. The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript in `docs/`, a pinned Lean project in `lean/`, independent numerical and symbolic checks in `checks/`, and Palomar challenge, solution, configuration and metadata under `lean/palomar/HolderMAP/`.

## Result

For every alignment length `n ≥ 4`, take the three observed DNA words `AA A^(n−2)`, `CC A^(n−2)` and `GG A^(n−2)`. Under the original Jukes–Cantor substitution-count score with its uniform edge-length prior, **the unique global optimum has edge counts `(1,1,1)` and is unrealizable by any ancestral sequence**. Counts range over all nonnegative integers, and edge means are optimized freely. This answers the original optimization question affirmatively.

The result also identifies every next-best count vector: exactly the three permutations of `(0,2,2)`. They are realizable and are precisely the realizable optima. If `I` is the unrestricted optimum and `F` the realizable optimum, then

\[
\frac{F}{I}=\frac{8(9n+2)}{9e n^2}.
\]

Consequently the multiplicative loss imposed by realizability is unbounded as identical constant sites are added. For every integer `K ≥ 0`, the explicit choice `n = 4(K+1)` satisfies `K F < I`. Every vector scoring above `F` is unrealizable.

All statements persist under any common exponential prior of rate `ρ ≥ 0` on the expected **total** count of each edge. Put `t = 1/(1+ρ)`. The unique maximizing means are `t` on all three edges, and the ratio is `8t(9n+2)/(9e n²)`. A prior of rate `λ` on a per-site mean corresponds to `ρ = λ/n`.

## Why this is stronger than the source's example

Holder and Steel already showed that a positive composite score can describe an impossible history. Their open question concerns a **maximizer**. Here the full unbounded integer optimization is solved, including uniqueness, the second-highest score, all feasible optima, free edge-mean optimization, and an exact loss formula. The all-count bound uses exact eight-step word-walk polynomials followed by a contraction argument; it does not truncate substitution counts.

The objective is the source's pairwise composite criterion, not the full joint likelihood obtained by summing over a shared ancestral sequence. The result does not assert statistical inconsistency or solve constrained history optimization on arbitrary trees.

## Deliverables and status

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Theorem and definition map](THEOREM_MAP.md), [research log](RESEARCH.md), and [verification record](VERIFICATION.md).
- Five Lean proof modules, plus independent Palomar Challenge and Solution modules.
- [Submission instructions](SUBMISSION.md), reproducible submission ZIP and SHA-256 manifest in `submission/`.

**Verification status:** the mathematics, source objective and paper/Lean correspondence have been reviewed by separate agents. The Lean source contains complete draft proof terms with no admissions outside the deliberate Challenge holes. **It has not been compiled or kernel checked.** Comparator/NanoDa have not run, and no external Palomar submission has been made. The package is prepared for that next verification stage; no acceptance is claimed.

Independent checks passed 36,093 literal-word probability comparisons, 8,748 exact count-vector comparisons and 5,376 ancestral-word checks. These corroborate the proofs; they do not replace the all-count argument.

## Reproduction without Lean compilation

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/source_audit.py
python3 checks/package.py
```

The first three scripts use the Python standard library. Rebuilding the paper additionally needs LaTeX:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The pinned future Lean check uses `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See `SUBMISSION.md` for commands and the exact pending checks.

## Reference

M. T. Holder and M. I. Steel, “Estimating phylogenetic trees from pairwise likelihoods and posterior probabilities of substitution counts,” *Journal of Theoretical Biology* **280** (2011), 159–166. [DOI:10.1016/j.jtbi.2011.04.005](https://doi.org/10.1016/j.jtbi.2011.04.005). [Author-hosted PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/Mark_Holder_Mike_Steel.pdf).
