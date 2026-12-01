# Birth–death average sequence diversity

This package addresses **Heled (2012), question `heled2012.1`**, which asks for average sequence dissimilarity under a birth–death species-tree prior instead of a pure-birth prior.

For every `n ≥ 2`, it gives exact positive-integral formulas for supercritical and critical rates, under **Gernhard’s improper uniform stem-origin prior conditioned on n extant species**, complete taxon sampling, equal population sizes, and Jukes–Cantor mutation. It also compares extinction rates while holding birth, population size, mutation, and sample size fixed.

## Result

Let birth be λ, extinction δ, the two-lineage coalescent waiting mean N, and `s = 8μ/3`. For `λ > δ ≥ 0`, put `r = λ−δ`, `q = δ/λ`, and `a = s/r`. Then

```math
D_n=\frac34\left(1-\frac{L_n(s)}{1+sN}\right),\qquad
L_n(s)=\sum_{k=2}^n\frac{2(n+1)}{(n-1)k(k+1)\,B(n-k+1,k)}
\int_0^1u^{n-k}(1-u)^{k-1}\left(\frac{1-u}{1-qu}\right)^a\,du.
```

At criticality `λ=δ>0`, replace the final power by `exp(−su/[λ(1−u)])`. For positive mutation rate, increasing extinction through the supercritical-to-critical range strictly increases the average dissimilarity. Extinction is therefore identifiable when the other parameters are fixed. The paper gives the precise hypotheses and matching proofs.

The merger-rank weights, Gernhard’s age law, and Heled’s coalescent-waiting reduction are credited background. The contribution is the all-n birth–death composition, strict extinction comparison, and verified finite quadrature bounds; this is not a new claim to those earlier ingredients.

The quadrature theorem gives explicit upper and lower ASD sums whose width is at most `3 Σₖ wₖ maxᵢ pₖᵢ / [4(1+sN)] ≤ 3n/[4M(1+sN)]`. Lean proves the cell masses equal finite polynomial differences divided by factorial normalizers, so rational grids have exactly evaluable rational masses. Endpoint exponentials remain real quantities; the Python checker is not a certified floating-point implementation.

## Files

- [Draft paper](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Source and conditioning audit](docs/source-audit.md).
- [Canonical model definitions](lean/BirthDeathDiversity/AnalyticDefs.lean).
- [Exact formula proofs](lean/BirthDeathDiversity/Main.lean), [strict extinction identifiability](lean/BirthDeathDiversity/Strict.lean), [quadrature enclosures](lean/BirthDeathDiversity/KernelQuadrature.lean), and [exact cell masses](lean/BirthDeathDiversity/BetaGrid.lean).
- [Palomar package](lean/palomar/BirthDeathDiversity/), including independent Challenge, Solution, comparator configuration, and registry metadata.
- [Independent checker](checks/verify.py) and [numerical results](checks/results.json).

## Formal boundary

`birthDeathASD` is a finite mixture of normalized beta measures and the **actual exponential waiting integral of Jukes–Cantor dissimilarity**. It is not defined by the closed formula. Lean proves the waiting integration, all-n finite mixture reduction, quantile/CDF identities, explicit positive-integral formulas, and extinction comparison.

The published theorem identifying Gernhard’s ranked-age representation with a continuous-time birth–death species-tree distribution is a modelling input. Construction of that complete stochastic tree process is outside this formalization. The scope excludes subcritical rates, fixed-age priors, varying population sizes, and general substitution matrices.

The theorem-free `RankDefs`, `AnalyticDefs`, `QuadratureDefs`, `KernelQuadratureDefs`, and `BetaGridDefs` modules are shared verbatim as **the same imported declarations** by the Challenge and proved library. The fidelity guard forbids proof declarations or extra local imports in that definition closure. Only the Challenge intentionally contains theorem holes; proved modules and the Solution must contain none.

The package has **19 independent Palomar theorem targets**. All nine numbered paper results are covered by the verified library.

## Verification

Pinned versions: Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config=palomar/BirthDeathDiversity/comparator.json --json
cd ..
python3 -m pip install -r checks/requirements.txt
python3 checks/verify.py
```

Local Lean verification compiled all proof modules and the 19 Challenge/Solution targets. The all-declarations audit checked 220 library declarations; 61 explicit theorem reports use only the three permitted standard axioms.

The independent audit passed **505 high-precision comparisons** at 70 decimal digits with tolerance `1e−45`, plus exact rational rank checks through `n=30` and 10 explicit ASD grid-rate checks. It compares the original time-domain density, beta/Euler formula, actual gene-time convolution, published Yule formulas, and critical/near-critical cases. This is numerical verification, not interval arithmetic or a replacement for Lean.

CI runs source builds, standard-axiom audits, definition fidelity, independent checks, and sandboxed Lean/NanoDa comparison. It rebuilds project modules while reusing only pinned trusted dependency caches. [PR #25](https://github.com/vltanh/phylogenetics-open-questions/pull/25) records the actual CI outcome and links the comparator artifacts.

## Credits and status

The-Anh Vu-Le directed the research. OpenAI ChatGPT agents derived and reviewed the result, wrote the formalization and checks, and drafted the paper. No independent human mathematical review or original-author endorsement is claimed. The Palomar files are prepared for submission; no external submission has been made.

License: [Apache-2.0](../../docs/LICENSE).
