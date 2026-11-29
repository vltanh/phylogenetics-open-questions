# Source, model, and numerical audit

Audit date: 2026-11-29. The proposed contribution is the average sequence
dissimilarity extension under the model stated below. The ranked-tree law,
pair-rank weights, birth–death age densities, beta distribution, and
Jukes–Cantor model are established ingredients and are not claimed as new.

## Model being checked

There are `n >= 2` extant species, complete sampling, constant birth rate
`lambda > 0`, and constant death rate `0 <= delta <= lambda`. The tree law is
Gernhard's reconstructed process with the improper uniform prior on **stem
origin time**, conditioned on the extant species count. It is not a fixed
crown-age model. Each population has the same mean two-lineage coalescent
waiting time `N > 0`. The Jukes–Cantor mutation rate is `mu`, and the code uses
`s = 8 mu / 3`. Death rate `delta` and mutation rate `mu` must not be confused.

Heled uses exponential waiting rate `1/N`, rather than a different population
size convention. His preprint equations (1)–(5) give that waiting density,
the Jukes–Cantor response, and the divergence-plus-waiting construction.
Equation (10) supplies the independent three-species regression formula.
Source: [Heled preprint, arXiv:1104.0727](https://arxiv.org/pdf/1104.0727);
journal version: [DOI 10.1016/j.tpb.2011.12.007](https://doi.org/10.1016/j.tpb.2011.12.007).

## Index and density audit

Our index `k` counts lineages immediately before the pair's merger. Thus
`k = 2` is the root and `k = n` is the youngest merger. Gernhard's speciation
rank is `r = k - 1`. Substituting that index into his Theorem 4.1 and Remark
4.2 agrees with the time-domain density independently implemented in
`checks/verify.py`.

Let `H(t)` be the CDF named `supercriticalCDF` or `criticalCDF` in
`AnalyticDefs.lean`. Direct differentiation and substitution give

\[
 f_{n,k}(t)=\frac{H(t)^{n-k}(1-H(t))^{k-1}}{B(n-k+1,k)}H'(t).
\]

Consequently the transformed age has parameters `Beta(n-k+1,k)`, exactly as
in `rankAgeMeasure`. The first parameter is **not** `n-k`, and the second is
**not** `k-1`. The stem origin is the oldest of the `n` underlying order
statistics; it is not one of the `n-1` speciation events. For `n=2`, the Yule
root age has rate `2 lambda`, an effective check on both offsets.

Gernhard's Theorem 2.3 gives uniform backward ordered-pair choices. His
Section 3 specifies the improper origin prior; Theorem 4.1 and Remark 4.2
give the supercritical and critical age laws.
Source: [Gernhard 2008, DOI 10.1016/j.jtbi.2008.04.005](https://doi.org/10.1016/j.jtbi.2008.04.005),
[author preprint](https://arxiv.org/pdf/0803.0153).

The rank weights
\(2(n+1)/[(n-1)k(k+1)]\) are published background. They also appear, with
index `r=k-1`, in Mulder–Crawford's equation (3), which credits Stadler 2009.
`Rank.lean` verifies their finite pair-choice derivation, positivity and
normalization, rather than claiming a new distribution.

## Kernel and waiting-time checks

Write `a=s/(lambda-delta)` and `q=delta/lambda`. Substitution of the inverse
CDF gives the supercritical kernel

\[
 e^{-sH^{-1}(u)}=\left(\frac{1-u}{1-qu}\right)^a.
\]

At criticality it gives
\(\exp[-(s/\lambda)u/(1-u)]\). Both agree with the Lean definitions. The
common positive beta weight is
`u^(n-k) (1-u)^(k-1) / B(n-k+1,k)`.

Independently integrating the exponential MSC waiting time gives the factor
`1/(1+sN)`. Thus a checked species-pair Laplace transform `L` yields
`ASD = (3/4) (1 - L/(1+sN))`.

The independent Yule three-species check uses Heled's expanded equation (10):

\[
 \frac{6\mu(32\mu^2N+60\lambda\mu N+27\lambda^2N+12\mu+18\lambda)}
 {(4\mu+3\lambda)(8\mu+9\lambda)(8\mu N+3)}.
\]

Two useful independent two-species identities are
\(L_{\rm Yule}=2\lambda/(2\lambda+s)\) and
\(L_{\rm critical}=2e^{s/\lambda}E_3(s/\lambda)\), where
\(E_3(c)=\int_1^\infty e^{-cv}v^{-3}\,dv\).

## Later-literature and priority check

The audit searched the exact Heled title, combinations of birth–death and
average sequence dissimilarity, and the following closely related primary
sources. No earlier source providing this same birth–death/MSC/JC formula
under the stated origin prior was found. That is a bounded literature-search
finding, not a proof of publication priority.

- **Mulder and Crawford (2015),** [DOI 10.1016/j.jtbi.2014.09.016](https://doi.org/10.1016/j.jtbi.2014.09.016),
  [complete author manuscript](https://pmc.ncbi.nlm.nih.gov/articles/PMC4256168/).
  Sections 2–5 were inspected, including the discussion and references.
  Their model fixes Yule tree size and crown age, and studies character
  evolution directly on that tree. It includes Brownian, Ornstein–Uhlenbeck,
  and Poisson mutation calculations, but not the constant-population MSC
  waiting component used here. The shared pair-rank law is explicitly
  credited above; the character-evolution results are related prior work.

- **Mulder (2023),** [DOI 10.1007/s11538-023-01196-7](https://doi.org/10.1007/s11538-023-01196-7),
  [PMID 37658245](https://pubmed.ncbi.nlm.nih.gov/37658245/).
  The public abstract, Appendix A, reference list, and supplementary
  derivations were inspected. The main article body was subscription-only.
  Its pair-divergence application is explicitly Yule-only. Appendix A
  contrasts its embedded-subtree sampling law with Gernhard's uniform
  stem-origin prior and displays an additional age-dependent exponential
  weighting. These are different probability models; its age law must not
  be substituted into this package without changing the result's scope.

- **Ignatieva, Hein and Jenkins (2020),**
  [DOI 10.1016/j.tpb.2020.05.001](https://doi.org/10.1016/j.tpb.2020.05.001),
  [author manuscript](https://wrap.warwick.ac.uk/id/eprint/136832/1/WRAP-Characterisation-genealogy-birth-death-time-rescaling-2020.pdf).
  This is related work on the reconstructed genealogy and time rescaling.
  It explicitly distinguishes sampling schemes and uses the uniform
  origin-time convention in the setting relevant here. Such genealogical
  representations are background, rather than the claimed sequence-ASD
  contribution.

The result does not address arbitrary demographic trajectories, variable
population sizes, incomplete sampling, or a different origin/crown prior.

## Certified quadrature and exact cell masses

`Quadrature.lean` proves a measure-theoretic enclosure on an actual partition
into intervals `(x_i,x_{i+1}]`. For an antitone kernel taking values in `[0,1]`,
the right-endpoint sum is a lower bound, the left-endpoint sum is an upper
bound, and their difference is at most the largest cell mass. The proof
decomposes the integral over disjoint cells and telescopes the endpoint drops.

`KernelQuadrature.lean` applies this theorem to every beta component of the
birth–death rank mixture, then to ASD. The endpoint at `u=1` is explicitly
defined as `0` when `s>0` and `1` when `s=0`; this preserves the kernel almost
everywhere and avoids Lean's total-function values of division and logarithm
at the singular endpoint. The certified mixture error is
`Σ_k w(n,k) max_i p(k,i)`, with actual beta probabilities `p(k,i)`. The ASD
width is bounded by this quantity times `3/[4(1+sN)]`.

`BetaGrid.lean` additionally derives these cell probabilities from the actual
beta measure as finite polynomial and factorial expressions. For nonnegative
integers `p,q`, define

\[
 A_{p,q}(x)=\sum_{j=0}^{q}(-1)^j\binom qj
              \frac{x^{p+j+1}}{p+j+1},\qquad
 B_{p,q}=\frac{p!q!}{(p+q+1)!}.
\]

For `p=n-k`, `q=k-1`, `2≤k`, and `0≤a≤b≤1`, the verified identity is
`Beta(p+1,q+1)((a,b]) = (A(b)-A(a))/B`. Thus rational grid endpoints give
exact rational cell masses, including the final cell ending at `1`.
The proof expands the integer powers, integrates each monomial, and derives
the beta normalizer from the gamma factorial identity. It does not assume a
CDF identity or the desired quadrature bounds. The standard binomial-tail
CDF gives an independent numerical cross-check (see
[NIST DLMF 8.17.5](https://dlmf.nist.gov/8.17.E5)).

`GridRate.lean` proves the explicit bound `p(k,i)≤n/M`, and hence the
Laplace enclosure has width at most `n/M`. The ASD enclosure width is at most
`3n/[4M(1+sN)]`. The proof writes each integer-beta density as `n` times
one term of the binomial expansion of `(u+(1-u))^(n-1)`. That term is at
most one because all terms are nonnegative and their sum is one. Integrating
the density bound over each cell, then using the normalized rank weights,
gives the stated rate. The package does not implement outward-rounded
transcendental endpoint evaluation.

## Reproducible numerical check

Run from this directory's parent:

```sh
python checks/verify.py --json checks/results.json
```

The checker uses **mpmath 1.3.0, 70 decimal digits**, and a relative/absolute
comparison threshold of **10^-45**, with 25 guard digits. It compares direct
Gernhard time-density integration against the finite beta integral on ten
parameter cases, including Yule, positive extinction, criticality, nearly
critical rates, zero mutation, and `n` up to 12. It also checks density
normalization, CDF inverses, Jacobians, the hypergeometric representation,
the exponential MSC waiting integral, Heled's general and `n=3` formulas,
and the two-species Yule/critical expressions. Rank identities through
`n=30` use exact rational arithmetic.

The grid illustration computes integer-beta bin masses using the exact
finite antiderivative proved in `BetaGrid.lean`, and compares it with an
independent binomial-tail expression. Its endpoint kernel evaluations use high-precision floating
point, not outward-rounded interval arithmetic. Numerical agreement and
these example brackets supplement the Lean proofs; they are not themselves
formal certificates. The recorded run passed 505 comparisons and all ten
explicit ASD rate checks, with largest comparison discrepancy `2.90865e-66`.
The generated `checks/results.json` records the run's
precision, comparison count, discrepancies, and parameter values.
