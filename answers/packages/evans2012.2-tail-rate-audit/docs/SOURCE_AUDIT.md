# Source and prior-work audit

Audit date: 29 November 2026 (America/Chicago). Result status: **Partial**.

## Repository exclusion check

The main checkout at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, `drafts.tsv`, all fetched remote branch names and commit
messages, and the complete 286-entry PR index were searched for `evans2012.2`,
tail asymptotics, Gaussian tails, and weighted chi-square rates. No prior approach
to this question was found in those records. The main question row still says
`open` and has empty known/drafts/works fields.

Existing metagenomics work was explicitly excluded. This includes branches for
KR normalization, BWPD rarefaction, nonlinear rarefaction, PTP optimization,
marker combination, and simultaneous phylofactors. In particular,
[PR 70](https://github.com/vltanh/phylogenetics-open-questions/pull/70) concerns
`evans2012.1`, a different question, and also records that the original authors
already implemented length PCA. None of that work is repackaged here.

This is an audit of the accessible repository snapshot, not a guarantee about
unpublished work or concurrent branches created later.

## Exact source question

[Evans and Matsen (2012)](https://doi.org/10.1111/j.1467-9868.2011.01018.x),
*The phylogenetic Kantorovich–Rubinstein metric for environmental sequence
samples*, JRSS B 74, 569–592, Section 3.1, p. 580. The author PDF is
[available here](https://matsen.fhcrc.org/papers/evans2012phylogenetic.pdf).

The relevant object is the Gaussian functional, a **finite** positive weighted
sum of squared independent standard normals. The displayed approximation assumes
a **simple largest positive eigenvalue**. The source does not ask for the rate
of the separate Gaussian approximation to the permutation distribution at this
location. Keeping these two errors separate is essential.

## Literature result that answers the existence-of-a-rate part

[Jaschke, Klüppelberg and Lindner (2004)](https://doi.org/10.1016/S0047-259X(03)00100-3),
*Asymptotic behavior of tails and quantiles of quadratic forms of Gaussian
vectors*, Journal of Multivariate Analysis 88, 252–273.

[Author-hosted preprint](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.050/people/lindner/jaschke-klueppelberg-lindner1.pdf):
Theorem 3.1, equation (3.8), printed p. 6 (PDF index 5); constant (3.9),
printed p. 7 (index 6); Remark 3.2(c), printed pp. 10–11.
The PDF's text encoding is corrupted, so these pages were visually inspected.

| Their parameter | Parameter used in this package |
|---|---|
| Quadratic form `θ + δᵀY + 1/2 YᵀΛY` | `Q = Σ λᵢ Zᵢ²` |
| `θ`, all components of `δ` | zero |
| Grouped eigenvalues of `Λ` | twice the distinct positive `λᵢ` |
| Multiplicity of the maximal eigenvalue | one |
| Constant `bₙ` in (3.9) | `K = product_{i=2}^d (1−λᵢ/λ₁)^(-1/2)` |
| Relative density remainder in (3.8) | `O(x^(-1/2))` |

The source permits repeated smaller eigenvalues by grouping multiplicities.
Integrating a uniform relative density envelope on the tail and using Mills
bounds gives the same relative rate for survival probabilities. The package
does not claim that this exponent is sharp or that it is a new result. It also
does not infer numerical constants from an unspecified big-O statement.

## Mills bound and further literature

Gordon (1941), [doi:10.1214/aoms/1177731721](https://doi.org/10.1214/aoms/1177731721),
gives the classical normal-tail bounds. They are also stated explicitly as
Theorem 1 in [Fan, arXiv:1212.4899](https://arxiv.org/pdf/1212.4899), p. 2,
which was inspected: for `z>0`, the ratio of the normal tail integral to
`exp(-z²/2)` lies between `z/(1+z²)` and `1/z`. Substitution
`z=sqrt(x/λ)` yields the reference-tail envelope in the manuscript.

Earlier and related searches included Zolotarev (1961),
[doi:10.1137/1106025](https://doi.org/10.1137/1106025);
Hoeffding (1964), [doi:10.1137/1109008](https://doi.org/10.1137/1109008);
and Richter and Schumacher (2000), *Asymptotic Expansions for Large Deviation
Probabilities of Noncentral Generalized Chi-Square Distributions*,
[publisher record](https://www.sciencedirect.com/science/article/pii/S0047259X00918992).
Those records establish substantial classical prior art. No uninspected
theorem from them is used to assert a sharper central rate or a novelty claim.

Representative queries were `Evans Matsen tail asymptotic rate`,
`Hwang large balls convergence rate`, `weighted chi-square tail expansion`,
and `Gaussian quadratic forms relative tail error spectral gap`. Both search
engines were used, followed by the primary author-hosted paper above.

## What this package adds and what remains

The checked contribution is a precise density-to-survival transfer, faithful
parameter matching, and an elementary failure of uniform relative convergence
realized by positive three-tip stars. The tail obstruction holds for an actual
quadratic-form event under every probability measure, so Gaussian integration
is not assumed in that proof. The proof of the determinant identity is not an
empirical eigenvalue approximation.

We found no exact prior statement of this star construction, but claim no
priority for the general observation that closing spectral gaps obstruct
uniform asymptotics. Practical, numeric, gap-controlled relative bounds,
sharp central asymptotics, and efficient validated software remain unclaimed.
The cited Gaussian density theorem and Mills bounds are not formalized; their
role is explicit in the paper and Palomar metadata.
