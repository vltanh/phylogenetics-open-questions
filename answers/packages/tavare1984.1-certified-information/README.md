# Information gains from allele and segregating-site counts

In the neutral constant-size Kingman model without recombination, the joint allele and segregating-site counts have strictly greater expected Fisher information than alleles alone exactly for $n\ge2$, and than sites alone exactly for $n\ge3$, for every $\theta>0$. A finite recurrence with an explicit geometric truncation bound gives arbitrary-precision intervals for both gains at rational parameters.

This quantifies expected Fisher information in the fully linked neutral model at constant population size. It distinguishes both equality cases and gives computable lower bounds. Recombination, population-size variation and measurement error are outside the model.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the finite recurrence identities, derivatives, tail bounds, information intervals and strict three-gene example. For general sample sizes it checks the residual identity, covariance and witness inequalities, and the implication from a tilted conditional derivative to a gain. The tilted history law, its coupling, the Ewens score and the general strictness argument are manuscript or cited inputs.

## Why both thresholds differ

At one sampled gene both counts are constant. At two genes the allele count equals one plus the indicator of any segregating site. For larger samples, conditioning on many segregating sites tilts the mutation counts before the process reaches two lineages. Under the tilted law a higher mutation rate increases the chance that the first merger occurs after enough mutations to distinguish all sampled genes. A finite tail estimate transfers a positive derivative to an actual site-count row.

The joint law and first-event recurrence are published results. Griffiths and Tavaré (1996), equation (9) and Table 2, give the recurrence and compare observed information. See [sources](SOURCES.md).

## The certificate

Let `n ≥ 1`, `theta > 0`, and choose `1 < z < 1 + 1/theta`. Put

\[
c=\sum_{j=1}^{n-1}\frac1{\theta+j},\quad d_j=j+\theta(1-z),\quad
G=\prod_j\frac j{d_j},\quad L=\sum_j\frac{\theta z}{d_j},\quad
V=\sum_j\frac{\theta z(\theta+j)}{d_j^2}.
\]

At mutation cutoff `M`, the same explicit error bound

\[
E_M=z^{-M-1}G\left[c^2+\frac{L^2+V}{\theta^2}\right]
\]

certifies the joint information, the sites-only information, and their difference: each lies between its finite sum and that sum plus `E_M`. The bound tends to zero geometrically. The always-valid choice `z = 1 + 1/(2 theta)` gives an automatic stopping rule. The recurrence needs `O((M+1)n^3)` rational operations and `O(n^3)` rational working entries; integer bit costs are additional.

For `n=3`, the information gain over sites alone is at least

\[
\frac{4\theta^2(3\theta+4)^2}
{(\theta+1)^4(\theta+2)(3\theta^2+9\theta+7)(5\theta^2+17\theta+15)(2\theta+3)}>0.
\]

Comparison against allele count alone subtracts the known Ewens-law information `sum_j j/(theta*(theta+j)^2)` from the certified joint interval. The Lean library proves arbitrary-baseline subtraction; the Ewens sampling law is a cited model input, not a reconstructed formal probability law.

## Run the calculation

The calculator and mathematical checks use Python 3.10 or later and its standard library. The package audit additionally requires PyYAML and jsonschema:

```sh
python3 checks/information.py 5 1 --tolerance 1/100000000 --strict
python3 checks/information.py 3 1/10 --cap 14 --full-rationals
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/audit_package.py
```

The first example certifies `I_joint - I_sites` between approximately `0.02080478972` and `0.02080479924`. Decimal displays are summaries; exact `Fraction` endpoints and the rational certificate govern the guarantees.

The `--strict` option adds the positive analytic lower bounds and identifies an explicit witness row for the site comparison when `n ≥ 3`. The witness row can lie far into the tail. Computing its exact rational powers may cost substantially more than the requested absolute tolerance. Use `--full-rationals` to inspect the exact endpoints.

## Files and formal scope

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper and its source |
| `lean/CertifiedInformation/` | Definitions and proofs, including rational closure |
| `checks/information.py` | Exact-rational implementation and certified intervals |
| `checks/verify.py`, `checks/verification.json` | Independent finite checks and recorded output |
| `lean/palomar/CertifiedInformation/` | Independent Challenge, complete standalone Solution, Comparator configuration, metadata |
| [SUBMISSION.md](SUBMISSION.md) | Reproduction commands and verification scope |
| `palomar-submission.zip` | Deterministic source/PDF handoff archive |

The Challenge uses independent definitions and theorem statements. The Solution replays the library proofs with Mathlib. The source checker compares declarations, pins and package contents.

## Remaining directions

Sharp asymptotics at extreme mutation rates, tighter tilts and efficient arithmetic for the witness row remain open.

[Apache-2.0](LICENSE)
