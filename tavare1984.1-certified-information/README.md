# Partial: certified information from allele and segregating-site counts

**Question:** `tavare1984.1` — how much additional information about the mutation parameter is carried by the joint allele and segregating-site counts, compared with either count alone?

**Result status: Partial.** This package gives a finite, exact-rational algorithm with a proved truncation certificate for expected Fisher information, for every finite sample size and positive rational mutation parameter in the constant-size Kingman model without recombination. It also gives a strictly positive explicit lower bound for the extra information over sites alone when the sample size is three. The broader question, including all-sample-size strictness and variable population size, is not declared solved.

**Proof status:** complete, agent-reviewed Lean proof-source drafts, **uncompiled**. No kernel, axiom, Comparator, or NanoDa success is claimed. The Python checks below were executed. The Palomar archive is a submission handoff, not a completed external submission.

## What was already known

The joint probability law was known before the 1984 question. Griffiths and Tavaré (1996), equation (9), give the recurrence used here; Table 2 compares likelihood estimates and observed information. This is a published partial answer to the catalogue question. Our recurrence is credited to that work. The proposed contribution is the explicit, arbitrary-precision certificate for **expected** information and the quantitative three-sample witness. Novelty remains subject to specialist review. See [SOURCES.md](SOURCES.md) for the literature and repository audit.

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

Comparison against allele count alone subtracts the known Ewens-law information `sum_j j/(theta*(theta+j)^2)` from the certified joint interval. The Lean draft proves arbitrary-baseline subtraction; the Ewens sampling law is a cited model input, not a reconstructed formal probability law.

## Run the calculation

The calculator and mathematical checks use Python 3.10 or later and its standard library. The package audit additionally requires PyYAML and jsonschema:

```sh
python3 checks/information.py 5 1 --tolerance 1/100000000
python3 checks/information.py 3 1/10 --cap 14 --full-rationals
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/audit_package.py
```

The first example certifies `I_joint - I_sites` between approximately `0.02080478972` and `0.02080479924`. Decimal displays are summaries; exact `Fraction` endpoints and the rational certificate govern the guarantees.

The executed independent checks cover 60 labelled event-history rows, 285 independent geometric-convolution rows, 1,368 cell-score brackets, 90 finite information-tail checks, and seven exact three-sample identities. These support the implementation and are not substitutes for the general proof.

## Files and formal scope

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Draft paper and its source |
| `lean/CertifiedInformation/` | Definitions and complete proof-source drafts, including rational closure |
| `checks/information.py` | Exact-rational implementation and certified intervals |
| `checks/verify.py`, `checks/verification.json` | Independent finite checks and recorded output |
| `lean/palomar/CertifiedInformation/` | Independent Challenge, complete standalone Solution, Comparator configuration, metadata |
| [SUBMISSION.md](SUBMISSION.md) | Reproduction commands and honest submission status |
| `palomar-submission.zip` | Deterministic source/PDF handoff archive |

The formal model is the published finite first-event recurrence with an event budget. Its interpretation as the continuous-time coalescent count law is cited background. The source proves the recurrence's derivative, marginal, score, moment-majorant, finite-tail, limit, strict-witness, and rational-closure properties. No probability-normalization theorem or extracted verified Python implementation is claimed.

The standalone Solution imports only Mathlib and reproduces all canonical definitions/proofs. The Challenge independently copies those definitions and theorem statements with intentional proof placeholders. The sync audit checks exact source equality. Only the Challenge contains placeholders; future kernel and Comparator checks remain necessary before calling these drafts formally verified.

## Remaining directions

Prove strict information gain for every `n ≥ 3`; obtain sharp small- and large-parameter asymptotics; optimize the exponential tilt and practical rational arithmetic; and extend the certificate beyond constant population size. None of these unproved extensions is used in the present certificate.

License: Apache-2.0, following the repository.
