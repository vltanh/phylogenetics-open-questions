# When can a gene weight be reused across ILS levels?

Partial theoretical result for **`burleigh2006.1`**: unequal gene-tree weights in supertree analysis. The paper proves an exact local quartet characterization under an explicit multispecies-coalescent and gene-error model.

**Status:** complete mathematical draft and complete, independently source-reviewed Lean proof drafts. Lean compilation was excluded; elaboration, kernel verification, axiom inspection, Comparator and Nanoda have **not** run. Palomar files are prepared for the subsequent checking/submission stage. No external submission is claimed.

## Main result

A locus of class `i` has known symmetric channel fidelity `r_i ∈ [0,1]`: it copies its true gene topology with probability `r_i` and otherwise reports one of the three quartet topologies uniformly. Its correct-call probability is `(1+2 r_i)/3`. A species branch has signal `u = 1-exp(-d) ∈ (0,1)`.

Marginalizing the latent gene topology gives the actual reported-topology probabilities

\[
P(J=j\mid t,u,r_i)=\frac{1-u r_i}{3}+u r_i\mathbf1_{j=t}.
\]

For every nonempty open interval of signals, fixed nonnegative weights preserve **the full maximizing topology set, including ties, for every finite panel with arbitrary repeated draws from the classes** if and only if:

1. Zero weight occurs exactly for the uninformative classes `r_i=0`.
2. All informative classes have one common fidelity and one common positive weight.

This includes empty and entirely uninformative class sets. The arbitrary-multiplicity quantifier is essential: two unequal-quality loci observed once each can admit fixed weights that work for every signal. The theorem does not claim necessity for one fixed finite panel.

Distinct informative fidelities force some panel's likelihood maximizing set to change inside **every** open signal interval. The proof uses actual count panels to force equality of weight ratios, then a derivative and quadratic identity to establish rigidity on the interval.

## Explicit consequences

For fidelities `(3/4,2/5,2/5)` and calls `(0,1,1)`, the unique likelihood winner changes from `1` at `u=1/2` to `0` at `u=19/20`. Repeating the three calls makes both opposite conditional model posteriors as close to one as desired. These are possible, potentially rare profiles; no typical-data inconsistency claim follows.

A second three-gene example, fidelities `(81/100,2/5,2/5)` with the same calls, has unique winners **`0 → 1 → 0`** at signals `1/20`, `1/4`, `3/4`.

Fixed weights can still have the correct population preference. For `m_i` loci of each class, true topology `t` and rival `s`, the exact finite expected score gap is

\[
\mathbb E[S_t-S_s]=u\sum_i m_i w_i r_i.
\]

It is positive whenever some observed class is informative and has positive weight. Failure of universal exact likelihood optimality is not failure of consistency.

## Practical reference program

Given the branch signal and calibrated fidelities, the known exact model weights are

\[
f_{r_i}(u)=\log(1+2u r_i)-\log(1-u r_i).
\]

`checks/weights.py` computes likelihoods/posteriors exactly for rational inputs and prints these branch-specific log weights. The formula is classical likelihood weighting, not a novelty claim.

```bash
python checks/weights.py --signal 1/2
python checks/weights.py --signal 19/20 --repeat 100
python checks/weights.py --reliabilities 81/100,2/5,2/5 --signal 1/4
PYTHONDONTWRITEBYTECODE=1 python checks/verify.py
PYTHONDONTWRITEBYTECODE=1 python lean/scripts/package.py --check
```

The checker passed 270 channel marginalizations, 198 complete latent-profile laws, 7,776 portable-panel comparisons, 54 fixed-panel quantifier guards, 72 full-profile mean-score calculations, 198 polynomial evaluations, three returning-winner comparisons, 65 amplification cases, and six exact rational reversal certificates strictly inside specified intervals. Decimal logarithms only propose separators; exact rational powers certify every returned reversal.

## Files

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Research paper and theorem correspondence |
| `docs/FORMAL_REVIEW.md` | Source review, proof map and precise verification limits |
| `docs/SELECTION_AND_REMAINING.md` | Selection, prior work, stopped route and remaining questions |
| `lean/GeneWeights/` | Modular proof draft |
| `lean/palomar/GeneWeights/` | Independent Challenge/Solution, metadata, schema and comparator |
| `lean/scripts/Audit.lean` | Future axiom-inspection commands; unexecuted |
| `lean/scripts/package.py` | Deterministic source synchronization, schema audit and archive |
| `checks/` | Reference program and independent exact checks |
| `palomar-submission.zip` | Full submission-ready review archive |
| `SHA256SUMS`, `palomar-submission.zip.sha256` | Source-member and archive hashes |

The independent Lean files import only Mathlib. Nineteen intentional Challenge holes are paired with complete Solution proof drafts, with no solution admissions or custom axioms. Pins match the requested reference layout: Lean/Mathlib `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Prior work and scope

Burleigh, Driskell and Sanderson's [2006 question](https://doi.org/10.1080/10635150500541722) motivates the package. Existing [wASTRAL](https://doi.org/10.1093/molbev/msac215), [QuCo](https://doi.org/10.1093/bioinformatics/btac265), [classical log-odds voting](https://doi.org/10.2307/2526438), [binary competence attenuation](https://doi.org/10.1016/0167-2681(94)90006-X), and [multiclass annotation weights](https://aclanthology.org/C14-1145/) are expressly credited. Neither weighting, log weights, nor noise-induced decision changes in general are new claims.

The proposed contribution is the exact **ternary MSC, arbitrary-count, open-interval portability class** and its explicit witnesses. This does not solve joint supertree optimization, estimate gene fidelities, or handle arbitrary asymmetric/dependent gene-error models. Specialist novelty review and maintainer authorship decisions remain open.
