# Greedy consensus can fail outside the anomaly zone

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The containment question in [Allman, Degnan and Rhodes, Section 3](https://doi.org/10.1007/s11538-017-0363-5) (`allman2018-splits.1`) has a **negative answer for both rooted clades and unrooted splits**. The matching gene topology is uniquely most probable under the multispecies coalescent. Greedy consensus selects a different topology.

| Observation | Rooted species tree | Survival from cherry upward | Greedy error |
| --- | --- | --- | --- |
| Rooted | `(a,(b,(c,(d,e))))` | 4/9, 29/30, 3/4 | replaces clade cde by bc |
| Unrooted | `(a,(b,(c,(d,(e,f)))))` | 1/2, 24/25, 4/5, 19/20 | replaces split abc given def by cd given abef |

A survival x corresponds to length −log x in coalescent units. All proper internal lengths are finite and positive. The exact [rooted](checks/rooted.json) and [unrooted](checks/certificate.json) topology laws have decisive gaps above 1/250.

If Δ is the exact modal gap, the largest open total variation ball guaranteeing the strict conclusions has radius Δ/2. The corresponding arbitrary-contamination threshold is Δ/(1+Δ). Explicit perturbations cause ties at these boundaries.

[Grafting](EXTENSIONS.md) gives open sets of examples for every rooted size at least five and unrooted size at least six. The formalization checks the finite-history calculations, sharp perturbation results, hierarchy operations and enlarged-event comparisons. [Model interpretation](docs/REPORT.md) explains the use of the continuous-time coalescent.
