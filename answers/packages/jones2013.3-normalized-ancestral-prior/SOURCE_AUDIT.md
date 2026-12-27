# Source and prior-work audit

Audit completed 2026-11-29. This is a scoped literature and repository search, not
a proof that no related construction exists. The exact source boundaries below
govern all novelty language in the paper and proposed PR.

## Repository gate

The coordinating audit inspected the repository at initial main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 308 initially advertised remote refs,
and 286 initially visible PRs. A pre-push refresh inspected 363 refs and all 328
PRs, including 42 newly visible PRs. Neither exact question identifier matched a
previous directory or PR. The machine-readable snapshot is
`checks/repository_audit.json`. Existing catalogue entries are not previous
solution attempts.

## Literature and implementation

| Source | What was checked | Consequence |
|---|---|---|
| Jones, Sagitov, Oxelman (2013), [doi:10.1093/sysbio/syt012](https://doi.org/10.1093/sysbio/syt012); [full preprint](https://arxiv.org/pdf/1208.3606) | Original discussion and trees-with-legs model | The target is dimension-comparable priors for allopolyploid networks, including donor lineages without observed present-day relatives. |
| Jones (2017), [doi:10.1101/129361](https://doi.org/10.1101/129361) | Catalogue source statement and published implementation; direct preprint full text was access-blocked | The repeated question concerns the experimental prior and reversible jumps; no separate novelty claim is made for this question. |
| [BEAST `AlloppNetworkPrior.java`](https://github.com/beast-dev/beast-mcmc/blob/1d463b07feb41afcb722aa1edcb8b3c0beb8026d/src/dr/evomodel/alloppnet/speciation/AlloppNetworkPrior.java) | Full primary source at immutable commit `1d463b07feb41afcb722aa1edcb8b3c0beb8026d`; `loglikelihoodEvents`, `numHybsLogL` | The implementation already identifies the three backward event types. It sums exponential log densities of absolute event heights and uses an explicitly experimental count factor. Our competing waiting-time construction is a substitute prior; we do not claim to prove that code's prior improper or to have normalized its existing density. |
| [BEAST `AlloppDiploidHistory.java`](https://github.com/beast-dev/beast-mcmc/blob/1d463b07feb41afcb722aa1edcb8b3c0beb8026d/src/dr/evomodel/alloppnet/speciation/AlloppDiploidHistory.java) | Full primary source; `diphistOK`, donor-foot representation, `diprootisroot` | Sibling paired donor feet are not excluded by the validator. The optional sampled-diploid root condition is an additional restriction and is not imposed by this package. We do not assert a formal equivalence to every software state. |
| Jones author notes, [2011](https://www.indriid.com/workingnotes2011.html), [2012](https://www.indriid.com/workingnotes2012.html), [2013](https://www.indriid.com/workingnotes2013.html) | Search-indexed note titles and snippets; live-site/full-note access incomplete. The 2011 [prior note](https://citeseerx.ist.psu.edu/document?doi=341b969fc01f8c89fea575d3b803a5071aab3832&repid=rep1&type=pdf) proposes diploid birth–death, successful hybrids, tetraploid birth–death. Later notes describe prior programming and reversible-jump moves. | The event decomposition, motivation, and existing implementation are prior art. We do not treat inaccessible working notes as evidence that the original issue was settled. |
| Zhang, Ogilvie, Drummond, Stadler (2018), [doi:10.1093/molbev/msx307](https://doi.org/10.1093/molbev/msx307); [primary full text](https://academic.oup.com/mbe/article/35/2/504/4705834) | Forward birth–hybridization network prior | Normalized priors for homoploid networks already exist. That related subcase is answered in the literature and is not a new result here. |
| Bartoszek, Jones, Oxelman, Sagitov (2013), [doi:10.1016/j.jtbi.2013.01.001](https://doi.org/10.1016/j.jtbi.2013.01.001); [arXiv:1209.1494](https://arxiv.org/abs/1209.1494) | Yule process with Poisson hybridizations and single-event conditioning | Conditional process-based network priors and hybridization-count calculations are established prior art. |
| Ewens (1972), [doi:10.1016/0040-5809(72)90035-4](https://doi.org/10.1016/0040-5809(72)90035-4); Griffiths and Lessard (2005), *Theoretical Population Biology* 68, 167–177 | Sampling formula and killed-coalescent mechanism | The origin-count distribution and Bernoulli product are classical. The paper credits them and proves their exact occurrence in the present finite network construction. |
| May and Rothfels (2026), [doi:10.64898/2026.09.11.750987](https://doi.org/10.64898/2026.09.11.750987); [indexed abstract](https://sciety.org/articles/activity/10.64898/2026.09.11.750987) | Title/abstract found; full manuscript inaccessible in this audit. The catalogue describes its allopolyploid density as approximate. | This is close prior art requiring full-text review before a novelty/priority claim. We do not assert that its detailed results differ from ours based on the abstract alone. |

Searches combined the question identifiers, article titles, AlloppNET, normalized
network prior, reversible jump, allopolyploid birth–death, backward coalescent
hybridization, and Ewens/killed coalescent. Primary papers and source code were used
where available. Search snippets and inaccessible manuscripts are distinguished
from reviewed full text.

## What is being advanced

The package provides one explicit exact ancestral law on the stated chart. It
connects actual finite indexed histories, state-dependent waiting clocks, all
hybrid-count classes, parent-orientation multiplicities, and supported count
recalibration. Its usefulness is an evaluable cross-dimensional density with known
constants. Classical probability identities and the old event decomposition are
not claimed as discoveries.

The broader birth–death analogue intended by the original authors remains
unresolved here. In particular, the package does not establish forward biological
adequacy, an extinction/sampling extension, a general network-storage equivalence,
or working AlloppNET reversible-jump posterior software. Its status remains
**Partial**, including in the PR.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
