# A sharp pendant-group reduction for minimum quartet inconsistency

**Claimed extension for `gramm2001.5`; all ten original Lean targets verified.** Certified pendant groups in a complete quartet table collapse to an exact product-weighted quotient. Keeping any `min(m,k+1)` members of a group of size `m` preserves the optimum capped at `k+1`. The cutoff is sharp for every positive `k`, including deletion of every member of the constructed group.

The historical kernel question already has a complete published answer: [Wu, You and Lin (2006), Theorem 2.4](https://doi.org/10.1016/j.ipl.2006.05.013) supplies exact polynomial reconstruction for every fixed linear error budget. Applying it above a parameter-dependent size cutoff gives a polynomial kernel. The full published proof was reviewed. Our additional certified-group quotient, arbitrary-member deletion and sharpness results remain unpublished **Claimed** work. Machine verification does not change that literature status.

[Paper PDF](docs/paper.pdf) · [Source/model audit](docs/AUDIT.md) · [Credits](docs/CREDITS.md) · [Machine receipt](checks/kernel-verification.json)

| Paper result | Original Lean targets | Status |
| --- | --- | --- |
| Oracle to kernel | `kernel_correct` | Proved with the original explicit oracle hypothesis |
| Candidate coverage | `recognition` | Proved from an actual certified rooted tree |
| Exact weighted quotient | `graft_score`, `quotient_value` | Proved in both directions with concrete grafting and restriction |
| Universal deletion and sharpness | `min_mul_cap`, `cap_product`, `cap_sum`, `deletion`, `sharp_words`, `sharp_threshold` | Proved, including arbitrary `k>0` and every deletion |

Lean is pinned to `v4.37.0-rc1`; Mathlib is pinned in the manifest to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Full build, all ten target axiom audits, the whole-library audit of **741 declarations**, and **both NanoDa and Lean default-kernel replays** pass. The solution has no admissions, custom axioms or `native_decide`; only the independent Challenge contains its ten intended placeholders. All proof dependencies use only `propext`, `Classical.choice` and `Quot.sound`.

The proof follows the paper's root-side recognition, grafting, finite averaging and capped-weight arguments. The finite sharpness classification is checked over every original five-taxon `Tree`, using a proved complete enumerator rather than assuming the list of 15 unrooted profiles. All original definition expressions and target statements are preserved; elaboration repairs and the formalization boundary are recorded in the [audit](docs/AUDIT.md).

Run the checks from this directory:

```sh
python3 -B checks/verify.py
python3 -B checks/independent_verify.py
python3 -m pip install -r checks/requirements.txt
python3 checks/source_audit.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 ../checks/route_check.py check ../docs/paper_routes.tsv --deps .lake/route_deps.tsv
lake env lake comparator --config=palomar/PendantKernel/comparator.json
```

The independent graph/distance checker regenerates all 945 seven-taxon trees and 33,075 quartet observations. It checks all 81 private partner words, 162 exact quotients and 891 capped comparisons covering every retained subset in its small instances. These executable checks corroborate the generic Lean theorems.

`checks/modules.py` implements candidate discovery, certificate checking, unweighted reduction and weighted quotient construction. The polynomial-time oracle used by the separate historical kernel is supplied by the cited literature; its runtime and the paper's recognition/reconstruction complexity are outside the original ten Lean targets. Optimizer lifting is the paper's mathematical consequence of quotient equality and attaining grafts. The original tree model represents all taxa explicitly as a rooted binary tree; quartet display is independent of the selected root edge.

[Challenge](lean/palomar/PendantKernel/Challenge.lean) · [Solution](lean/palomar/PendantKernel/Solution.lean) · [Metadata](lean/palomar/PendantKernel/formalization.yaml) · [Portable archive](submission.zip)

Prepared and checked with OpenAI Codex agents; no human peer review or author endorsement is claimed.
