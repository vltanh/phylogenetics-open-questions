# Greedy split consensus can fail outside the anomaly zone

**Question `allman2018-splits.1`: negative answer for unrooted gene trees.**
The six-taxon caterpillar `(a,(b,(c,(d,(e,f)))))`, with internal survival
probabilities `(1/2,24/25,4/5,19/20)` from `ef` upward, has a uniquely most
probable matching unrooted gene tree. Greedy split consensus nevertheless
returns the three-cherry tree with cherries `ef`, `ab`, and `cd`.

- Matching probability: `0.06458531068743882`.
- Largest competing topology: `0.06029809175706790`.
- The modal gap and every decisive greedy comparison exceed `1/250`.
- Coordinate errors at most `1/1000` preserve both conclusions.
- [EXTENSIONS.md](EXTENSIONS.md) gives a hand proof for every number of taxa
  `n >= 6`, using finite positive lengths. Its tree/MSC coupling is not formalized.

[Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) ·
[Lean source](lean/GreedyAnomaly/Main.lean) · [Exact certificate](checks/certificate.json)

## Verification status

Two exact rational Python algorithms independently agree on **all 105** unrooted
gene-topology probabilities. The source-level Lean merger recurrence was also
reproduced independently in Python. These are computational checks of the
mathematics, not Lean kernel verification.

The complete Lean draft has **not been compiled or kernel checked**, as allowed
by the request. `computed_rows` uses kernel `decide` to connect the generated
MSC law to the explicit table; its runtime has not been measured. There are no
`sorry`, `admit`, `axiom`, or `native_decide` commands in implementation or Solution
files. Only the standalone Challenge has intentional theorem holes.

The Lean probability model is the finite sum over all ordered pair histories,
with the classical exponential pure-death weights. The continuous-time process
derivation is supplied in the paper. No generic stochastic MSC construction or
general phylogenetic-tree library is claimed as formalized.

| Paper result | Lean declaration |
| --- | --- |
| All 105 topology probabilities from the merger recursion | `computed_rows` |
| Universe sizes and normalized positive law | `universe_counts`, `msc_probability_law` |
| Exact extremal probabilities, modal gap, and final split gap | `exact_comparison_data` |
| Theorem 1: unique mode and incorrect strict greedy output | `six_taxon_counterexample` |
| Theorem 2: perturbation stability | `margin_survives`, `robust_mode`, `robust_split_order` |
| Theorem 3: contamination bound | `contamination_bound` |

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GreedyAnomaly/comparator.json
```

The first two commands were run successfully. The remaining commands are pending
validation; the package is prepared for those submission checks. Lean and Mathlib
are pinned at `v4.37.0-rc1`. Rebuild the PDF with two runs of `pdflatex paper.tex`
from `docs/`.

## Palomar package

Project path: `allman2018-splits.1-greedy-outside-anomaly/lean`.
Files: standalone Challenge, separate Solution, Comparator configuration,
`formalization.yaml`, exact shared-definition synchronization, and axiom-audit
script. No submission has been sent. The challenge concerns the exact finite
model and robustness results, not the hand-only arbitrary-taxon extension.

## Scope and provenance

The root-clade analogue remains open here. This draft does not classify the full
boundary of the greedy or anomaly zones. The original question is in
[Allman, Degnan and Rhodes (2018), Section 3](https://doi.org/10.1007/s11538-017-0363-5).
The probability-history method is classical
[Degnan and Salter (2005)](https://doi.org/10.1111/j.0014-3820.2005.tb00891.x).
The original question and relevant primary literature were checked; the search
found no previous resolution, which is not a guarantee of novelty.

The-Anh Vu-Le directed the work. OpenAI Codex prepared the result, source code,
proof drafts, exact computational checks, and manuscript. Human review,
compilation, the axiom audit, and Comparator remain necessary before claiming a
kernel-verified formalization. Apache-2.0, under the repository license.
