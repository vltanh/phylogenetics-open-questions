# Unequal sampling creates three-species MDC anomalies

**Question** `joly2009.4` (Joly–Bruneau 2009). A partial answer for rooted MDC
with sampling counts `(m,1,1)`, with kernel-verified finite results.

Adding one sample can turn a uniquely correct population MDC estimate into a
uniquely incorrect one. For the species tree `((A,B),C)`, let
`a=exp(-terminal A length)` and `x=exp(-internal AB length)`.

With one sample per species, AB is uniquely optimal for every positive internal
length. With **two A samples and one each from B,C**, the exact score contrast is

`F(AB)-F(BC) = x-1 + a*x*(3+4*x^2)/18`.

The third candidate AC always has larger cost than AB. Therefore the displayed
strict inequality `F(AB)-F(BC)>0` is the **complete anomaly zone** for this sampling
scheme. For every finite A terminal length there is a unique critical internal
length. Longer internal branches restore the true optimum.

At `a=1/2`, `x=9/10`, the reduced expected costs are

| Sampling | AB (true) | BC | AC |
|---|---:|---:|---:|
| `(1,1,1)` | `3/5` | `7/10` | `7/10` |
| `(2,1,1)` | `3243/4000` | `3019/4000` | `23/24` |

The incorrect tree wins by **`7/125`**. All branch lengths can be positive and
finite. Terminal-species contributions common to all candidates are omitted.

## Arbitrary sample counts

The [extension note](EXTENSIONS.md) gives a complete hand proof for **every
`m>=2` and every finite A terminal length**: there is one positive internal
threshold, below which BC uniquely wins and above which AB uniquely wins.
It derives an exact count-process formula and a usable evaluator with **O(m^3)
rational arithmetic operations and O(m^2) working storage**. Equal dense sampling
of all species and arbitrary sampling vectors remain open here.

Lean proves an arbitrary-m positive-parameter existence theorem for
that explicit count expression. Its genealogy-to-count interpretation and the
full fixed-terminal continuous-time threshold argument are hand mathematics.

## Files and reproduction

- [Paper source](docs/paper.tex) and [rendered paper](docs/paper.pdf).
- [Generated merger model](lean/MultisampleAnomaly/Defs.lean),
  [phase proofs](lean/MultisampleAnomaly/Main.lean), and
  [arbitrary-count certificates](lean/MultisampleAnomaly/Counts.lean).
- [Palomar package](lean/palomar/MultisampleAnomaly/): 18 matching Challenge and
  Solution statements, metadata, Comparator configuration, and audit entry point.
- [Exact evaluator](checks/anomaly.py), [independent forest oracle](checks/forest_oracle.py),
  and [recorded checks](checks/results.json).

```sh
python3 checks/verify.py
python3 checks/anomaly.py --copies 10 --terminal-survival 1/2 --internal-survival 9/10 --threshold-bits 20
python3 lean/scripts/check_package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MultisampleAnomaly/comparator.json
```

The independent Python checks, pinned Lean build, and declaration axiom audit
passed. Comparator replay verified all 18 targets in Lean and Nanoda using
exported environments from the shared dependency cache. The standalone Challenge
has 18 intentional placeholders. The manuscript and PDF record the initial source
audit. Lean and Mathlib are pinned to `v4.37.0-rc1`.

## Attribution and scope

Joly–Bruneau's discussion motivates the sampling question, but their simulations
use unrooted gene-tree searches. This package addresses **ordinary rooted MDC**,
not their full simulation protocol or mode-based multi-labeled gene-tree anomalies.
The two-copy calculation is closely related to Than–Rosenberg's existing
four-lineage MDC formulas, which are credited rather than claimed as a newly
discovered quartet distribution. The uniform count reduction and complete
`(m,1,1)` threshold classification are the further research claims.

The-Anh Vu-Le directed the work; OpenAI Codex prepared the research draft, code,
and checks. Independent human review and exhaustive novelty assessment remain
outstanding. The package has not been submitted to Palomar.
