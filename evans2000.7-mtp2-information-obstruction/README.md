# Positive dependence does not force information subadditivity

**Catalogue question: `evans2000.7`. Status: Partial.**

Evans, Kenyon, Peres and Schulman (2000, Section 9) ask for natural assumptions
implying `I(X;Y₁,…,Yₘ) ≤ Σⱼ I(X;Yⱼ)`. This package excludes a broad candidate
class: even strictly positive MTP2 laws with uniform binary marginals, full
exchangeability, and simultaneous bit-flip symmetry can violate that inequality
by an arbitrarily large factor.

This is a negative result about sufficient assumptions. The original broad
question remains open. It does **not** settle the separate fixed-graph,
pairwise-ferromagnetic-Ising question `evans2000.6`.

## Results

For `m ≥ 1`, give the two constant `(m+1)`-bit words weight 2 and every other
word weight 1, then normalize by `2^(m+1)+2`. Set `D = 2^m+1` and
`C = log(32/27)`. The first bit is `X`; the remaining bits are the observations.

- The law is normalized, strictly positive, MTP2, exchangeable, and bit-flip
  symmetric.
- Its joint information is exactly `C/D`.
- Each individual information is exactly
  `F(1/D)`, where `F(t) = ((1+t)/2)log(1+t)+((1−t)/2)log(1−t)`.
- The joint information divided by the sum of individual informations is at
  least `5D/(32m)`. No constant independent of dimension can repair the proposed
  inequality for this class.
- At `m=3`, the gap is
  `(51 log 3 − 46 log 2 − 15 log 5)/9 > 0`, certified by the exact integer
  inequality `3^51 > 2^46·5^15`.

The total joint information in this family tends to zero. The ratio result is
not a claim of nonvanishing reconstruction advantage.

## Files and formal scope

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf) | Complete mathematical draft and limitations |
| [docs/paper.tex](docs/paper.tex) | Reproducible manuscript source |
| [lean/MTP2Information/Defs.lean](lean/MTP2Information/Defs.lean) | Explicit finite law, all coordinate marginals, Shannon information |
| [lean/MTP2Information/Law.lean](lean/MTP2Information/Law.lean) | Normalization, positivity, MTP2, symmetries, split-coordinate identification |
| [lean/MTP2Information/Information.lean](lean/MTP2Information/Information.lean) | Marginal summation, information identities, logarithmic bounds |
| [lean/MTP2Information/Main.lean](lean/MTP2Information/Main.lean) | Integer certificate, four-bit violation, unbounded amplification |
| [lean/palomar/MTP2Information](lean/palomar/MTP2Information) | Independent Challenge, Solution, Comparator configuration, v0.4 metadata |
| [checks/verify.py](checks/verify.py) | Exact rational finite checks and high-precision formula cross-checks |
| [audit/literature.md](audit/literature.md) | Prior-work search, distinctions, and novelty limits |
| [audit/question.json](audit/question.json) | Original catalogue entry |

The Lean draft proves the stated information formulas from finite probability
sums. It does not assume the entropy calculation, MTP2 property, or obstruction
as hypotheses. Each actual observation-coordinate marginal is computed, so the
sum of singleton informations is not an abstract surrogate.

**Verification status:** mathematically reviewed and source-reviewed against
the pinned Mathlib sources; **not compiled or kernel-checked**. No Lean build or
Comparator success is claimed. The development and Solution have no `sorry` or
added axioms. Six intentional theorem placeholders occur only in the independent
Challenge. Kernel and Comparator validation remain necessary before claiming a
verified formalization. The standard FKG interpretation is a cited background
fact, not a formalized theorem in this package.

Lean's general information parameter `n` means `n+1` observations. Thus the
four-bit counterexample is `jointInfo 3` versus `allSinglesInfo 2`.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MTP2Information/comparator.json
```

The last four Lean commands are supplied for the future verification step;
they were not run. Lean and Mathlib are pinned at `v4.37.0-rc1`, using the
reference layout from `fischer2025-perfect.3-fixing-taxon-extremum`.

## Prior work and remaining work

Conditional independence given the target was already recorded in the source
paper and is not a new contribution. Abbe–Boix-Adserà's 2018/2019 work gives
important synchronization and chi-squared-information extensions; these are
different from the present fixed-law Shannon question. The targeted search
found no earlier statement of the exact counterexample and exponential ratio,
but it cannot establish novelty conclusively.

The remaining mathematical task is to find structural sufficient hypotheses
beyond conditional independence and the original tree setting. MTP2 and the
symmetries above are insufficient. The remaining formal task is to compile,
repair any elaboration issues, run the axiom audit, and run the independent
Comparator. No Palomar submission has been made.
