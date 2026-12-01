# Counting the rooted tree shapes of maximum B₂ entropy

**Claimed** for both parts of `fischer2023-balance.19`. For unrestricted degrees, the maximizing shapes coincide with the unit-leaf “orderless same-trees” that Gus Wiseman counted in 2017. His divisor recurrence therefore answers the survey's first question. The paper refines the count by height and proves that every height from one through the number of prime factors of the leaf count, counted with multiplicity, occurs when there is more than one leaf. [A289079](https://oeis.org/A289079) · [Survey, Chapter 11, p. 121](https://doi.org/10.1007/978-3-031-39800-1_11)

For binary trees, the paper gives a nonrecursive finite sum using the positions where marked leaves in a perfect tree first separate. This is the same binary enumeration as the Sackin-minimum problem. The full proof is included here. [Companion PR #602](https://github.com/vltanh/phylogenetics-open-questions/pull/602) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

Run `python -B checks/verify.py` from this directory. The independent tests evaluated all 32,516 arbitrary shapes through twelve leaves and all 100,409 binary shapes through eighteen leaves. They also compared the finite-difference evaluator with direct matrix and permutation enumeration for up to four marks. The [calculator](checks/counts.py) supports arbitrary counts with an optional height cutoff and the binary count.

The Lean draft has 14 targets and 13 explicit proof holes. The remaining proof script has yet to be compiled. The [audit](docs/REPORT.md) maps the manuscript to the draft and lists the checks performed. [Lean code](lean/B2Max/Results.lean) · [Palomar sources](lean/palomar/B2Max/)
