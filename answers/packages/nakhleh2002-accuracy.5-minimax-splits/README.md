# Minimax split accuracy at a fixed phylogenetic diameter

This partial answer to [nakhleh2002-accuracy.5](../../../questions/nakhleh2002-accuracy.5.json) gives quantitative guarantees in the source's normalized split loss. For fixed diameter and any finite sample, allowing arbitrarily short positive internal edges makes minimax expected recall exactly the value of a game without data. A caterpillar prior and a random relabelling of a shape found by dynamic programming yield the same value, asymptotically `2/n²`.

A disclosed triplet family has matching exponential bounds on binomial split-error tails. In this family the relevant signal is `exp(−2λh)(1−exp(−2λf))`, with pendant length `h`, internal length `f), and equal-rates parameter `λ`. A general corrected-distance upper bound matches the family's full-recovery lower bound in a fixed-diameter regime with minimum internal edge length `f`. Fractional accuracy for general unknown backbones with a positive internal-edge lower bound remains open in this draft.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and earlier attempts](docs/SOURCES.md)
- [Exact finite checks](checks/verify.py)
- [Draft Lean statements](lean/MinimaxSplits/Main.lean) and [Palomar metadata](lean/palomar/MinimaxSplits/formalization.yaml)
- [Standalone Palomar source archive](palomar-minimax-splits.tar.gz)

The project pins Lean and Mathlib. Ten proof obligations remain unfinished. The reduction from the tree game to sequence sampling, the oracle experiment and concentration inequalities, and quartet assembly are manuscript bridges. Lean and Comparator compilation were deferred.

Luay Nakhleh, Bernard Moret, Usman Roshan, Katherine St. John, Jerry Sun and Tandy Warnow posed the question. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the mathematical draft, exact finite checks, and Lean statements.
