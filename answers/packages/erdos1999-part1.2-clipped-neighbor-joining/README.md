# Clipped neighbor joining on uniform and Yule–Harding phylogenies

For clipped two-state distances $-\log\max(1-2\widehat p,L^{-a})$ with fixed $a>0$, let internal lengths be $c\in[\lambda,3\lambda]$ for fixed $\lambda>0$. Pendant lengths are $3\lambda$ at cherries and $\lambda$ elsewhere. Every first-join minimizer is a noncherry with probability tending to one on uniform trees when $L\ge C_\lambda\log n$ and $\log L=o(\sqrt n/\log^2 n)$. On root-suppressed Yule–Harding trees this holds for $L=\lceil n^b\rceil$ with $0<b<2c(\alpha+2)$, where $\alpha>2$ solves $\alpha\log(2e/\alpha)=1$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/erdos1999-part1.2.json) · [Sources](docs/SOURCES.md)

## Scope

This is a partial result for neighbor joining on completed matrices. It leaves open the sharp clipping thresholds, independent branch lengths and the behavior of the Agarwala fit after completion. The [literal full-distance model](../erdos1999-part1.2-random-tree-sequence-length/README.md) has a different stopping rule.

## Checks and proof map

Run `python3 -B checks/verify.py` for exact arithmetic examples. The [standalone Lean archive](palomar-random-clipped-nj.tar.gz) and [checksum](palomar-random-clipped-nj.tar.gz.sha256) contain the sources used for local verification.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/RandomClippedNJ/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/RandomClippedNJ/Solution.lean) imports [Main](lean/RandomClippedNJ/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/RandomClippedNJ/comparator.json) specifies the targets.

Lean proves the estimates for clipping, finite product laws, concentration, row and score comparisons, and the transfer to a wrong first join on finite experiments given a high-probability margin event. The manuscript supplies the graph coloring, realization of conditional centering on tree paths, topology laws, growing neighborhoods and construction of the margin event. No implementation of the full NJ iteration is assumed in the proof of the first decision.

[Defs](lean/RandomClippedNJ/Defs.lean) uses the mismatch fraction and the normalized NJ score. [Bits](lean/RandomClippedNJ/Bits.lean) defines the conditional Bernoulli product law. [Events](lean/RandomClippedNJ/Events.lean) defines the clipped input, the event that all score minimizers are noncherries and a sufficient margin event.

In `marginEvent`, `marginFailure` and `wrongLimit` the parameter `c` is the manuscript's $\lambda$. In `polynomialSeparation` it is the internal length $c$. For `wrongLimit`, $D$ represents conditional expectations of clipped distances, $u$ bounds empirical row deviations, $v$ bounds one-sided expected row gaps and $A$ is the high-probability set supplied by the tree argument. The formal probability space can be finite because a fixed leaf count and site count have finitely many topologies and binary outcomes.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `clipped_bounds` | [Clip](lean/RandomClippedNJ/Clip.lean) | Section 1, clipped errors |
| `clipped_mono` | [Clip](lean/RandomClippedNJ/Clip.lean) | Section 1, clipped errors |
| `clipped_accuracy` | [Clip](lean/RandomClippedNJ/Clip.lean) | Section 1, clipped errors |
| `separationAtScale` | [Clip](lean/RandomClippedNJ/Clip.lean) | Section 1, clipped errors |
| `separated_class_bound` | [Class](lean/RandomClippedNJ/Class.lean) | Section 2, finite row estimates |
| `terminal_error_budget` | [Class](lean/RandomClippedNJ/Class.lean) | Section 2, finite row estimates |
| `shorter_pair_wins` | [Class](lean/RandomClippedNJ/Class.lean) | Lemma 1, global row comparison |
| `failure_probability_limit` | [Class](lean/RandomClippedNJ/Class.lean) | Theorems 4 and 5, limits under union bounds |
| `binary_mgf_bound` | [Ball](lean/RandomClippedNJ/Ball.lean) | Lemma 3, moment bound |
| `favorable_gap_count` | [Ball](lean/RandomClippedNJ/Ball.lean) | Section 4, gap ordering |
| `uniform_row_window` | [Rows](lean/RandomClippedNJ/Rows.lean) | Sections 3 and 4, row tolerances |
| `yule_row_window` | [Rows](lean/RandomClippedNJ/Rows.lean) | Sections 3 and 4, row tolerances |
| `quadratic_row_window` | [Rows](lean/RandomClippedNJ/Rows.lean) | Sections 3 and 4, row tolerances |
| `localUniformWindow` | [Near](lean/RandomClippedNJ/Near.lean) | Theorem 4, local row errors |
| `polynomialSeparation` | [Near](lean/RandomClippedNJ/Near.lean) | Theorem 5, exponent margin |
| `nearbyWins` | [Compare](lean/RandomClippedNJ/Compare.lean) | Lemma 1, score comparison |
| `noCherryMinimizer` | [Compare](lean/RandomClippedNJ/Compare.lean) | Lemma 1, score comparison |
| `localRowGap` | [Compare](lean/RandomClippedNJ/Compare.lean) | Theorem 4, exceptional shell |
| `smoothingBound` | [Smooth](lean/RandomClippedNJ/Smooth.lean) | Lemma 2, covariance estimate |
| `bitLaw` | [Product](lean/RandomClippedNJ/Product.lean) | Lemma 2, bit laws and covariance identities |
| `orthogonal` | [Product](lean/RandomClippedNJ/Product.lean) | Lemma 2, bit laws and covariance identities |
| `bitShift` | [Product](lean/RandomClippedNJ/Product.lean) | Lemma 2, bit laws and covariance identities |
| `bitSwap` | [Permute](lean/RandomClippedNJ/Permute.lean) | Lemma 2, the majority group |
| `majorityEndpoint` | [Permute](lean/RandomClippedNJ/Permute.lean) | Lemma 2, the majority group |
| `terminalInfluence` | [Influence](lean/RandomClippedNJ/Influence.lean) | Lemma 2, conditional means |
| `clippedInfluence` | [Influence](lean/RandomClippedNJ/Influence.lean) | Lemma 2, conditional means |
| `fairComparison` | [Bias](lean/RandomClippedNJ/Bias.lean) | Section 2, fair comparison |
| `bitMGF` | [Concentrate](lean/RandomClippedNJ/Concentrate.lean) | Lemma 2, product concentration |
| `exponentialTail` | [Tail](lean/RandomClippedNJ/Tail.lean) | Lemma 2, exponential tails |
| `radiusTail` | [Tail](lean/RandomClippedNJ/Tail.lean) | Lemma 2, exponential tails |
| `terminalFresh` | [Order](lean/RandomClippedNJ/Order.lean) | Lemma 2, ordered exposure |
| `conditionalMGF` | [Order](lean/RandomClippedNJ/Order.lean) | Lemma 2, ordered exposure |
| `inputTail` | [Inputs](lean/RandomClippedNJ/Inputs.lean) | Lemma 2, input concentration |
| `clippedFair` | [Inputs](lean/RandomClippedNJ/Inputs.lean) | Section 2, expected clipped distances |
| `residualTail` | [Group](lean/RandomClippedNJ/Group.lean) | Lemma 2, residuals and row bound |
| `centeredRow` | [Group](lean/RandomClippedNJ/Group.lean) | Lemma 2, residuals and row bound |
| `marginFailure` | [Main](lean/RandomClippedNJ/Main.lean) | Theorems 4 and 5, transfer on the margin event |
| `wrongLimit` | [Main](lean/RandomClippedNJ/Main.lean) | Theorems 4 and 5, transfer on the margin event |
