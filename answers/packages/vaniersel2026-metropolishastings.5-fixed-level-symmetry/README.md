# Internal symmetry in random phylogenetic networks of fixed level

[Draft paper](paper.pdf) · [LaTeX source](paper.tex)

Catalogue question vaniersel2026-metropolishastings.5 asks how often binary networks have an internal symmetry fixing every named leaf. This note samples uniformly from Stufler's finite class of simple rooted networks on \(n\) labelled leaves. The level is at most a fixed \(L\), every nontrivial block has at least two outgoing bridges, and the total reticulation number varies.

At level at most one every network is rigid. For each fixed \(L\ge2\), rigidity has probability asymptotic to \(C_L q_L^n\), where \(0<q_L<1\). The logarithm to base two of the group order has positive linear mean and variance, a Gaussian limit, and exponentially small probabilities of deviations of order \(n\). The same asymptotic laws hold if the maximum level is required to equal \(L\).

At level two the group is a product of one cyclic group of order two for each crossed-cherry head. Given a plane decomposition tree with \(j\) binary vertices, this number has the binomial distribution with \(j\) trials and success probability \(1/18\). The rigidity base is \(0.9587446820\ldots\), the slope of the mean is \(0.0414882118\ldots\), and the slope of the variance is \(0.0402189920\ldots\). Exact finite counts give probability \(0.5559337\) of a nontrivial symmetry at 20 leaves.

Batle already gives a leading probability \(r(r-1)/(4n^3)\) at fixed total reticulation number \(r\ge2\) and in a specified slowly growing range. Bienvenu and Steel's pattern law already implies qualitative prevalence in the finite fixed-level class. This note quantifies the rigidity rate and the distribution of the full group order. The conjecture about fixed \(n\) and unrestricted \(r\to\infty\) remains open. [Batle](https://arxiv.org/abs/2610.03856) · [Bienvenu and Steel](https://doi.org/10.1007/s11538-024-01316-x) · [Original question, §4.1](https://arxiv.org/abs/2608.12430)

## Reproduction

From this directory, use the pinned Lean and Mathlib with the Python standard library.

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

The checker computes all level-two rank distributions through 20 leaves with integer arithmetic. It compares the first six totals with Bouvel, Gambette and Mansouri's published counts and the highest-rank count with the labelled binary-tree count. Rational bisection and endpoint arithmetic enclose both critical points, both radii, the rigidity base and the mean and variance slopes. [Published enumeration, Theorem 7.1](https://arxiv.org/abs/1909.10460v3)

To check the authors' actual DOT graphs, supply their source archive. The checker enumerates every permitted relabelling of each of the 18 two-leaf networks, verifies their distinctness and identifies graph 18 as the sole symmetric topology.

~~~sh
curl -fsSL https://arxiv.org/src/1909.10460v3 -o /tmp/bgm-source.tar.gz
python3 verify.py --source-archive /tmp/bgm-source.tar.gz
~~~

Rebuild the PDF with two runs of `pdflatex -halt-on-error paper.tex`.

## Formal coverage

| Module | Verified claims |
| --- | --- |
| [SymmetryFrequency.lean](SymmetryFrequency.lean) | Characterizes every root- and leaf-fixing map on the seven vertices of the crossed cherry. Counts simultaneous choices of local maps on a decorated tree. Establishes the product-order and additive-exponent identities, the critical-radius gap upon removing a quadratic head, and the finite tilted-count inequality. |
| [LevelTwo.lean](LevelTwo.lean) | `skeleton_enumerator` proves the exact polynomial for \(j\) choices of binary heads. `skeleton_count` proves the number with exponent \(r\) is \(\binom{j}{r}17^{j-r}\), including all boundary cases. The identification of one of the 18 heads as marked is the graph-enumeration input. |
| [Concentration.lean](Concentration.lean) | `rigidity_asymptotic` obtains the exact probability ratio from the two coefficient transfer limits. `concentration_from_transfer` proves exponentially decaying two-sided tails from the normalized moment-generating limit and its differentiable exponent. The level-two critical derivative and logarithmic mean-slope calculation are also proved. |

The manuscript proves the graph-to-head reduction and establishes the analytic hypotheses from the head series. The full analytic singularity schema, the Gaussian limit theorem, Stufler's decomposition and Batle's local classification are outside this Lean project. The [decomposition](../vaniersel2026-metropolishastings.1-network-symmetry-counting/Decomposition.lean) in the companion package vaniersel2026-metropolishastings.1-network-symmetry-counting formalizes restriction and gluing on a partition with invariant components and fixed bridge endpoints.
