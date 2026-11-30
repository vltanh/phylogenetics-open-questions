# Which coalescent-history counts occur for caterpillars?

**Catalogue question himwich2020.1: every positive integer occurs.** A count of $t$ histories can always be realized with $t+1$ taxa. For a fixed number $n$ of taxa, the project computes the least order $ν(t)$ and constructs a labelled gene caterpillar with exactly $t$ histories whenever $n≥ν(t)$. For example, eight histories first occur at nine taxa, even though an eight-taxon pair can have as many as 429 histories. [Draft paper](paper.pdf) · [LaTeX source](paper.tex) · [Himwich and Rosenberg’s question](https://doi.org/10.1016/j.aam.2019.101939)

The species caterpillar has cherry 0,1 and then attaches labels 2 through $n-1$ in order. The largest label in each initial segment of a gene order determines a Ferrers diagram. Each history corresponds to a subdiagram. The inverse search enumerates diagrams with at most the requested number of subdiagrams and records the least staircase that contains each one. It computes all thresholds through $T$ in $O(T^{7/2}\operatorname{polylog}(T+2))$ bit operations.

The paper also gives the exact number of gene trees with $t$ histories at each $n$. For a uniformly chosen labelled gene caterpillar and a fixed species caterpillar, the probability of exactly one history is $2/n$. For fixed $t>1$, the leading probability is $2R(t)/n^2$, where $R(t)$ counts the ordered positive solutions of $\binom{a+b}{a}=t$.

## Use

From this directory, run

```sh
python3 spectrum.py --through 100
python3 spectrum.py --taxa 8
python3 verify.py
lake exe cache get Mathlib.Tactic
lake build
```

The first command prints the requested count, its minimum number of taxa, and one gene-leaf order. The second prints each attainable count and its multiplicity among all labelled gene caterpillars on the given labels. Swapping the first two leaves of an order represents the same tree. Two passes of `pdflatex paper.tex` rebuild the paper.

## Verification

Lean proves that every gene order determines a staircase diagram, every staircase diagram comes from an actual permutation of the labels, and the histories are in bijection with its subdiagrams. The theorem `unrestricted_iff` proves the positive-integer result. The row recurrence computes the cardinality of the history type, and `corner_weight_le` justifies pruning by the product of the corner-block counts. The search complexity, topology multiplicities, and large-$n$ probabilities are proved in the paper. [History bijection and spectrum](HistorySpectrum.lean) · [Counting and pruning](CornerCount.lean)

The checker enumerates all labelled gene trees through eight taxa with a separate species-edge assignment calculation. It checks every inverse witness through $t=500$ and compares the minimum-order decisions with independent staircase enumeration through twelve taxa. [Solver](spectrum.py) · [Checker](verify.py)
