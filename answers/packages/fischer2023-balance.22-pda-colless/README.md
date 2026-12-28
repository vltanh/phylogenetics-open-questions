# Exact Colless moments under PDA

[Read the draft paper](paper.pdf) or [open the LaTeX source](paper.tex).

For a uniformly sampled rooted binary tree on a fixed set of labelled taxa, the draft gives a single binomial sum for the expected Colless index and a nonnegative finite sum for its variance. A fixed-width recurrence computes the means for all sizes up to $n$ in $O(n)$ arithmetic operations. The paper also derives the expansion of the mean through its constant term and proves that fixed mixed moments of a class of additive tree statistics satisfy linear recurrences with polynomial coefficients.

[Colless.lean](Colless.lean) contains the machine-checked finite identities. A tree with $N$ internal vertices has $N+1$ leaves.

| Lean theorem | Statement |
| --- | --- |
| `Colless.root_formula` | Telescoping evaluation of the absolute imbalance of the root |
| `Colless.pda_law` | Equality of the score distribution for canonical unordered labelled tree codes and uniform plane shapes |
| `Colless.pda_mean` | Exact uniform labelled mean, with the binomial sum in `Colless.mu` |
| `Colless.pda_variance` | Exact uniform labelled variance, with root contributions in `Colless.noise` |

## Reproduce

Run from this directory with Lean 4.19.0 and Python 3.9 or later.

~~~sh
lake exe cache get
lake build
python3 verify.py
python3 verify.py 10
~~~

The verification checks both moments against a separate root-split recursion through 101 leaves and direct enumeration of unordered labelled topologies through eight leaves. For ten leaves, the mean is $50828/2431$ and the variance is $336597582/5909761$.

To rebuild the PDF, run each command once in order.

~~~sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The hypergeometric formula, streaming recurrence, asymptotics and higher-moment theorem are proved in the draft. Lean verification covers the finite mean, variance and labelled-to-plane distributional equivalence.
