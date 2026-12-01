# Fitch root-state support budgets

How many times must a state occur at the tips of a complete binary tree before a character can force that state as the unique parsimonious root estimate? For an even alphabet of size $2p$, the minimum is exactly three at all integer heights $p<h\le\lfloor(3p+1)/2\rfloor$. In particular $h=p+2$ answers the source question for every $p\ge5$. The earlier support manuscript proved the three-tip interval. The general budget theorem below extends it to every alphabet and every support size. [Draft paper](paper.pdf) · [LaTeX](paper.tex) · [Herbst and Fischer, author preprint](https://arxiv.org/abs/1702.01436)

Given a budget of $k$ supporting tips, all attainable heights form an interval. The largest height $H_r(k)$ and all preceding thresholds require $O(k^2)$ arithmetic operations and $O(k)$ memory. For a fixed budget and $r=2p$, the threshold eventually grows affinely on residue classes of $p$. Its leading coefficient is the piecewise-linear interpolation of the points $(2^j,j)$. On a residue $p=s+2^{k-1}t$ with $1\le s\le2^{k-1}$, the affine formula holds for every $t\ge T=(2s+1)(k-1)+1$. Evaluating the integer recurrence at $T$ and $T+1$ determines every later threshold on the same residue.

[SupportBudgets.lean](SupportBudgets.lean) proves the dual recurrence, the equivalence with actual labelled colorings, the exact three-tip interval and the explicit witness for question herbst2017.1. It imports the forward recurrence from the sibling Fitch support project. [SmallBudgets.lean](SmallBudgets.lean) proves the first six cutoffs. [AlphabetBounds.lean](AlphabetBounds.lean), [AlphabetTails.lean](AlphabetTails.lean) and [AlphabetLimit.lean](AlphabetLimit.lean) prove the two-sided bounds, convergence, uniform cutoff and exact constancy of the residue offsets. [budgets.py](budgets.py) computes finite thresholds and affine tails using integer arithmetic. [verify.py](verify.py) compares with the forward recurrence and independent labelled-subset enumeration.

Run from this directory in a checkout of the repository.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
python3 budgets.py 10 6
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
~~~

The six cutoffs for ten states are 0, 5, 8, 10, 12 and 13. Each is the largest height where the corresponding support budget, one through six, can suffice.
