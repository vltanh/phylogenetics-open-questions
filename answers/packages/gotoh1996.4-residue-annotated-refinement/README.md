# Exact singleton refinement for residue-annotated sum-of-pairs alignment

This package addresses [gotoh1996.4](../../../questions/gotoh1996.4.json). It optimizes one fixed weighted sum-of-pairs objective with divergence-dependent substitution matrices, site-specific substitution terms and position- and residue-specific gap opening and extension costs. Scores use residue coordinates and gap runs in projected pair alignments after removing double-gap columns. Re-estimating weights or annotations defines a new objective and is outside the monotonicity result. [Gotoh (1996), p. 825 and pp. 833–834](https://doi.org/10.1006/jmbi.1996.0679).

For a query of length $m$ and a fixed profile with $r$ rows and width $L$, the algorithm finds the exact reinsertion in $O((r+1)(L+1)(m+1)\log(L+2))$ arithmetic operations. It stores the scores of previous query-step candidates by profile position and applies gap opening charges to intervals of those positions. Strict score improvement gives termination at a singleton-neighborhood optimum. Structural alignment accuracy depends on the supplied scores. The worked example shows how the terms can change the recovered correspondence. [Kececioglu and Zhang (1998), §3.2 and Theorem 3](https://doi.org/10.1007/BFb0030790), [Kececioglu, Kim and Wheeler (2010), §5.2 and Figures 3–4](https://doi.org/10.1089/cmb.2009.0222).

The latter Opal study shows benchmark improvements with structure-dependent gap and substitution modifiers, a fixed BLOSUM62 base matrix and a gap model that can use the maximum annotation over a whole gap run. The draft treats general residue-coordinate costs payable at the opening or at each extension. [Kececioglu, Kim and Wheeler (2010), §§2 and 5.2](https://doi.org/10.1089/cmb.2009.0222).

## Files and checks

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Reference implementation](code/refinement.py). Supply each unordered pair's model in row-index order. The model consists of a substitution function and two gap functions, called on the coordinates of the residues consumed after the current column, with a weight. Each gap function returns its opening penalty and its per-residue extension penalty. The implementation uses Python 3.10 or newer and exact integer or standard-library rational arithmetic.
- [Executable checks](checks/verify.py). They compare 2,230 singleton problems against 83,542 legal paths, check 128 full refinements for score monotonicity and local optimality, and exercise the worked example.
- [Draft Lean statements](lean/AnnotatedWSP/Results.lean) and [standalone Palomar source](lean/palomar/AnnotatedWSP/). The draft states the correctness of the scalar recurrence whose range updates are run in Python. The operation count and segment tree representation are in the manuscript. All nine Lean proof bodies remain unfinished. Compilation is deferred. [Credits](docs/CREDITS.md).

Run the checks from the package directory with the command below.

~~~sh
python checks/verify.py
~~~
