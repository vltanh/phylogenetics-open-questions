# Exact singleton refinement for residue-annotated sum-of-pairs alignment

The singleton update optimizes one fixed weighted sum-of-pairs objective with divergence-dependent substitution matrices, site-specific substitution terms and position- and residue-specific gap opening and extension costs. Scores use residue coordinates and gap runs in projected pair alignments after removing double-gap columns. The monotonicity result holds for fixed weights and annotations. [Gotoh (1996), p. 825 and pp. 833–834](https://doi.org/10.1006/jmbi.1996.0679).

For a query of length $m$ and a fixed profile with $r$ rows and width $L$, the algorithm finds the exact reinsertion in $O((r+1)(L+1)(m+1)\log(L+2))$ arithmetic operations. It stores the scores of previous query-step candidates by profile position and applies gap opening charges to intervals of those positions. Strict score improvement gives termination at a singleton-neighborhood optimum. Structural alignment accuracy depends on the supplied scores. The worked example shows how the terms can change the recovered correspondence. [Kececioglu and Zhang (1998), §3.2 and Theorem 3](https://doi.org/10.1007/BFb0030790), [Kececioglu, Kim and Wheeler (2010), §5.2 and Figures 3–4](https://doi.org/10.1089/cmb.2009.0222).

In Kececioglu, Kim and Wheeler's Opal experiments, predicted structure modifies substitutions and gaps. Mixed-context gap costs use the insertion boundary for opening and the deleted positions for extension. The experiments use BLOSUM62 throughout. [Kececioglu, Kim and Wheeler (2010), Eqs. (4)–(6) and Section 5.2](https://doi.org/10.1089/cmb.2009.0222).

## Files and checks

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Reference implementation](code/refinement.py). Supply each unordered pair's model in row-index order. The model consists of a substitution function and two gap functions, called on the coordinates of the residues consumed after the current column, with a weight. Each gap function returns its opening penalty and its per-residue extension penalty. The implementation uses Python 3.10 or newer and exact integer or standard-library rational arithmetic.
- [Executable checks](checks/verify.py) and [independent checks](checks/independent.py). They compare synthetic reinsertions against exhaustive feasible placements, check refinement against the fixed objective, and exercise the range tree and traceback.
- [Lean proofs](lean/AnnotatedWSP/Results.lean), [claim map](docs/CLAIM_MAP.md) and [standalone Palomar archive](palomar-source.zip). Lean verifies the scalar recurrence and fixed-score singleton local optimality. The manuscript analyzes the range-tree implementation and its complexity.

```sh
python checks/verify.py
python checks/independent.py
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
```

[Credits](docs/CREDITS.md).
