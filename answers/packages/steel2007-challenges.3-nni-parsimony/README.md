# A sharp threshold for local maximum parsimony on equal-edge binary trees

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean targets](lean/palomar/Parsimony/Solution.lean) · [Rational checks](checks/verify.py)

Under the binary symmetric model the sharp common flip probability for strict expected preference over every NNI on every finite tree is p∗ in (0.116412549225, 0.116412549226). The endpoint is included. Every fixed p in (0,p∗) gives a positive uniform gap and a logarithmic local sample bound. For p∗ < p < 1/2 an NNI can strictly improve the expected score. For variable probabilities in [u,P] with u > 0, P ≤ 1/64 and 16P² ≤ u, an NNI at an edge of flip probability q has expected gap at least q/2 and the simultaneous error probability on m sites is at most 2(n−3) exp(−mu/8).

The threshold is a flip probability. In expected substitutions it is about 0.13252023515 per edge. In particular, every common length in (0, 0.1] gives strict local preference.

## Scope

[Steel’s PC2](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf#page=3) asks about the global maximum-parsimony estimator. Both the [sequence length question](../../../questions/steel2007-challenges.3.json) and the [equal-edge question](../../../questions/steel2007-challenges.4.json) have partial answers here. A tree can have more distant competitors even if all its immediate neighbours lose.

[Steel’s thesis, Corollary 7.29](https://mro.massey.ac.nz/server/api/core/bitstreams/3b02d86e-c511-48a1-9f44-bba96d6a7f81/content#page=153) gives the upper obstruction. The matching lower bound uses a triangle that bounds the singleton probability and the excess of correct over wrong singleton messages. The lower bias bound is strict at every finite depth. The polynomial in Theorem 4 identifies when this suffices at every NNI.

## Lean correspondence

Lean proves the local score identity, the variable-edge and interval estimates, the equal-edge criterion, the threshold bracket, strict preference at the endpoint, a uniform subcritical tail and finite improving witnesses above the threshold. The whole-tree reduction to fringe views, the union bound over the tree, the statistical interpretation and the numerical depth example are outside the registered statements.

In [Defs.lean](lean/Parsimony/Defs.lean), an `EdgeView` lists the fringes around a central edge. `site` uses state-flip symmetry to fix the left bit to zero. It draws the central flip and the fringe outcomes, then returns the difference of the Fitch scores for the splits 13|24 and 12|34. Exchanging the right fringes gives the other comparison. `bad` includes ties. `witness` joins tips and complete fringes in alternating order. `Region` is the exact algebraic criterion of Theorem 4.

| Declaration | Manuscript |
|---|---|
| `localFormula` | Lemma 1, conditional singleton biases |
| `shortEdges` | Theorem 2, mean and tail at a single NNI |
| `rowGap` | Theorem 3, common rate intervals |
| `lengthTenth` | Theorem 4, equal lengths through one tenth |
| `sharp` | Theorem 4, exact criterion and a finite improving interchange |
| `threshold` | Theorem 4, threshold bracket, endpoint, uniform gap, tail and converse |

## Reproduction

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [comparison configuration](lean/palomar/Parsimony/comparator.json) pairs independent Challenge statements with the Solution. The audit examines the Solution and the supporting library.

The Python check enumerates the rectangle and bias corners, isolates the polynomial zero with rational inequalities and independently minimizes graph scores on a heterogeneous tree. Outward rational rounding at p = 3/25 and depth 31 bounds the witness gap strictly between −0.000242 and −0.000241. The [archive](submission.zip) contains the sources and manuscript.
