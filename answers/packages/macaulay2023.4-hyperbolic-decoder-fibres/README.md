# Which hyperbolic embeddings give the same neighbor-joining tree?

A labelled configuration is determined up to hyperbolic isometry by its pair distances. A decoded tree discards more information. In three dimensions, an interval of pairwise noncongruent four-taxon configurations gives exactly the same five positive NJ edge lengths. At one end of that interval arbitrarily small perturbations can change topology. At an interior representative every sufficiently small perturbation preserves it. [Draft paper](paper.pdf) · [LaTeX](paper.tex) · [Source question, §3.3.2](https://doi.org/10.1371/journal.pcbi.1011084)

The project gives an exact description for any number of taxa and any dimension. Exponentiate each pair distance, test a centered positive semidefinite matrix and its rank, and apply monomial comparisons for the possible NJ cherry sequences. Specified branch lengths add monomial equalities. A finite group can permute the labels if the analysis treats those permutations as equivalent. In dimension at least n−1, a weighted fibre in the interior of a full distance-rank trace has local dimension (n−2)(n−3)/2.

## Running the checker

From this directory, run the following with the pinned Lean toolchain, Mathlib and Python 3.10 or higher.

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

[atlas.py](atlas.py) implements rational tests in coordinates xᵢⱼ = exp(Dᵢⱼ). The input pair order is lexicographic. The following example has a boundary tie. Its lexicographically first join is (0,1).

~~~python
from fractions import Fraction as F
from atlas import fibre, realization_rank

r, p = F(17, 16), F(17, 4)
x = (4, p*r, p/r, p/r, p*r, 4)
weights = {(0,): 2, (1,): 2, (2,): 2, (3,): 2, (0, 1): F(17, 16)}
assert realization_rank(4, x) == 3
assert list(fibre(4, 3, x, {(0, 1)}, weights, lex=True)) == [((0, 1),)]
~~~

The raw NJ branch lengths use the standard three-point finish. The default includes every tied minimizer. In deterministic mode the priority is tied to the given names. The paper explains how this affects label symmetries on decision walls. The checker can enumerate exponentially many traces.

## What is proved where

| Statement | Evidence |
| --- | --- |
| Equality of the full pair array characterizes ambient isometry at every rank. An explicit involution moves any anchor to the origin. | [Hyperboloid.lean](Hyperboloid.lean), theorem **hyperbolic_gram_iff**, with the orthogonal extension in [DecoderFibres.lean](DecoderFibres.lean) |
| Evaluating the score constraints and limb forms of an arbitrary legal trace gives exactly ordinary NJ under either tie rule. Integer logarithmic halfspaces are monomial comparisons. | [Trace.lean](Trace.lean), theorem **weighted_fibre_iff**, and [DecoderFibres.lean](DecoderFibres.lean), theorem **monomial_comparison** |
| Exact quartet output, tie boundary and crossing for the specified family | [Quartet.lean](Quartet.lean), theorems **fixed_lengths**, **trace_iff**, **wall_crossing** |
| Hyperbolic realizability by rank and positivity, fibre dimensions, finite label groups and proposal laws | Proofs in the paper |
| Rank-three family, both sides of its boundary, scalar NJ comparisons and the additive right inverse | [Independent checks](verify.py) |

Prior literature established hyperbolic Gram recovery and the distance-space NJ cones. This construction combines them into the target-specific fibre and exhibits how distinct representatives can change the next-topology distribution. [Keller-Ressel and Nargang](https://doi.org/10.1093/comnet/cnaa002) · [Eickmeyer et al.](https://arxiv.org/abs/0710.5142)
