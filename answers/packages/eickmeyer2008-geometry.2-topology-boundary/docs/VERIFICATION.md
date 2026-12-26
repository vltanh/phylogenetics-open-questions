# Evidence and formal coverage

The radius refers to the union of merge orders realizing the same topology. A fixed merge order can have a zero margin at a tie even when the topology margin is positive. The rational tests compare prefix projections to exhaustive search on small instances.

| Check | Result |
|---|---|
| Independent literal NJ recursion including the subtracted cherry distance | Tree agrees with the barycentric implementation on the four-, five-, six- and eight-tip reference inputs. |
| Rational KKT projection | First-bad and full wrong-history cone enumeration return 1 and 4/3 for the four- and five-tip example squared radii. The five-tip counts are 12 and 28 cones. |
| Anytime global bounds | Budgets of 0, 1, 2 and 5 expansions bracket the exhaustive result on both inputs. Uncapped expansion closes the interval. |
| Commuting cherries | Six- and eight-tip tree metrics give a zero single-sequence lower bound and exact whole-topology squared radii 16/9 and 4. |
| Nonadditive inputs | Each of four rational perturbations still satisfies the final-quartet exactness test. |
| Rounded DP | The bin and exhaustive-subset brackets agree within the advertised factor. In a twelve-label mixed-cluster example the exact squared block radius is 1440000/133. At tolerance 7/10 the interval is [900000/91, 1440000/133]. |

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

| Paper | Lean coverage |
|---|---|
| Theorem 1 | NJ score under a pendant shift, strict split inequality, first-bad extraction and preservation of admissibility for lists of pulled-back constraints, frontier arithmetic. |
| Lemma 2 | Averaging modulo pendant shifts, squared norm addition for disjoint coordinate supports. |
| Theorem 3 | Orthogonal squared-norm formula, range, bin rounding and the rational squared-radius ratio bound. |
| Corollary 4 | Open-ball lower bound and matching final witness comparison. |

The topology realization and closure argument, construction of free-pair supports, dynamic program and final-wall crossing appear in the manuscript. The exact Python code implements their finite constructions.
