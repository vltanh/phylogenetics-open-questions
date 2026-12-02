# Result status: Partial

## Original target

**`miller2015.6`** asks whether the species-tree topology always refines the topology of the Fréchet mean of its gene trees: does stickiness only collapse species-tree edges, without introducing extraneous clades? Source: Miller–Owen–Provan, Example 5.5, [DOI](https://doi.org/10.1016/j.aam.2015.04.002). The exact catalogue row is preserved in `docs/question.json`.

## Established scope

The paper characterizes compatible clade orbits and fixed weighted trees for every spherically homogeneous rooted tree, at every height and branching sequence. Consequently an invariant risk with a unique minimizer has only source clades, with equal lengths within each depth. This applies to the population MSC mean when metric-genealogy parameters match within each level. A quantitative bound controls edges when coordinate symmetry is approximate.

## Remaining gap

An arbitrary species topology or demographic assignment need not have the required symmetries. The result neither proves nor disproves the unrestricted population conjecture. A discordant finite sample does not resolve that population question. The Lean proofs verify the new statements using explicit symmetry, uniqueness, and measure hypotheses. BHV/CAT(0) foundations and MSC law equivariance are cited mathematical background.

## Closure route and decision

Full closure requires either a general population argument controlling every extraneous clade, or a rigorously certified MSC counterexample with its population BHV mean. Extending the symmetry class alone would remain partial. No such full argument or counterexample has been established. This package is retained as **Partial**, and current research pivots to an untouched question with a plausible route to a complete answer.
