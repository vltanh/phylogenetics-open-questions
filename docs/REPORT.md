# Original question and earlier work

Palacios, Bhaskar, Disanto and Rosenberg distinguish four tree spaces. On p. 28 they ask for the missing unranked unlabelled maximum among cherry perfect phylogenies. Definition 6 specifies disjoint fringe subtrees of the required leaf counts and refinement of the weighted skeleton. Proposition 7 on p. 13, equation (6), counts every individual cherry. Propositions 12, 16 and 19 treat other tree spaces. Proposition 12 discusses an asymptotic maximizing split in the ranked unlabelled model. Its ranking multiplicities change the answer. The present result covers all finite sample sizes in the requested fourth space and includes the tie. [Published paper](https://rosenberglab.stanford.edu/papers/PalaciosEtAl2022-JMathBiol.pdf)

For a fully binary skeleton, Proposition 8 recursively describes the set union over compatible child shapes, accounting for duplicates. We use its substitution interpretation to bound all weighted binary skeletons in Theorem 3. Billey, Konvalinka and Matsen give a finite enumerative sum for W_n in Theorem 2. The present draft compares products of W_n along the shifted addition a+b−1 and characterizes every equality case. The explicit deepest-fringe injection and the classification of weight assignments are the proposed contributions. [Billey–Konvalinka–Matsen](https://arxiv.org/abs/1507.04976)

Searches for the question ID and cherry perfect phylogenies across the repository, historical package map, and open and closed GitHub PRs found no earlier package for this row. Searches of primary literature using the specific tree space, maximizing cherry, and product inequality located the original problem and the enumerative results above. The fully binary extension keeps the shape of the skeleton fixed while varying positive weights. Unresolved multifurcations allow extra refinements of the skeleton and lie outside that extension.

## Statement mapping

| Source | Lean |
| --- | --- |
| Proposition 7 of the original paper | source_cherry |
| Theorem 1, optimal cherries and all ties | cherry_extremum |
| Theorem 2, graft inequality and all ties | graft_inequality |
| Theorem 3, bound and classification | skeleton_extremum |
| Theorem 3, attainment for each fixed skeleton and sample size | attained |

The Lean representation sorts children by their injective pairing codes. `shapes n` enumerates canonical shapes on n leaves using the height bound n−1. `realizations` joins all compatible child pairs and removes duplicates after canonicalization. The paper explains why the source’s disjoint-fringe and refinement conditions coincide with this substitution on binary skeletons. `sameSkeleton` forgets sample counts and allows recursive exchanges of children. Every compared implementation theorem contains a proof placeholder. The enumeration bridge, graft recovery, witnesses outside the image and extremal arguments still require kernel proofs.
