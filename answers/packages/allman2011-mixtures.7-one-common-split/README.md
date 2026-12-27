# Identifying phylogenetic mixtures with one common split

[Allman, Petrović, Rhodes and Sullivant](https://doi.org/10.1109/TCBB.2010.79) ask in the last paragraph of the introduction whether their identifiability results for two-tree group-based mixtures extend to models used more routinely. Their topology theorem has a four-leaf threshold for arbitrary unordered JC and K2P topology pairs. Their numerical results have separate hypotheses.

The draft proves generic topology and numerical identifiability when the generating binary tree topologies share one nontrivial split, which can be unknown. The comparison includes competing tuples that lack the split. There are two results.

- General Markov mixtures of $r\ge2$ classes and $q\ge4$ states with $rq\le(q-1)^2$. The exceptional set is algebraic in the affine stochastic parameters. The result allows boundary stochastic competitors.
- Stationary four-state GTR mixtures of two classes, each with one homogeneous generator. The exceptional set is Lebesgue null in the positive length and normalized rate coordinates. The competitor also uses positive GTR parameters.

The method finds the conditional product lines in a cherry flattening and groups their complementary rows using the factors of triple marginals. Marginalizing a shared split to a cherry makes the same argument applicable to any split with at least two leaves on each side. For GTR the manuscript supplies a four-state witness proving that the rank-one extraction works generically within GTR. There is no class of distinct quartet pairs with a shared nontrivial split. Comparison for those pairs remains open here.

[TeX manuscript](docs/paper.tex) and [PDF](docs/paper.pdf). The [exact check](checks/verify.py) uses Python's standard library. It verifies the rational cherry witness, including the projective tangent condition at each of the eight lines.

The [standalone source package](submission/palomar-source.zip) pins Lean 4.37.0-rc1 and the Mathlib revision in its manifest. Both main theorem statements have unfinished proofs. The supporting lemmas appear in the manuscript, and Lean and Comparator compilation were deferred. The source statements and chart conventions are described in [the theorem map](docs/theorem-map.tsv).

## Attribution

The question is due to Elizabeth S. Allman, Sonja Petrović, John A. Rhodes and Seth Sullivant. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed the draft arguments, numerical witness check, and Lean statements. Rhodes and Sullivant and Kagy and Sullivant supply the earlier published restricted-topology results cited in the catalogue. The draft credits the separate quartet inversion in PR #1216.
