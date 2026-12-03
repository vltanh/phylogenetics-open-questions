# Source audit

Chindelevitch, Li, Blais and Blanchette ask in Section 10, p. 735, whether the
paper's techniques can solve the Indel Maximum Likelihood Problem. Sections
6–8 specify the relevant techniques. Section 6 encodes feasible indel histories
as a binary program for the affine parsimony objective. Section 7 uses
fractional relaxation for a lower bound and heuristic fixing. Theorem 8.1
and Appendix B prove that the parsimony variable graph's connected components
can be optimized independently. [Original paper](https://doi.org/10.1142/S0219720006002168)
and [author manuscript](https://www.researchgate.net/publication/6829384_On_the_inference_of_parsimonious_indel_evolutionary_scenarios).

The 2006 conference paper by Diallo, Makarenkov and Blanchette introduced
the indel-likelihood model and its decoding. The 2007 journal article,
Section 2 (IMLP), fixes the alignment, rooted tree, branch lengths and
indel likelihood parameters. Definition 5 supplies the six-valued valid
column-state rules, Definition 6 gives leaf emissions and the handling
of missing observations, and Section 3.3 and Table 1 give the product
transition law. Theorem 1 relates the best emitted path to a maximum
likelihood phylogenetically correct ancestral reconstruction. Section 4.1
uses the all-conservation start and finish and exact Viterbi with
compatibility pruning. Section 4.2 also derives posterior confidence by
forward-backward. The draft retains this target and the original
Table 1, including its starred states and its zero entries. The prototype
uses rational probabilities in the source parameterization.
[2006 conference paper](https://doi.org/10.1007/11864127_14),
[2007 journal paper](https://doi.org/10.1089/cmb.2007.a006)
and [journal manuscript](https://citeseerx.ist.psu.edu/document?doi=a5e3b7b74b56bbb5542e5e951c5ad5ffb4875686&repid=rep1&type=pdf).

Roth and Yih, Section 3 and Figures 1–2, already formulate trellis decoding
as shortest-path integer programming and identify an integral fractional
relaxation. Ghahramani and Jordan, Section 3, derive exact inference with
product-structured latent transitions. The new application uses retained
emitted states on each side of a cut, encodes only partial edge signatures,
and preserves both the best weight and every history's contribution to the
sum. The sufficient branchwise factorization recognizes exact independent
subproblems even where both observed columns admit multiple histories.
[Roth–Yih](https://doi.org/10.1145/1102351.1102444) and
[Ghahramani–Jordan](https://doi.org/10.1023/A:1007425814087).

The all-state repository search checked the exact ID and `indel maximum
likelihood`, and the local catalogue search checked the relevant DOIs.
The neighboring [`chindelevitch2006.4` draft](https://github.com/vltanh/phylogenetics-open-questions/pull/1473)
solves a structured parsimony ILP. The published
[Ancestors 1.0 implementation](https://doi.org/10.1093/bioinformatics/btp600)
describes the earlier indel likelihood solver in its workflow. The result
here gives the ILP, exact relaxation and split criteria for the published
likelihood objective under fixed-model assumptions.
