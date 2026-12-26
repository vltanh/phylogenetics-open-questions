# FastMulRFS under adversarial duplication and loss

A low probability of adversarial duplication and loss alone does not ensure consistency. For each ε > 0 there is an IID model on a fixed seven-taxon topology with adverse probability below ε in which the probability of selecting the true tree tends to zero. This holds even with equal duplication and loss rates on all edges of an ultrametric tree when only complete families are accepted. For gene-specific probabilities, consistency can fail even without adverse families.

The counterexample rules out an absolute threshold. In the IID model a complete true witness more probable than an adverse family suffices for consistency. The optimizer must be exact and admit all splits of complete families. The sample size tends to infinity at fixed parameters.

Lean proves finite-law bounds, the gene-specific obstruction and the estimator conclusions from explicit marginal and event hypotheses. The manuscript derives these hypotheses from continuous-time branching, independent sampling of ranked genealogies, clade probabilities and a coupling. The homogeneous acceptance bound conditions on the survival of the ingroup stem and outgroup.

[Paper](../../../answers/packages/fastmulrfs.1-adversarial-margin/docs/paper.pdf) · [Proof map](../../../answers/packages/fastmulrfs.1-adversarial-margin/docs/AUDIT.md)
