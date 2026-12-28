# Sources and scope

On one fixed quartet topology, a two-class Jukes–Cantor mixture can have exactly six ordered biological representations. Every finite fibre has at most eight, excluding ten and twelve. The parameters have positive mixing weights and edge factors in $(0,1]$, and class swaps count separately.

## Original question

The [catalogue row](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv) asks:

> Can exactly 6, 10 or 12 biologically relevant (stochastic) parameter choices produce the same distribution in the 4-taxon two-class JC mixture on a single tree topology, whose parameterization is generically 12-to-1?

It points to Example 26, Section 6, page 720 of [Allman, Petrović, Rhodes and Sullivant (2011)](https://doi.org/10.1109/TCBB.2010.79), [author manuscript arXiv:0909.1854](https://arxiv.org/abs/0909.1854).

Proposition* 25 is explicitly computational: it reports generic degree twelve using random-point calculations. Example 26 already gives stochastic counts two, four and eight. Proposition 6 specifies the biological Fourier factors `(0,1]`, which is the domain used here.

## Literature search and what it settles

Primary sources inspected:

1. **Allman et al. (2011), original article and Example 26.** Establishes the question and known 2/4/8 examples. The `[0,1]` mixing-weight endpoints cannot affect our regular fibres because the minor factorization forces `Delta=0` at either endpoint.
2. **[Author supplementary materials](https://sethsullivant.wordpress.ncsu.edu/twotrees/).** Provides the Singular calculations, the already known stochastic examples and the random-point evidence. Its distinct-quartet K2P/K3P calculations were reported as not finishing after weeks, motivating a smaller algebraic inverse problem first.
3. **Baños et al., [Dimensions of group-based phylogenetic mixtures](https://doi.org/10.1007/s11538-018-0489-0) (2019).** Concerns dimensions and does not supply a stochastic-fibre count or this inverse.
4. **Bryson Kagy and Seth Sullivant, [Identifiability of Large Phylogenetic Mixtures for Many Phylogenetic Model Structures](https://doi.org/10.1007/s11538-026-01782-5) (2026), [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13694390/).** The structural and leaf-count hypotheses of its large-mixture identifiability results do not settle this same-topology, four-taxon fibre question.

Search phrases included `Jukes Cantor mixture six stochastic preimages`, `Jukes Cantor mixture twelve-to-one`, `JC quartet mixture quartic inverse`, and the original paper title combined with `Example 26`, `six`, and `parameter identifiability`. The original paper, author supplement and later identifiability work were followed through their references. No published exact-six example or result excluding regular ten/twelve stochastic fibres was located. This is a documented novelty search, not proof of historical priority.

## Scope

Lean verifies the observable table, regular inverse and bound, exact six-preimage witness and scalar lemmas for the exceptional cases. The global finite-fibre theorem uses manuscript arguments for reciprocal parametrization, case assembly and interval continuity. The global bound has no end-to-end Lean proof.
