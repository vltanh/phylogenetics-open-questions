# Sources, prior work, and remaining scope

Research date: 29 November 2026. Catalogue target: `susko2011.3`, Discussion Section 6, page 18. The question is whether global maximum likelihood remains topologically consistent when the middle edge tends to zero more slowly than (N^{-1/2}).

## Source access

The [Susko 2011 DOI landing page](https://www.degruyterbrill.com/document/doi/10.2202/1544-6115.1626/html) and [PubMed record](https://pubmed.ncbi.nlm.nih.gov/21381435/) supplied the abstract and publication details. The full 2011 text was unavailable through the retrieved publisher and author sources. We did not infer its exact general hypotheses from the abstract. The catalogue supplies the question wording and location.

The accessible primary follow-up [Susko and Roger 2012, author PDF](https://www.mathstat.dal.ca/~tsusko/doc/syst-biol-2012-Susko-811-21.pdf), *The Probability of Correctly Resolving a Split as an Experimental Design Criterion in Phylogenetics*, describes the (a/\sqrt N) local regime with other edge lengths fixed and positive edges leading to the four neighboring subtrees. It links this approximation to Susko 2011. This supports the intended moving-edge interpretation but does not make our quartet result a theorem for arbitrary neighboring subtrees.

## Closest prior results

1. **Steel and Székely 2002.** [Author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/laszlo.pdf); [DOI](https://doi.org/10.1137/S089548010138790X). Theorem 5.1 gives quantitative ML consistency with continuous nuisance parameters, using a separation bound whose inverse enters to the fourth power and a minimum positive pattern mass. Theorem 4.1 gives the known binary-quartet inverse-square short-edge information lower bound. We claim neither classical fixed-parameter consistency nor a new version of that lower bound.

2. **Steel and Székely 2009.** [Publisher metadata](https://link.springer.com/article/10.1007/s00026-009-0023-z); [accessible author preprint](https://people.math.sc.edu/laszlo/text7.pdf); [arXiv record](https://arxiv.org/abs/math/0608273). The retrieved preprint is dated 2006; the publication is *Annals of Combinatorics* 13 (2009), 365–382. Its Lemma 3.1 already uses the exact Pearson expectation ((|U^+|-1)/N). Theorem 3.3 removes minimum-pattern-mass dependence, with a bound proportional to (|U^+|/(\varepsilon d^4)). It asks whether exponent four can be reduced. Section 3.3 applies the bound to fully fitted CFN quartets. Our proof explicitly credits these ingredients and obtains a quadratic separation bound by centered Hellinger/Cauchy inequalities. We checked the accessible preprint, not a full publisher-final PDF.

3. **Roch and Sly 2017.** [Primary preprint](https://arxiv.org/pdf/1508.01964); [DOI](https://doi.org/10.1007/s00440-017-0793-x). Their model in Section 2 uses edge lengths bounded between fixed constants and discretized on a fixed grid; the main asymptotic variable is the number of taxa. This important sample-complexity result does not directly instantiate the continuously fitted shrinking-edge sequence in the present draft.

4. **Dinh, Ho, Suchard and Matsen 2018.** [Primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6191858/); [DOI](https://doi.org/10.1214/17-AOS1592). It studies consistency and convergence rates of regularized phylogenetic likelihood with continuous edge parameters. Its displayed empirical-likelihood bound has a logarithmic-over-square-root sample term, and it develops geometric rates for the penalized estimator. The present draft treats unpenalized global ML and derives a direct finite wrong-topology probability bound.

## Search and novelty assessment

The investigation used exact-title searches for Susko's paper, short/shrinking middle-edge and ML-consistency searches, maximum-likelihood shortest-branch sample-complexity searches, and later-work searches for the Steel–Székely exponent question. The retrieved primary sources did not supply an explicit theorem duplicating the fully fitted (r)-state quartet moving-edge conclusion here. This does not establish exhaustive novelty. The manuscript describes a direct, proof-matched answer for a named model class and makes no claim that its elementary information inequalities are new.

The root agent separately checked existing repository directories and all available PR titles/bodies; no exact `susko2011` question-ID match was found. See `selection.md` for the repository-level audit.

## Established scope

- Any fixed finite state count (r\ge2), uniform stationary distribution, and symmetric equal-input edge kernels.
- All five fitted edges freely range over the complete fidelity cube, on all three quartet topologies; boundary fits and ties are covered.
- Actual iid samples and actual product-likelihood maximization. Both the concrete model bridge and the sampling bridge are present in the proof source.
- True pendant fidelities are strictly below one but may approach it. Their product may vary; the most general sufficient condition is (N[abcd(1-y^2)]^2\to\infty).
- With a uniformly positive pendant product and (t_N\to0), (Nt_N^2\to\infty) implies correct ML topology probability tends to one.

## Remaining open here

The package does not address general reversible or nonstationary substitution models, an estimated rate matrix, mixtures or varying rates, arbitrary neighboring subtrees, larger trees, practical algorithms guaranteed to find the global optimum, or the exact local limit when (t_N\asymp N^{-1/2}). It supplies no new sharp lower bound and no necessary-and-sufficient criterion for every moving pendant configuration. Constants and the (r^4) alphabet factor are not optimized. Extending quantitative separation to richer models is the next substantive step; the generic finite-alphabet risk theorem can then be reused.
