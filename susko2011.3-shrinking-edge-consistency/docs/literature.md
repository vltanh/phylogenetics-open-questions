# Sources, prior work, and remaining scope

Research date: 29 November 2026. Catalogue target: `susko2011.3`, Discussion Section 6, page 18. The question is whether global maximum likelihood remains topologically consistent when the middle edge tends to zero more slowly than (N^{-1/2}).

## Source access

The [Susko 2011 DOI landing page](https://www.degruyterbrill.com/document/doi/10.2202/1544-6115.1626/html) and [PubMed record](https://pubmed.ncbi.nlm.nih.gov/21381435/) supplied the abstract and publication details. The full 2011 text was unavailable through the retrieved publisher and author sources. We did not infer its exact general hypotheses from the abstract. The catalogue supplies the question wording and location.

The accessible primary follow-up [Susko and Roger 2012, author PDF](https://www.mathstat.dal.ca/~tsusko/doc/syst-biol-2012-Susko-811-21.pdf), *The Probability of Correctly Resolving a Split as an Experimental Design Criterion in Phylogenetics*, describes the (a/\sqrt N) local regime with other edge lengths fixed and positive edges leading to the four neighboring subtrees. It links this approximation to Susko 2011. Pages 812--814 explicitly discuss four neighboring subtrees, with other edges fixed and positive edges entering the subtrees; the examples use JC while the method permits more general models. The continuation now includes a full-pattern witness argument for this fixed-taxon setting, with standard graph and CTMC interfaces stated explicitly.

## Closest prior results

1. **Steel and Székely 2002.** [Author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/laszlo.pdf); [DOI](https://doi.org/10.1137/S089548010138790X). Theorem 5.1 gives quantitative ML consistency with continuous nuisance parameters, using a separation bound whose inverse enters to the fourth power and a minimum positive pattern mass. Theorem 4.1 gives the known binary-quartet inverse-square short-edge information lower bound. We claim neither classical fixed-parameter consistency nor a new version of that lower bound.

2. **Steel and Székely 2009.** [Publisher metadata](https://link.springer.com/article/10.1007/s00026-009-0023-z); [accessible author preprint](https://people.math.sc.edu/laszlo/text7.pdf); [arXiv record](https://arxiv.org/abs/math/0608273). The retrieved preprint is dated 2006; the publication is *Annals of Combinatorics* 13 (2009), 365–382. Its Lemma 3.1 already uses the exact Pearson expectation ((|U^+|-1)/N). Theorem 3.3 removes minimum-pattern-mass dependence, with a bound proportional to (|U^+|/(\varepsilon d^4)). It asks whether exponent four can be reduced. Section 3.3 applies the bound to fully fitted CFN quartets. Our proof explicitly credits these ingredients and obtains a quadratic separation bound by centered Hellinger/Cauchy inequalities. We checked the accessible preprint, not a full publisher-final PDF.

3. **Roch and Sly 2017.** [Primary preprint](https://arxiv.org/pdf/1508.01964); [DOI](https://doi.org/10.1007/s00440-017-0793-x). Their model in Section 2 uses edge lengths bounded between fixed constants and discretized on a fixed grid; the main asymptotic variable is the number of taxa. This important sample-complexity result does not directly instantiate the continuously fitted shrinking-edge sequence in the present draft.

4. **Dinh, Ho, Suchard and Matsen 2018.** [Primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6191858/); [DOI](https://doi.org/10.1214/17-AOS1592). It studies consistency and convergence rates of regularized phylogenetic likelihood with continuous edge parameters. Its displayed empirical-likelihood bound has a logarithmic-over-square-root sample term, and it develops geometric rates for the penalized estimator. The present draft treats unpenalized global ML and derives a direct finite wrong-topology probability bound.

## Search and novelty assessment

The investigation used exact-title searches for Susko's paper, short/shrinking middle-edge and ML-consistency searches, maximum-likelihood shortest-branch sample-complexity searches, and later-work searches for the Steel–Székely exponent question. The retrieved primary sources did not supply an explicit theorem duplicating the fully fitted (r)-state quartet moving-edge conclusion here. This does not establish exhaustive novelty. The manuscript describes a direct, proof-matched answer for a named model class and makes no claim that its elementary information inequalities are new.

The root agent separately checked existing repository directories and all available PR titles/bodies; no exact `susko2011` question-ID match was found. See `selection.md` for the repository-level audit.

## Continuation: determinant extension

**Catalogue status: Partial.** The full 2011 model scope remains unverified, and rate mixtures are not covered. The current single-class model statement is complete within its explicitly stated hypotheses.

- **Steel 1994**, [primary publisher record](https://doi.org/10.1016/0893-9659(94)90024-8), *Recovering a tree from the leaf colourations it generates under a Markov model*, Applied Mathematics Letters 7(2), 19--23. This is the classical determinant/logDet topology-recovery mechanism for arbitrary edge matrices and root distributions. Our determinant invariants are credited background, not claimed as new.
- **Allman and Rhodes 2004**, [primary publisher article](https://doi.org/10.1155/S1687120004020283), *Quartets and parameter recovery for the general Markov model of sequence mutation*, Applied Mathematics Research eXpress 2004(4), 107--131. This supplies the quartet-marginal context. The ordinary graph facts used in the paper are not new results or newly formalized graph theorems.

The new finite bound is uniform over every wrong single-class general Markov fit, including zero root masses and singular stochastic matrices. It uses no estimated-parameter consistency or regular local likelihood approximation. A wrong full-tree fit is separated through one discordant marginal quartet, while the Pearson argument is applied to the full-pattern likelihood. This does not assume full likelihood ordering implies marginal likelihood ordering.

## Established scope

- Exact hidden-state law, pair matrices, and determinant identities for arbitrary finite-state general Markov quartets.
- Finite-sample risk bounded by $256r^2(r!)^4(r^4-1)/(N\delta^2)$ whenever the explicit determinant signal is nonzero and the true law is strictly positive.
- Wrong fits may estimate their root law and all matrices; singular boundaries and ties are included.
- A projection theorem for any finite full-pattern alphabet of size $K$, with the same constant and $r^4-1$ replaced by $K-1$. The witness can depend on the wrong fitted law.
- Applying standard quartet restriction and CTMC facts: on any fixed binary tree under fixed irreducible reversible CTMC truth, bounded total length and positive pendant lengths, $Ns_N^2\to\infty$ for the shrinking minimum internal length suffices for global-ML topology recovery. Several internal edges may shrink. Fitted matrices and frequencies need not be fixed.
- The sharper symmetric-quartet bound and its complete concrete CTMC-like fidelity bridge remain included.

## Remaining open here

Rate mixtures or across-site rate variation do not generally obey the determinant zero identities used here. Their quantitative separation remains open in this package, as do growing taxon counts, guaranteed practical global likelihood optimization, the exact local limit at the root-sample-size scale, sharp constants, and necessary-and-sufficient conditions when pendant signals also vanish. The complete scope of Susko's 2011 question cannot be declared closed without its full text. This is why the overall label remains Partial.
