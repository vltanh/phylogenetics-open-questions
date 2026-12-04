# Co-sampling TKF91 alignments and phylogenies with indel peeling

The 2005 continuation by Lunter, Miklós, Drummond, Jensen and Hein supplies the missing alignment sampler from their 2003 paper. It uses the earlier peeling likelihood when changing either the tree or the alignment and combines both moves into a Bayesian chain. [Lunter et al. (2003), §§1, 3–5](https://doi.org/10.1007/978-3-540-39763-2_18), [Lunter et al. (2005), Methods and Discussion](https://doi.org/10.1186/1471-2105-6-83).

## The original missing transition

The 2003 Methods calculate $p(Y,H\mid\theta)$, where $Y$ is the collection of observed sequences, $H$ is the leaf residue homology structure and $\theta$ includes the tree and TKF91 model parameters. The transfer calculations and compatible-prefix traversal sum ancestral histories and internal sequences. Section 4, Eq. (18), changes the tree and rates with a T-Coffee-derived $H$ fixed. The Introduction, p. 230, asks for an alignment sampler conditional on a fixed tree, to be used inside the joint analysis. The Discussion, pp. 240–241, specifically mentions proposing new homology structures by Metropolis–Hastings without storing ancestral sequences. [Lunter et al. (2003), Theorem 1 and Algorithm 3](https://www.well.ox.ac.uk/~gerton/papers/phyloinf.pdf).

## Conditional alignment moves and the joint target

The 2005 proposal holds the current tree and model parameters fixed. It chooses a window size from a geometric distribution and a location, then replaces that window using progressive profile alignment on the current tree with stochastic traceback. The gap and substitution scores govern the proposal. Acceptance uses the TKF91 peeling likelihood. [Lunter et al. (2005), The proposal algorithm and Fig. 3](https://link.springer.com/article/10.1186/1471-2105-6-83).

Let $X$ be a displayed alignment, $H(X)$ its homology structure and $m(H)$ the number of displayed alignments that realize $H$. The intended posterior on $H,\theta$ is proportional to $p(\theta)p(Y,H\mid\theta)$. On the displayed alignments it assigns weight $\pi(X,\theta\mid Y)\propto p(\theta)p(Y,H(X)\mid\theta)/m(H(X))$. In Eq. (2), a proposal from $X$ to $X'$ via window $w$ is accepted with the minimum of one and

$$
\frac{p(Y,H(X')\mid\theta)}{p(Y,H(X)\mid\theta)}
\frac{m(H(X))}{m(H(X'))}
\frac{T(X,w\mid X')}{T(X',w\mid X)}.
$$

Here $T$ includes the proposal of the alignment and associated window. Equation (3) proves detailed balance by summing the symmetric accepted-flow expression over the possible windows. The cardinality factor divides a homology structure's mass among its display orders, so marginalizing the order restores the homology posterior. Tree and parameter moves use the same likelihood at the current $H$, giving the requested joint sampler. [Lunter et al. (2005), Correctness of the sampler, Eqs. (2)–(3), and Discussion](https://doi.org/10.1186/1471-2105-6-83).

## Implementation evidence and scope

I parsed the authors' Additional File 1 XML. It connects `alignmentChunkOperator` to the `tkf91Likelihood` for the ten globins. Separate operators update internal node heights, root height and the death rate, and propose subtree-slide, narrow-exchange and wide-exchange tree moves. The XML specifies BLOSUM62 and one million iterations. The article's Discussion reports Dayhoff, a clock prior, a birth/death ratio tied to the observed lengths, and two five-million-state runs. The configured example and the reported analysis differ in substitution model and chain length. The XML was inspected without rerunning the sampler. [Supplementary XML](https://static-content.springer.com/esm/art%3A10.1186%2F1471-2105-6-83/MediaObjects/12859_2005_408_MOESM1_ESM.xml), [article, Discussion, Figs. 4–6 and Availability](https://doi.org/10.1186/1471-2105-6-83).

The stated posterior and acceptance ratio use the untruncated likelihood. The 2003 Algorithm 3 separately describes an optional cutoff on the number of simultaneously available columns, so its practical runtime statement is conditional. In the named BEAST 1.10.4 source snapshot the likelihood implementation returns a log likelihood of minus infinity if the cutoff of ten simultaneously available columns would be exceeded. Ten tips bound the number of pairwise disjoint nonempty columns by ten, so that cutoff cannot fire for ten sequences in this implementation. The 1.10.4 observation concerns the pinned snapshot. [Lunter et al. (2003), Algorithm 3](https://www.well.ox.ac.uk/~gerton/papers/phyloinf.pdf), [BEAST 1.10.4, cutoff declaration](https://github.com/beast-dev/beast-mcmc/blob/d66c95222d0c3ae799b9e042326d58a13df1b856/src/dr/oldevomodel/indel/HomologyRecursion.java#L81-L82), [cutoff use](https://github.com/beast-dev/beast-mcmc/blob/d66c95222d0c3ae799b9e042326d58a13df1b856/src/dr/oldevomodel/indel/HomologyRecursion.java#L564-L584).

The exact-ID and semantic pull-request audit found earlier notes on scaling and TKF91 Gibbs samplers. The present outcome concerns the literal missing transition in the 2003 peeling method. Finite-run convergence and performance at higher taxon counts have separate evidence. [Scaling PR #1068](https://github.com/vltanh/phylogenetics-open-questions/pull/1068), [TKF91 sampling PR #985](https://github.com/vltanh/phylogenetics-open-questions/pull/985), [three-star sampler PR #1039](https://github.com/vltanh/phylogenetics-open-questions/pull/1039).

The algorithms and analysis are credited to the cited authors. OpenAI Codex checked the source correspondence and parsed the supplement.
