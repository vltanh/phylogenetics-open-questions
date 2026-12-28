# Site categories and substitution destinations in Neyman's triplet experiment

## `neyman1971.2` — retaining rate-class information

Neyman's §3, p. 11, discusses the counts of the five equality patterns on three aligned sequences. He observes that their total is fixed and anticipates finer comparisons when sites can be divided into hot and cold categories. The observed alphabet can include amino acids. A rate mixture alone does not explain what to record when the class of each site is known. [Neyman, pp. 9–11, 15–16](https://doi.org/10.1016/B978-0-12-307550-5.50005-8)

For each observed class g of size n_g, retain a row of five nonnegative counts summing to n_g. Let p(g,h) be the sum of leaf-pattern probabilities for all labelled triples with equality pattern h, computed on the same tree with branch generators scaled by the class multiplier r_g. Site independence and a common distribution within each class give independent multinomial rows, with likelihood proportional to the product over g,h of p(g,h) raised to its observed count. Thus the new sample space has four free counts per nonempty class when all five outcomes are possible. A binary alphabet forces the all-distinct count to zero. Class-specific rates can be expressed relative to a fixed reference rate, or normalized to a weighted mean of one. Two unequal multipliers give Neyman's hot and cold model. Yang's partition analyses allow different rates in observed coding-position classes and combine their likelihoods on a shared tree. This construction applies them to Neyman's coarser observations by summing mutually exclusive labelled outcomes. [Yang, 1996, pp. 588–591](https://doi.org/10.1007/BF02352289)

If class membership is independently drawn with probabilities w_g and hidden, the observed cell probabilities are instead the sums of w_g p(g,h) over g. One ordinary multinomial describes the five observed counts. The distinction matters if sites can be annotated before fitting. Yang's discrete-gamma model provides a published example with several latent rate classes and shared branch scaling. Parameterizing the experiment does not establish identifiability of an arbitrary mixing law from five cells. [Yang, 1994, pp. 307–309](https://pubmed.ncbi.nlm.nih.gov/7932792/)

## `neyman1971.6` — a directed jump matrix

On p. 16, equations (11)–(12), Neyman assumes exponential holding times with the same positive rate λ in every state. Conditional on a substitution out of state i its destination is j with probability rᵢⱼ. He already writes this general infinitesimal model, then specializes all off-diagonal probabilities to 1/(s−1). Keeping any zero-diagonal, row-stochastic matrix R on s≥2 states gives Q=λ(R−I). Conditioning on the Poisson number of jumps yields

    P(t) = exp(−λt) Σ_{k≥0} (λt)^k R^k/k! = exp(tQ).

Each row is a probability distribution. The diagonal of Q remains −λ even if the destination distribution is highly asymmetric. Tavaré gives precisely this form on p. 66 in discussing Kaplan and Risko's four-state model. Neyman's equations and the Poisson construction give it on every finite alphabet. No reversibility or stationary initial law is needed. [Neyman, p. 16](https://doi.org/10.1016/B978-0-12-307550-5.50005-8) · [Tavaré, p. 66](https://www.columbia.edu/cu/simontavare/STpapers-pdf/T86.pdf#page=6) · [Kaplan and Risko, 1982](https://doi.org/10.1016/0040-5809(82)90021-1)

For a root distribution μ, an outgroup edge of length T, an internal edge of length T−u and two sister edges of length u, the probability of observed states a,b,c is

    Σ_{i,j} μᵢ P(T)ᵢₐ P(T−u)ᵢⱼ P(u)ⱼᵦ P(u)ⱼ꜀.

Sum over (a,b,c) within each of the five observed patterns. One can use a point mass for a known root state. The root law can affect these probabilities under unequal destinations. The symmetric specialization has the source's constant diagonal and off-diagonal transition probabilities in equations (13)–(14). This explicit law answers the model-generalization request. Inferring every entry of R from five counts would be a different inverse problem. [Felsenstein's tree likelihood recurrence, pp. 370–371](https://doi.org/10.1007/BF01734359)

## Attribution and related work

The Formal Phylogenetics catalogue supplied the question IDs. PRs 11 and 14 treat compression to pairwise data, #583 treats joint uncertainty with symmetric substitutions, and #590 treats walks with equal choice among permitted neighbours. PRs 726 and 727 concern protein likelihood and clock-constrained likelihood. The search included indexed packages and all-state PR titles and descriptions through #729. The original model and observation scheme belong to Neyman, the heterogeneous likelihood constructions to Yang, and the cited four-state jump formulation to Kaplan, Risko and Tavaré. Codex prepared the derivations and source comparison. Both answer links await independent assessment. [PR 590](https://github.com/vltanh/phylogenetics-open-questions/pull/590) · [PR 583](https://github.com/vltanh/phylogenetics-open-questions/pull/583)
