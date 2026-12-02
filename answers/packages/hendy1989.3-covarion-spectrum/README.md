# Site rates that change along a phylogenetic tree

Hendy and Penny calculate the expected frequencies of the $2^{n-1}$ bipartitions of $n$ taxa induced by a binary character. The edge parameter $p_e$ is the probability that the endpoints of edge $e$ have different states, which means that an odd number of changes has occurred. In the third paragraph of the Discussion, they distinguish a rate multiplier that remains fixed for a site throughout the tree from site rates whose relative values change as evolution proceeds. The latter is the case that an extension needs to capture. [Hendy and Penny (1989), pp. 298–299 and 307](https://www.researchgate.net/publication/243777533_Hendy_M_D_and_D_Penny_A_framework_for_the_quantitative_study_of_evolutionary_trees_Syst_Zool)

## A published extension of the binary model

Tuffley and Steel (1998), §2.1, let each site carry an observable character and a hidden state that switches between on and off in continuous time. The observable state evolves only while the switch is on. Given positive switching rates $a$ from on to off and $b$ from off to on, an observable generator $R$ with positive off-diagonal entries and reversible stationary law $\pi$, and identity matrix $I$ of the size of $R$, their joint generator is
$$
K=\begin{pmatrix}
R-aI & aI\\
bI & -bI
\end{pmatrix}.
$$
An edge of duration $t_e$ has transition matrix $P_e=\exp(t_e K)$. The root law over the two blocks is $(b\pi/(a+b),a\pi/(a+b))$. At a branching point the daughter lineages start with the same inherited hidden state, and their subsequent switches are independent conditional on the ancestral character and switch. Thus a site that is free to change on one lineage can become constrained on another, even though the stationary fraction of sites in each class is the same across the tree. [Tuffley and Steel (1998), §2.1, pp. 66–67](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/covarion.pdf#page=5)

Their site-pattern algorithm applies directly to Hendy and Penny's binary alphabet. Use
$$
R=\begin{pmatrix}-u&u\\u&-u\end{pmatrix},\qquad u>0.
$$
At a tip with observed state $x$, set its likelihood to 1 for either hidden state whose visible character is $x$, and to 0 for the other two states. With $L_v(z)$ the likelihood below vertex $v$ given joint state $z$, work upward using
$$
L_v(z)=\prod_{w\text{ child of }v}\sum_{z'} P_{vw}(z,z')L_w(z').
$$
Average over the stationary joint root law to get the probability of the observed pattern. Hendy and Penny index a partition by the subset of leaves having the same state as taxon 1. Add the probabilities of the two complementary binary patterns to obtain that entry of their spectrum. In the all-on boundary $a\to0$ at fixed $b>0$, the stationary root law concentrates on the on class and the symmetric edge endpoint probability becomes $p_e=(1-e^{-2ut_e})/2$. This recovers Hendy and Penny's original model for all $0\le p_e<1/2$, with saturation at $p_e=1/2$ as a limit. [Hendy and Penny (1989), pp. 298–299](https://doi.org/10.2307/2992396) · [Tuffley and Steel (1998), §2.1](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/covarion.pdf#page=5)

Penny, McComish, Charleston and Hendy give the four-state version in their own follow-up. Figure 4 depicts a site switching to and from rate zero on the tree. Figure 5 gives the $8\times8$ generator based on Kimura 3ST, and pp. 716–717 explain its exponentiation for simulations. Galtier (2001), equations (4)–(7) and (11), gives a likelihood with multiple rate categories and a mixture of switching and fixed-rate sites. His equation (9) uses a mean-rate approximation for initialization, followed by exact likelihood maximization using the matrix exponential. Galtier and Jean-Marie (2004), equations (8)–(16), provide a faster exact calculation of that exponential via smaller matrices. Huelsenbeck (2002) implements the on/off likelihood and allows an additional site-specific or Gamma-distributed rate multiplier. [Penny et al. (2001), pp. 716–717, Figs. 4–5](https://doi.org/10.1007/s002390010258) · [Galtier (2001), pp. 867–869](https://doi.org/10.1093/oxfordjournals.molbev.a003868) · [Galtier and Jean-Marie (2004), pp. 729–730](https://doi.org/10.1089/cmb.2004.11.727) · [Huelsenbeck (2002), pp. 699–701](https://doi.org/10.1093/oxfordjournals.molbev.a004128)

## Which observations distinguish the models

Waddell, Penny and Moore's equations (8)–(10) extend Hadamard conjugation by averaging over a site multiplier shared by all edges. Felsenstein and Churchill's HMM also uses a shared multiplier per site, with Markov dependence between rate categories at neighboring alignment positions. Both address among-site variation with fixed relative rates across the tree. [Waddell, Penny and Moore (1997), p. 36 and Appendix 1](https://doi.org/10.1006/mpev.1997.0405) · [Felsenstein and Churchill (1996), equations (1)–(3) and (19)](https://felsenst.github.io/papers/hmc/hmc.pdf)

Even with exact population frequencies, binary pairwise comparisons can be insufficient to detect switching. Tuffley and Steel's Theorem 6(i) shows that when $R$ has a single distinct nonzero eigenvalue, as it does in the symmetric binary case, a static two-rate mixture has the same entire pairwise probability matrix for every path length. Their Theorem 8 instead uses joint events on separated monophyletic groups under its separability and conditional-independence assumptions. Allman and Rhodes's Corollaries 7–8 establish generic topology identifiability from full patterns for the Tuffley–Steel model with at least three observable states. Hendy and Penny's question asks for the model extension itself. The binary forward construction works without a theorem identifying an unknown binary topology or its switch parameters. [Tuffley and Steel (1998), Theorems 6 and 8](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/covarion.pdf) · [Allman and Rhodes (2006), Corollaries 7–8, pp. 1111–1112](https://jarhodesuaf.github.io/papers/Identifiability.pdf)

Michael D. Hendy and David Penny posed the question. Fitch and Markowitz originated the covarion hypothesis. The later models and results are credited to the authors above. OpenAI Codex checked the correspondence with the source question and prepared the catalogue comparison at the maintainer's direction. [Fitch and Markowitz (1970), pp. 579–593](https://pubmed.ncbi.nlm.nih.gov/5489762/)
