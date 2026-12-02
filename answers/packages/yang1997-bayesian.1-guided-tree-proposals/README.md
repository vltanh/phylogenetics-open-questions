# Posterior-guided nominations for phylogenetic MCMC

[Question yang1997-bayesian.1](../../../questions/yang1997-bayesian.1.json)

Yang and Rannala’s 1997 sampler uses rooted labeled histories, so a branching topology can have multiple states with different temporal rankings. Their proposal in Eq. (23) chooses an adjacent rooted NNI topology uniformly, then chooses one of its histories uniformly. In the Discussion they suggest weighting the NNI alternatives by cheap surrogates such as parsimony or the conditional log likelihood at approximate node times. They identify two costs of this change. Scoring alternatives consumes time, and a parsimony score assigns the same weight to every history of a topology. [Yang and Rannala, Eq. (23), Fig. 3, and Discussion pp. 722–723](https://doi.org/10.1093/oxfordjournals.molbev.a025811)

## Published NNI proposals

**Parsimony weights.** X Meyer’s G-stNNI enumerates the two stochastic NNI alternatives at every internal edge of an unrooted binary tree. The CoevRJ implementation at the linked revision assigns a candidate $U$ from $T$ the weight

$$
w(T,U)=10^{-3}+
\left[1+\frac{\operatorname{clip}((P(T)-P(U))/m,-0.1,0.1)}{0.1}\right]^8,
$$

where $P$ is the Fitch tree length and $m$ is the number of alignment sites used by the evaluator. Here $\operatorname{clip}(x,a,b)=\min\{b,\max\{a,x\}\}$. Thus fewer changes give a larger weight within the nontruncated range, and all neighbors receive positive weight. The implementation divides by the sum of candidate weights at $T$, then repeats the calculation at the sampled $U$ to obtain the reverse probability. Its returned proposal ratio is reverse divided by forward. Meyer’s Eq. (2) combines that ratio with the model posterior density ratio. [Meyer 2021, “Parsimony-Guided stNNI and eSPR” and Eq. (2)](https://doi.org/10.1093/sysbio/syab004) · [CoevRJ proposal implementation at fa1355af4c28123bcf06fdb0bc43c90595beca45](https://bitbucket.org/XavMeyer/coevrj/src/fa1355af4c28123bcf06fdb0bc43c90595beca45/src/Utils/MolecularEvolution/TreeReconstruction/Move/GuidedSTNNI.cpp)

**Split-frequency weights.** Meyer’s A-stNNI instead uses estimated marginal posterior split frequencies. It gives more weight to central edges with weak support and to alternative splits with stronger support. The positive offset in Eqs. (3) and (4) gives positive weights even to splits with empirical frequency zero. Eqs. (5) and (6) give the probabilities of the realized forward and reverse edge choices. The paper derives their ratio in the adaptive proposal, and Sec. “Split Frequencies” describes how it updates the guide. [Meyer 2021, “Adaptive stNNI,” Eqs. (3)–(6)](https://doi.org/10.1093/sysbio/syab004)

**Convergence and cost.** On Meyer’s four simulated datasets, G-stNNI improved the coefficient-of-variation efficiency metric by up to 2.5-fold before adjusting for compute time, but took nearly ten times as much computation. A-stNNI improved the same metric compared with uniform stNNI after adjustment for computation on those tests. The paper’s eleven empirical data sets compare proposal mixtures. Their convergence results concern the mixtures, and the largest reported gains cannot be attributed to a single NNI operator. [Meyer 2021, Figs. 7 and 9 and “Proposal Mixture Performance on Empirical Data Sets”](https://doi.org/10.1093/sysbio/syab004)

## Related proposals with different moves

Höhna and Drummond weight candidate fixed-node-height prune-and-regraft and subtree-swap moves on rooted time trees. They estimate a conditional-clade-probability score from a preliminary sample and use it to guide later nominations. Their Eq. (1) divides the reverse normalized candidate weight by the forward one. Their study compares run times to convergence on eleven empirical alignments. The score approximates topology probability and the acceptance step uses the actual posterior ratio for the time-tree state. [Höhna and Drummond 2012, pp. 2–5, Eq. (1), and Tables 3–4](https://doi.org/10.1093/sysbio/syr074)

Zhang, Huelsenbeck and Ronquist give a parsimony-guided SPR proposal. Its first weighting scheme assigns regraft point $i$ a weight $\exp(-\epsilon S_i)$ for a positive tuning parameter $\epsilon$ and the incremental parsimony score $S_i$. Their second weighting scheme also accounts for branch length. The Hastings factor in Eq. (2) normalizes over the respective available regraft branches in both directions. Single chains using their pSPR and pTBR mixtures usually converged about an order of magnitude faster on six selected large empirical alignments than chains using their standard moves, according to their reference-posterior comparison. This is evidence for particular SPR and TBR implementations and data, alongside the distinct NNI cost measurements above. [Zhang et al. 2020, “Subtree Pruning and Regrafting,” Eqs. (1)–(2) and empirical results](https://doi.org/10.1093/sysbio/syaa002)

## Application to the original history-level proposal

Keep Yang and Rannala’s conditional uniform draw of the rank order and assign positive weights to the rooted NNI topology choices. Write $T_i$ for the topology of history $i$, $h(T)$ for the number of histories with topology $T$, $a_i>0$ for the probability of attempting an NNI move, and $Z(T)=\sum_{U\sim T}w(T,U)$ for the sum over allowed NNI neighbors. Their Eq. (23) then has the topology-change form

$$
q_{ij}=a_i\frac{w(T_i,T_j)}{Z(T_i)}\frac{1}{h(T_j)}.
$$

Eq. (20) uses $\min(1,\pi_j q_{ji}/(\pi_i q_{ij}))$ for target history posterior $\pi$. The two normalizers and the history counts enter the correction, even if the score depends only on topology. In particular, the forward and reverse probabilities differ whenever the combined normalizer, weight and history-count factors differ. Both directions have positive proposal probability on the original NNI support. Together with the original within-topology moves and a positive holding probability if needed, the usual finite-state Metropolis–Hastings conditions apply on the connected positive-posterior state space. For $i\ne j$ the accepted transition has stationary flux $\min(\pi_i q_{ij},\pi_j q_{ji})$, which is symmetric. This exact-target statement assumes exact posterior ratios or otherwise valid target-preserving evaluation. The 1997 Monte Carlo integration accuracy is a separate issue. [Yang and Rannala, Eqs. (18)–(23)](https://doi.org/10.1093/oxfordjournals.molbev.a025811)

The published methods resolve the proposal-design request and give examples of acceleration with less costly guides or a different move family. The history-level formula shows how the same weighting idea fits the original ranked state space. The benchmark comparisons apply to the samplers and distributions actually tested.
