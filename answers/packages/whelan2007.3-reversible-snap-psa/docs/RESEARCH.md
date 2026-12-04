# Research record for whelan2007.3

## Exact source

Whelan (2007), “Refinement”, pp. 730–732 and Fig. 2, defines SNAP as cutting an orphan forest at a node or branch centre and reconnecting it. The radius can be measured in edges or evolutionary distance. Their implemented depth-two node case can have six orphan subtrees and 105 candidate topologies. A branch centre at depth one gives four-subtree NNI. “Resampling”, p. 732, plucks a random count of taxa with probabilities based on tree-fit distance residuals, optionally refines the residual tree, and reinserts the taxa by partial stepwise addition. Conclusion, p. 739, proposes transferring both strategies to maximum parsimony and Bayesian inference and explicitly mentions SNAP MCMC at any radius. [Original paper](https://doi.org/10.1080/10635150701611134)

The draft gives exact Metropolis proposals for both neighbourhoods and an exact maximum-parsimony score on the same connector or insertion edges. It proves failure of proposal symmetry for an uncorrected raw depth-two node move. Its auxiliary forest fixes only the outside components and, in a length-labelled version, their lengths and the transported internal vector. Faster integer-depth sampling comes from identifying legal centres explicitly with their output reconnections. The evolutionary-distance version enumerates the possible reconnections. The PSA transfer truncates the count to keep at least three leaves and replaces greedy attachment by positive edge probabilities for Bayesian inference.

## Primary precedents

Zhang, Huelsenbeck and Ronquist (2020), “Subtree Pruning and Regrafting”, Eqs. (1)–(2), give exact Hastings ratios for parsimony-weighted SPR. Their candidate branches are regrafts of a single pruned subtree. The weights are normalized over the appropriate branch set in both directions. When the pruned component is one taxon, this is a precedent for the reattachment part of PSA on a fixed backbone. It does not give the multi-taxon pluck trace or a SNAP connector sampler. [Parsimony-guided SPR and TBR](https://doi.org/10.1093/sysbio/syaa002)

Meyer (2021), Eq. (2) and “Parsimony-Guided stNNI and eSPR”, gives target-corrected stochastic NNI and extending SPR proposals, including split-frequency-adaptive moves elsewhere in the paper. Branch-centred depth-one SNAP uses the same three possible reconnections as NNI. The higher-radius centre multiplicity problem is separate. The catalogue already records these published methods for `yang1997-bayesian.1` and `huelsenbeck2002-potential.1`. [Adaptive tree proposals](https://doi.org/10.1093/sysbio/syab004)

Sankoff (1975), §3, derives minimum-cost recursion on a supplied tree. Applying the recursion to each retained component supplies a conditional cost vector. The manuscript shows how these vectors yield exact scores for SNAP and PSA without recalculating the retained components for each local candidate. [Sankoff's recursion](https://doi.org/10.1137/0128004)

## Repository and verification

The catalogue held no outcome for this ID. The all-state PR snapshot and live searches for the stable ID, the full SNAP name and the SNAP/Markov and PSA/Bayesian pairings produced no exact outcome. The neighboring questions address different aspects of the original likelihood search. The primary literature survey found tested SPR, TBR and NNI proposals, including the precedents above.

The executable checks compare the counting table to independent exhaustive connector-and-centre enumeration through six leaves, with ordinary and nontrivial orphan components. They verify six symmetric proposal matrices on all 105 six-tip trees, local versus whole-tree parsimony scores for 6,720 binary characters and tree combinations, and all ordered PSA traces for a five-taxon posterior with synthetic state-dependent weights. An exact evolutionary-radius prototype, large-tree mixing comparisons and calibration remain outside these experiments. Lean and Comparator were deferred.
