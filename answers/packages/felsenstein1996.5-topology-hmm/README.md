# Detecting changes of topology along an alignment

**Outcome for `felsenstein1996.5`.** McGuire, Wright and Prentice (2000) developed the proposed hidden Markov model (HMM). Its hidden state at each alignment column is a phylogenetic topology. Boundaries between runs in a maximum a posteriori state path estimate where the local tree changes. The authors give this formulation on p. 159. [McGuire, Wright and Prentice, pp. 159–170](https://doi.org/10.1089/10665270050081432)

## Source and scope

Felsenstein and Churchill distinguish their rate-category model from the proposed topology model in “Possible Future Extensions,” p. 100. The observation is a column of already aligned sequences. Recombination, gene conversion and horizontal transfer are listed as possible causes of a change in local topology. The inferential target is the position of that change. The same paragraph cites Hein's earlier parsimony algorithm and calls attention to the number of possible trees. [Original article](https://doi.org/10.1093/oxfordjournals.molbev.a025575) · [Author manuscript, pp. 22–23](https://felsenst.github.io/papers/hmc/hmc.pdf#page=22)

## Model and algorithm

Husmeier and Wright (2001), pp. 403–405, Eqs. (1)–(8), spell out a model with $K\ge2$ candidate topologies. Let $e_i(t)$ be the probability of observing column $i$ on tree $t$, given its branch lengths and the substitution model. Start the chain uniformly, stay in the current topology with probability $\nu$, and switch to any particular different topology with probability $(1-\nu)/(K-1)$. Conditional on the hidden path, the column likelihoods multiply. If $A_{st}$ is the resulting transition probability, the most likely path ending at state $t$ has joint probability

$$
D_1(t)=e_1(t)/K, \qquad
D_i(t)=e_i(t)\max_s D_{i-1}(s)A_{st}.
$$

Backtracking the maximizing predecessors yields a most probable path for the fitted model. A boundary occurs between $i$ and $i+1$ whenever their decoded states differ. For four labels, the three possible unrooted binary trees give a complete state set. The authors also estimate branch lengths and the transition parameter by expectation maximization. [Husmeier and Wright, §§2–3](https://eprints.gla.ac.uk/85651/1/85651.pdf#page=4)

Boussau, Guéguen and Gouy (2009) address the state-count concern in PhyML-Multi. The user supplies the number of tree states. The program initializes the trees, searches their topologies and parameters using the joint HMM likelihood, and segments the alignment. A state may recur, so two tree states can delimit more than two segments. The search for the trees is heuristic. Even with fixed trees, the decoded path is an estimate. Events preserving local topology are invisible to this change criterion, and different mechanisms can produce the same change. [Boussau, Guéguen and Gouy, Eq. (3), Algorithm 1 and pp. 71–75](https://doi.org/10.4137/EBO.S2242)

## Record history and attribution

The Formal Phylogenetics catalogue supplied the question and its source location. A search of the local answers, package map and open and closed PR titles and descriptions through PR 729 found no earlier registration for this ID. A related contribution on `snir2009.1` studies conditions for aggregating switching states on a specified network. [PR 30 at its reviewed source revision](https://github.com/vltanh/phylogenetics-open-questions/tree/77934367f5df72bffc2937bcc0d32a5c7937fb1c/snir2009.1-uniform-hmm-aggregation)

The cited authors receive credit for the models and algorithms. OpenAI Codex checked the source passage, matched its inference target to the published models and prepared this literature record. The relationship records a proposed full resolution pending the catalogue's assessment process.
