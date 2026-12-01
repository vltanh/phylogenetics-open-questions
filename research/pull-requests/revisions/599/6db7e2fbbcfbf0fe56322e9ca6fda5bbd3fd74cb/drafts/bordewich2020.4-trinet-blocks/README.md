# Constructing level-1 networks from sparse trinets at bounded treewidth

**Claimed.** The third open question in §5.1 of the Dagstuhl seminar report asks for a fixed-parameter algorithm for constructing level-1 networks from nondense trinets. The [paper](docs/paper.pdf) shows that treewidth of the taxon co-occurrence graph is such a parameter. It gives an exact algorithm for the more general objective of maximizing the weight of exactly displayed trinets, binets or larger constraints. [Original problem, p. 150](https://doi.org/10.4230/DagRep.9.10.134)

The [Python solver](code/solve.py) accepts a supplied tree decomposition and returns an optimal score and a witnessing network. The paper uses an existing treewidth approximation to obtain a decomposition and derives the uniform running time of $2^{O((w+1)\log(w+2))}\operatorname{poly}(|I|)$. The structural parameter permits arbitrarily large biconnected co-occurrence graphs even when its value is two. The general exponential algorithm, tiny-cycle polynomial algorithm and unrestricted hardness are due to Huber et al. [Earlier trinet results](https://doi.org/10.1007/s00453-015-0069-8) · [Decomposition algorithm](https://doi.org/10.1137/130947374)

## Run the checks

Run `python -B code/check.py` from this directory. The checks cover 10,845 directed-graph restrictions, 467,640 decorated restrictions, 18,762 compatible joins, and 1,296 single-label pastes. Forty weighted instances match exhaustive search on four taxa, and six branching or path-shaped three-bag instances match exhaustive search through all 20,280 five-taxon networks.

The `maximize` function takes parent-first bags, a list of parent indices with `None` at the root, and pairs of an ordinary network and a nonnegative integer weight. The [network constructors](code/networks.py) implement leaves, unordered forks and galls with a bottom and two ordered sides. The branch construction in the check script exercises this interface.

## Formalization

The [twenty-one Lean targets](lean/TrinetBlocks/Results.lean) cover graph expansion and cleaned restriction, the separator extension criterion, the obstruction with identical binets, the weighted dynamic program, its exact feasibility criterion for positive weights, and state-size and incidence-width bounds. The draft has thirteen explicit proof obligations. No Lean build, comparator execution, or kernel replay has been run. The [Palomar metadata](lean/palomar/TrinetBlocks/formalization.yaml) documents the exact scope of the draft. The complexity analysis of bit operations and the external treewidth approximation are in the paper.
