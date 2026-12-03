# A forest search for stochastic block models with connected blocks

This draft answers [`park2025-sbm-connectivity.1`](../../../questions/park2025-sbm-connectivity.1.json). It searches only partitions with connected induced blocks, preserves the SBM score, and allows the objective to select the number of blocks. The exact marginal score comes from dividing the weight of each representing basis by the product of its block spanning-tree counts and the number of auxiliary choices.

The chain is reversible on the representing bases. It converges to the desired partition law and yields a global constrained minimizer by recording the best visited partition. The finite-time entropy and total-variation bounds depend on the range of the corrected basis weights. The result applies to finite undirected input and positive scores and does not guarantee rapid mixing for arbitrary scores.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Reference sampler](forest_search.py) and [finite checks](checks/verify.py)
- [Lean draft](lean/ConnectedSbmSearch/Main.lean) and [Palomar metadata](lean/palomar/ConnectedSbmSearch/formalization.yaml)
- [Standalone Palomar source archive](palomar-connected-sbm-search.tar.gz)

The reference Python sampler uses exact rational positive weights supplied by the caller. The checked examples enumerate feasible partitions, state multiplicities, stationary marginals and transition flows on small graphs. The package has not been integrated with graph-tool or benchmarked on the original datasets.

There are ten unfinished Lean theorem obligations. The model-to-matroid proof, source entropy contraction, optimizer recurrence and disconnected-host example remain at the manuscript or executable-check level. Lean and Comparator compilation were deferred.

Minhyuk Park, Daniel Wang Feng, Siya Digra, The-Anh Vu-Le, Lahari Anne, George Chacko and Tandy Warnow posed the search question. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the manuscript, reference sampler, checks and Lean draft.
