# Scope and source attribution

Fischer et al., Section 28.2, p. 373, ask for statistical properties under general beta splitting. Aldous defines the one-parameter law and explains its Markov-branching construction. [Survey](https://doi.org/10.1007/978-3-031-39800-1_28), [Aldous](https://doi.org/10.1007/978-1-4612-0719-1_1)

Coronado, Mir, Rosselló and Valiente give the four-leaf split probability in Lemma 4 and the all-induced-quartet expectation and variance in Corollaries 24 and 28. Their statistic sums over all four-leaf subsets. Here each trial is an entire four-leaf clade, so the observed number of trials is tree dependent. [Article](https://arxiv.org/abs/1803.01651)

Aldous model estimation using node split likelihoods predates this draft. Soewongsono, Holland and O’Reilly give a full split likelihood applicable to one or multiple observed trees. Aldous–Pittel Theorem 1.9 gives a fringe-size limit at the critical parameter. The unreviewed Bauman–Rosenberg preprint, Theorem 5.11 (5.23), gives a Yule daughter-count variance by conditioning on the number of clades of the given size. [Likelihood procedure](https://doi.org/10.1007/s11538-022-01072-w), [critical model](https://doi.org/10.1214/24-AAP2112), [Yule basis](https://arxiv.org/abs/2610.40894)

Martínez Coronado's Lemma 1.31 and the companion split-toll paper treat Yule/PDA finite moments. The earlier question .23 draft conditions finite Colless moments on a compatible hierarchy; its case is distinct from estimating the continuous Aldous parameter. [Thesis](https://portalinvestigacio.uib.es/documentos/618a15fb284ce15c8f46422f), [split tolls](https://github.com/vltanh/phylogenetics-open-questions/pull/616)

This draft proves a power-law sufficient condition for fixed-size clade abundance in probability, verifies it across the entire beta family, derives the linear-time four-clade estimator and its self-normalized limit, and calibrates the stated family of binary balance indices. The complete conditional count law and exact confidence-set transfer are derived explicitly.
