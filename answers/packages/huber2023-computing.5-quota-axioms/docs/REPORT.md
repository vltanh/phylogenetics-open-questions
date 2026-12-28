# Scope and source analysis

[Huber, Moulton and Spillner, Section 6, page 560](https://doi.org/10.7155/jgaa.00633) ask for axiomatic properties of consensus on 1-nested networks in the tradition of tree consensus. [Day and McMorris](https://doi.org/10.1137/1.9780898717501) set out the general framework. The [hierarchy result of McMorris and Powers](https://doi.org/10.1016/j.mathsocsci.2008.12.003) motivates the use of decisive families. For networks, ordinary and reticulate features have different compatibility tests. A dependency from a reticulate feature to an ordinary one couples the two decisions.

## Domain

The common taxon set and the electorate are finite and nonempty. Names may influence decisions. Repeated ballots are permitted in the axiomatic characterization. The distinct-input quota results use pairwise different encodings. For one taxon there is only one ballot. For two taxa every ordinary feature is compulsory, and the possible reticulate directions exclude each other. Hence only the reticulate family can vary, and pairwise intersection is sufficient in that case.

The source's Definition 2 fixes the graph convention. A vertex with indegree two may have outdegree greater than one. Sections 2 and 4 identify compression classes with compatible encodings up to label-preserving isomorphism. The [formal domain](../lean/QuotaConsensus/Defs.lean) uses Definitions 8 and 10 directly. In particular, `PairOK` requires exactly one alternative. `Forbidden` covers containment of the union in a third strict component as well as disjointness from it. In the containment case, three taxa suffice for the decisive-family obstruction.

The graph interpretation invokes the published Theorem 12. The Lean theorems concern the encoding, and do not formalize that correspondence or the decoding algorithm. The result on adding taxa adjoins new labels while retaining the original root pair and all original pairs. Arbitrary label deletion and consensus on inputs with unequal taxon sets are outside its scope.

## Strength of the axioms

Decisive neutrality compares support for features across profiles. Merely renaming the taxa imposes a weaker constraint. For three or more taxa, every voter subset can support a fixed reticulate feature and its ordinary stem. The representation is therefore unique even for named voters and nonmonotone rules. Under anonymity the greatest output at each profile is the set-pair output of Algorithm 1. Adding responsiveness characterizes the integer threshold rules.

Commutation with ballot intersections permits different veto voters for the two kinds. For example, requiring voter $i$ for ordinary pairs and both $i$ and $j$ for reticulate pairs gives a compatible rule. Invariance under pooling two ballots has a different consequence. Together with unanimity it forces strict consensus, even without a feature-by-feature decision axiom.

## Thresholds and repairs

[Lemma 20 on page 555](https://www.jgaa.info/index.php/jgaa/article/download/paper633/2319/2126) specifies separate lower bounds on $p$ and $q$. The proof of (NC3) gives stem support above $q$. The stem needs support above $p$. At $(3/4,2/3)$, the profile in the [figure](paper.pdf) gives a reticulate pair and its stem support exactly $3/4$. The reticulate pair survives and its stem does not. The graph check in [verify.py](../checks/verify.py) recovers the ballots in figure order. The default values used by Algorithm 1 satisfy $p\le q$.

The exact real region holds both for arbitrary normalized weights and for equal weights on distinct inputs of unrestricted size. With a fixed electorate the support grid matters. For example, at $m=3$ the quotas $(3/4,2/3)$ both require unanimity. The same quotas fail at $m=4$. The distinct-input construction uses an intermediate root containing a label unique to the voter, preserving the supporters of every test pair.

Whenever both extremal repairs are compatible, every missing stem can be added or its whole dependent group deleted. Under positive prices all optimizers arise by making a cheapest choice in each group. With zero prices extra edits can be free. The lower bound and the exhibited optimizer still hold. This analysis concerns individual set-pair edits, with no assertion about graph edit distance.

## Computation

The [implementation](../algorithms/consensus.py) uses exact rational scores. The linear work observation in the paper counts operations on interned pairs and unit-cost arithmetic. The executable includes separate compatibility tests, construction of keys and output sorting. Its runtime, graph tests and examples are outside the kernel. See the [proof map](FORMALIZATION.md) for mathematical coverage and [verification guide](VERIFICATION.md) for reproducible checks.
