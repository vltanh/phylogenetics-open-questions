# Source and model audit

[Geiß et al.](https://doi.org/10.1007/s00285-018-1260-8), Section 6, Problem 1 on page 1486, set separate bounds on vertices removed, deleted arcs and inserted arcs. Here vertices are fixed. The equal-cap specialization of their problem is NP-hard by the ranking reduction. A separate threshold treats the sum of the costs. Theorem 3 gives polynomial recognition for the NP certificate.

[Hellmuth, Stadler and Thekkumpadan Puthiyaveedu](https://arxiv.org/abs/2306.06878) present the Fitch cotree condition and investigate partial and confidence-weighted inputs. The [journal abstract](https://doi.org/10.1007/s10878-026-01452-1) describes partial Fitch graphs. The proof here uses a fully specified tournament and nonnegative symmetric prices on changed entries. The model equivalence follows from direct code and tree constructions in the paper and Lean.

[Charbit, Thomassé and Yeo](https://perso.ens-lyon.fr/stephan.thomasse/liste/feedback.pdf) prove tournament feedback arc set NP-hard. Every order leaves an acyclic graph on deleting its backwards arcs. Any feedback arc set contains the backwards arcs of a topological order of the remaining digraph. Nonnegative weights make ranking and minimum feedback-set cost coincide.

[Kenyon-Mathieu and Schudy](https://cs.brown.edu/people/wschudy/papers/fast_conf.pdf) give a polynomial-time approximation scheme for tournament feedback arc set. The application here uses unit prices. Both prices paid by a ranking are exactly its backwards weight. Therefore the same approximation ratio holds for the sum and maximum objectives. The symmetric integer price identity requires no approximation assumption.
