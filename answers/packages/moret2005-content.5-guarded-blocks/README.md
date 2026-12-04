# Exact signed-reversal parsimony for guarded blocks

A partial answer to [moret2005-content.5](../../../questions/moret2005-content.5.json). With a common extant layout of independently reversible blocks separated by fixed guards, the unrestricted optimum for weighted fixed-tree inversion or DCJ parsimony is the sum of one binary parsimony optimum per block. All optimal internal genomes preserve the layout when edge weights are positive. Equality in the adjacency bound constrains every optimal operation path. The paper also proves a cost gap for leaving the family and gives an extension to weighted transpositions.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) state and prove the results. The [prior-work audit](RESEARCH.md) distinguishes previous inversion and DCJ solvers, conserved interval restrictions, and the SCJ algorithm. Arbitrary terminal order, duplications, and indels remain beyond the model.

Run `python checks/verify.py` for the finite checks. The checker independently searches all small linear signed words, circular words, and DCJ matchings, compares 1,536 weighted quartet instances to the binary score, and checks equality, the exit bound, the unguarded example, and the recognition procedure.

The draft Lean code states the abstract adjacency certificate and its oriented linear reversal and linear-reference DCJ instances. The geometric identification of circular representations and the multichromosomal layout version are in the manuscript, as are recognition and the mixed-weight rigidity argument. Seven library proofs remain open. Lean and Comparator compilation were deferred.

The [standalone Palomar source archive](submission.zip) includes the pinned dependencies, Challenge, Solution, metadata, paper and checks. Bernard M. E. Moret, Jijun Tang and Tandy Warnow posed the question. OpenAI Codex derived and drafted the result under The-Anh Vu-Le's direction.
