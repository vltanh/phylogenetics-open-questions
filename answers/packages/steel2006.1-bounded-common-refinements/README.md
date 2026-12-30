# Short-edge parsimony on bounded-degree common refinements

For [steel2006.1](../../../questions/steel2006.1.json), the draft gives a partial result for the original equal-edge two-state model. Suppose the generating tree and a rival both refine a common tree of maximum degree D. At a common flip probability up to 1/(240 D⁴), the expected score gap is at least p/2 per differently resolved vertex of the common tree. On ℓ independent sites the chance that the particular rival ties or wins is at most exp(−ℓp/(32 D³)).

The tree pair can differ in arbitrarily many parts. The manuscript shows how to compare each replacement under the original generating law, even when other regions already use the rival resolutions. Explicit pairs with common degree five have unbounded TBR distance. The existence of a positive probability that handles all rival topologies remains open. [Original question, §9.9, p. 178](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/max_pass.pdf#page=16), [Earlier single-TBR comparison](https://github.com/vltanh/phylogenetics-open-questions/pull/717).

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Finite replay](checks/verify.py)
- [Draft Lean definitions](lean/CommonRefinements/Defs.lean) and [results](lean/CommonRefinements/Results.lean)
- [Standalone Palomar source](submission/palomar-source.tar.gz)
- [Formalization scope](docs/FORMAL_SCOPE.md) and [credits](docs/CREDITS.md)

Run the check with Python 3 and its standard library.

    python checks/verify.py

The replay checks 158,062 one-error Fitch cases and all 512 flip histories on a six-taxon comparison with two block replacements. It separately checks the displayed score gap on six gadget family sizes. Four Lean library proofs remain unfinished. Lean elaboration and Palomar Comparator were deferred.
