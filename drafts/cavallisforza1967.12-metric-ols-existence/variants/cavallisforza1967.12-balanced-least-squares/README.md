# Nonnegative ordinary least-squares phylogenies exist for every metric

**Catalogue:** cavallisforza1967.12 (Cavalli-Sforza and Edwards, 1967, p. 564).
**Mathematical status: Claimed.**
**Formal status:** the pinned Lean build passed, and the five balanced-projection and pendant-length targets passed the local axiom audit. The manuscript proves the graph-theoretic instantiation.

For every finite pseudometric on at least three labeled taxa, some unrooted binary topology has an unrestricted OLS fit with all edge lengths nonnegative. More strongly, minimizing over all topologies with internal lengths constrained to be nonnegative and pendants free gives a fit that is unrestricted OLS on every binary refinement of its positive-internal-edge topology. With product pair weights and metric input, the pendant lengths are also nonnegative. This is not a claim that the globally best signed fit is nonnegative: a four-taxon square gives a counterexample. Without the triangle inequality even the three-taxon existence statement fails.

The proof uses a balancing identity for refinements of any polytomy, rather than a termination conjecture for NNI. It shows that an optimal nonnegative fit can be found by enumerating ordinary OLS fits and keeping only nonnegative solutions. Enumeration is exponential, not a polynomial-time solution of the topology search problem.

- [Manuscript](docs/paper.tex)
- [Lean definitions](lean/BalancedOLS/Defs.lean) and [proofs](lean/BalancedOLS/Core.lean)
- [Palomar challenge](lean/palomar/BalancedOLS/Challenge.lean), [solution](lean/palomar/BalancedOLS/Solution.lean), [configuration](lean/palomar/BalancedOLS/comparator.json) and [metadata](lean/palomar/BalancedOLS/formalization.yaml)
- [Prior-work and scope audit](docs/PRIOR_WORK.md)
- [Exact finite checks](checks/verify.py)

The challenge states the paper's abstract finite-dimensional theorem and pendant calculation verbatim in the algebraic representation. The paper proves that the tree model satisfies the abstract hypotheses, using injectivity of split columns, finite polyhedral closedness, and the cut counting identity. The exact checker verified 1,860 cut-coordinate identities and both counterexamples.

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BalancedOLS/comparator.json
cd ..
python3 checks/verify.py
cd docs && pdflatex paper.tex && pdflatex paper.tex
```

The local audit reported only `propext`, `Classical.choice` and `Quot.sound` for the five solution targets. Comparator and NanoDa replay are pending.
