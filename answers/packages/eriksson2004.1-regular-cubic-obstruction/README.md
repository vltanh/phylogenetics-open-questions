# Cubic obstructions on regular rooted trees

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone source](submission/source.tar.gz)

Eriksson's homogeneous toric model observes every vertex and uses the same matrix on every edge. The two witness families have an isolated cubic monomial after equal transition-count columns are identified. The argument shows that generators of degree at most two cannot generate the original toric ideal, for each fixed internal outdegree at least two.

Run `python checks/verify.py` for exhaustive assignment checks at small arities. Run `python checks/verify_independent.py` for recursive transition counts and an independent test of the quadratic and cubic fibers.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The registered results cover the witness trees, transition counts, skeleton minima, conditional fiber arithmetic and the state-ring obstruction criterion. The exact equivalence between all state-label columns and the interval data, and the joint instantiation of the obstruction for every arity, are manuscript results. [Theorem map](docs/CREDITS.md)
