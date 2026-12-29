# A quadratic approximation gap for the minimum-cut trace heuristic

For n singleton rows and one row of length two, the minimum-loss heuristic earns 24n − 10 for n at least five, even with a choice of direction at each step. The optimum for n at least seven is n times binomial(n,2) plus h(4n + 1 − h), where h is the ceiling of n/2. All edge weights lie between n and 4n.

Partial for kececioglu1993.5. The gap holds for minimum immediate loss and for adaptive choices of end. The question includes other simple variants. The construction supplies no hardness bound on maximum weight trace.

[Paper](../../../answers/packages/kececioglu1993.5-greedy-trace-obstruction/docs/paper.pdf) · [Proof map](../../../answers/packages/kececioglu1993.5-greedy-trace-obstruction/docs/FORMALIZATION.md)

## Restrictions on source selection

Under full row order, a forest on three rows forces an unbounded gap even with adaptive direction. Under immediate succession, every rule restricted to sources can lose all cross edges on unit-weight instances with rows of length at most three.

[Source selection and least-cut obstructions](../../../answers/packages/kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut/docs/paper.pdf) · [Proof map](../../../answers/packages/kececioglu1993.5-greedy-trace-obstruction/variants/kececioglu1993.5-trace-cut/docs/FORMALIZATION.md)
