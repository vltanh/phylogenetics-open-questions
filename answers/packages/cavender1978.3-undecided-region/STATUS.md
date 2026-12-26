# Scope

For randomized decisions on quartet parsimony counts, minimax regret measures excess noncommitment against the best uniformly valid procedure at each law. At one site and $0\le\alpha\le2/3$ the exact optimum is $\tfrac34(\min\{5\alpha/2,(5\alpha+1)/4,\alpha+1/3\}-3\alpha/2)$. For $N$ independent sites the grid $j^2/(2m^2)$ yields additive gaps at most $15N/(1+m^2)$ for regret and $5N/(1+m^2)$ for weighted abstention.

Minimax regret needs no weights on tables and compares only rules obeying the same global error constraint. The results use randomized quartet rules, a fixed branch vector across independent CFN sites and a prescribed error level. They leave the exact deterministic design and the choice among losses open.

Lean derives nonnegative coefficients from the quartet experiment, proves the multiplicative risk and weighted design bounds and transfers each regret comparison. It verifies the one-site envelope inequalities and symmetric witness conditions. The law-by-law reduction, interpolation of oracle witnesses and linear program implementation are outside these targets.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
