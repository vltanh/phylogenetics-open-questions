# Matching certificates for lower bounds on phylogenetic parsimony

[Warnow's question](../../../questions/warnow2005.3.json) asks how to bound the gap between a heuristic tree's score and the optimal number of changes. For a feasible score $U$ and a lower bound $L$ on the same search space, the gap is at most $U-L$.

The [paper](docs/paper.pdf) gives an exact answer for binary sites whose smaller state class is a pair. Combine repeated pairs, and let $W$ be their total weight. A graph on taxa records which pairs can be cherries given the required splits and a prescribed tree on previously placed taxa. If $M$ is its maximum matching weight, the optimum is $2W-M$.

A cherry that crosses a binary split forces a change on one of its pendant edges. If the crossing cherries leave a taxon on the smaller side uncovered, another change is necessary. For $m$ disjoint unit pairs exhausting a smaller side of a split of weight $w$, the optimum is $\min(2m+w,m+mw)$. At $m=512$ and $w=2$ the bound certifies the score $1026$ of a tree displaying the split.

The [examples](checks/verify.py) include balanced sites where a gap remains. Practical performance on general alignments is open.

## Verification

~~~sh
python3 -B checks/verify.py
python3 -B checks/package.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
~~~

The [proof map](docs/FORMALIZATION.md) connects the [TeX](docs/paper.tex) to the [Lean statements](lean/ParsimonyMatching/Main.lean) and explains the graph interpretation, the matching algorithm and the role of linear programming duality. See the [source notes](docs/SOURCES.md), [Comparator specification](lean/palomar/ParsimonyMatching/comparator.json) and [metadata](lean/palomar/ParsimonyMatching/formalization.yaml).
