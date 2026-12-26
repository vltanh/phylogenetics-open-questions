# Reconciliation on a fixed transfer graph with unresolved and simultaneous branchings

For a supplied time-consistent species graph, the draft minimizes duplication, loss and transfer cost with independently marked hard and soft gene and species vertices. Hard events place descendants on ancestral copies with at most one descendant per copy per exit. Arbitrary hard degrees take polynomial time. The algorithm is fixed-parameter tractable in total soft species degree excess and maximum soft gene degree and returns a witnessing scenario.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/gorecki2004.5.json) · [Binary cost conventions](../gorecki2004.4-leaf-occurrences/README.md)

## Inputs and witness

In [refine.py](refine.py), `solve(gene, graph, root, costs, loss_rule="2018")` accepts a normalized time-consistent graph with unary recipients suppressed. Apply the family restriction first if the problem requires it. Leaves are strings. Host vertex IDs map to leaf labels, `("speciation", *children)` for soft branching, `("hard", *children)` for simultaneous branching or `("donor", vertical, horizontal)`. Each original species branching has one resolution shared by all unfolded copies. The input must already satisfy the timing and endpoint conditions of [Górecki](https://doi.org/10.1145/974614.974656). The solver checks reachability and acyclicity of the normalized graph.

Gene tuples allow rooted binary resolutions. Use `Hard((child, ...))` for a simultaneous event. Each departing ancestral copy can send at most one child down a given exit. Its unused ordinary exits incur losses. At a donor the default charges for a horizontal departure without vertical continuation. The `"2004"` option omits that initial loss. Both conventions charge transfer plus loss on intermediate horizontal passage. Costs are nonnegative integers or fractions in duplication, loss and transfer order.

```python
from refine import Hard, solve

graph = dict(a="a", b="b", c="c", root=("hard", "a", "b", "c"))
value, host, witness = solve(Hard(("a", "b", "c")), graph, "root", (1, 1, 1))
assert value == 0
```

The return value consists of the optimum, the resolved host and a pair of a start vertex and nested choices. A branch lists a route and child plan per child. Route zero stays and positive routes are exit positions starting at one. A `("pass", p, plan)` step follows exit `p` on a path. `Leaf` identifies the gene occurrence by input traversal order starting at zero. Prepend any path to the start vertex to choose an unfolded copy. An infeasible instance returns `(inf, None, None)`. Use `soft_score` for the value alone.

Run `python3 -B verify.py` for checks against explicit unfolded placements, exhaustive assignments, the source example, a conflict between independent resolutions and the costs of decoded witnesses. The [Jacox et al. paper](https://pubmed.ncbi.nlm.nih.gov/28073758/) concerns gene resolutions. [Stolzer et al.](https://doi.org/10.1093/bioinformatics/bts386) model incomplete lineage sorting as well as transfer.

## Proof map

Lean proves the capacity and LCA equivalence, row packing, binary local fees, exact reduction of attainable hard-event costs to capacitated assignment, midpoint convexity, search cuts and the assignment dual certificate. It proves the independent child and alternative minimization principles for the soft recurrence. The manuscript establishes the graph interpretation, recursive enumeration, Hungarian algorithm, traceback and complexity. Scores in Lean are integers after scaling rational weights.

[Defs](lean/BranchDLT/Defs.lean) uses a distinguished stay option. In [Opt](lean/BranchDLT/Opt.lean) the set of costs for an unavailable child state is empty. The capacity coefficient is nonnegative for both local toll rules. [Bellman](lean/BranchDLT/Bellman.lean) treats feasible child costs as independent once the shared host and top partition are fixed.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/BranchDLT/Solution.lean). The [Challenge](lean/palomar/BranchDLT/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `BranchDLTChallenge` | Manuscript or source |
|---|---|
| `endpoint` | Section 3, oriented option pairs |
| `orient` | Section 3, oriented option pairs |
| `balance` | Lemma 1, balanced assignments |
| `convex` | Lemma 1, balanced assignments |
| `monotoneCapacity` | Lemma 1, balanced assignments |
| `sizeLoad` | Section 2, LCA and simultaneous copies |
| `pack` | Section 2, LCA and simultaneous copies |
| `ancestry` | Section 2, LCA and simultaneous copies |
| `compose` | Section 4, shared resolutions and child minima |
| `envelope` | Section 4, shared resolutions and child minima |
| `shared` | Section 4, shared resolutions and child minima |
| `vertical` | Sections 2 and 3, event costs and capacities |
| `horizontal` | Sections 2 and 3, event costs and capacities |
| `binary` | Sections 2 and 3, event costs and capacities |
| `splitPrice` | Sections 2 and 3, event costs and capacities |
| `tighten` | Sections 2 and 3, event costs and capacities |
| `searchValue` | Sections 2 and 3, event costs and capacities |
| `hardOpt` | Section 3, exact reduction at a hard vertex |
| `rise` | Section 3, convex search and duality |
| `cut` | Section 3, convex search and duality |
| `assignment` | Section 3, convex search and duality |
