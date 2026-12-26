# Joint cherry branching for agreement forests on multiple trees

For arbitrarily many binary forests on the same labels, a draft obtains $O((1+\sqrt{2})^{K-1}N)$ time for rooted inputs and $O(3^{K-1}N)$ for unrooted inputs, where $K$ bounds the number of components and $N$ is the total input size. For disconnected inputs the common refinement of the component partitions can lower the initial budget further.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/shi2014-parameterized.1.json) · [Published bound](../shi2014-parameterized.1-rooted-maf/README.md)

## Computing a forest

Use Python 3.10 or later. The [array solver](fast.py) accepts a collection of forests. Each forest is a list of binary bracket expressions. Use every integer label from zero through `n-1` exactly once in each forest. A bare label denotes a singleton component. For an unrooted tree suppress the top bracket. For a rooted tree keep that bracket. If a planted root leaf is present, place it on one side of the top pair of its component, or in a singleton component.

```python
from fast import minimum

trees = [[((0, 1), (2, 3))], [((0, 2), (1, 3))], [((0, 3), (1, 2))]]
assert minimum(trees, 1) is None
assert len(minimum(trees, 2)) == 2
```

The output is a minimum partition of order at most the supplied bound, or `None` if no such partition exists. Use `rooted=True` for rooted inputs. Restrict any input to the returned blocks to recover the agreement forest.

[fast.py](fast.py) uses array buckets, postorder scans, explicit stacks and parent pointers. It implements the linear work per node described in Section 5 on the word RAM. The [reference solver](solve.py) uses sets of splits and recursive calls for small examples. Run `python3 -B check.py` for independent [cut enumeration](check.py), checks of the returned partitions and tests on deep trees.

## Proof map

Lean proves the local branch alternatives for quartet and triple profiles under the edge and attachment hypotheses. It verifies singleton symmetry from cut conditions, color restriction and expansion under cherry contraction identities, group costs, selection of a minimum witness under cost-preserving lifts and branch coverage, recurrence inequalities and the node and time bounds for searches with valid tests, local coverage, charges and linear work per node. The manuscript constructs the search and witness lifts from binary forests and analyzes the scans. The executables are separate.

[Definitions](lean/JointArms/Defs.lean) encode a partition by a coloring. `PathData` specifies how a chosen cherry and arm assignments determine quartet tests. `Planted` records the additional rooted triple test. `Short` is the local cut condition of Lemma 4. A `Run` carries the local feasibility equivalences, affordable positive branch costs and normalized weight inequality. Section 6 explains the graph interpretation.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/JointArms/Solution.lean). The [Challenge](lean/palomar/JointArms/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `JointArmsChallenge` | Manuscript or source |
|---|---|
| `splitCherry` | Section 3, joint attachment choices |
| `sameCell` | Section 3, joint attachment choices |
| `joined` | Section 3, joint attachment choices |
| `unrooted` | Section 3, joint attachment choices |
| `rooted` | Section 3, joint attachment choices |
| `trim` | Section 3, cut conditions for deletion |
| `cutIff` | Section 3, cut conditions for deletion |
| `shortPath` | Section 3, cut conditions for deletion |
| `relabel` | Section 3, singleton exchange |
| `singletonChoice` | Section 3, singleton exchange |
| `degree` | Section 3, arm count |
| `meet` | Section 2, partition refinement and shared edges |
| `monotone` | Section 2, partition refinement and shared edges |
| `overlap` | Section 2, partition refinement and shared edges |
| `pay` | Section 2, partition refinement and shared edges |
| `groups` | Section 3, order after attachment |
| `parameters` | Sections 1 and 4, branching number |
| `simple` | Section 4, recurrence bounds |
| `rootedRate` | Section 4, recurrence bounds |
| `unrootedRate` | Section 4, recurrence bounds |
| `shortRate` | Section 4, recurrence bounds |
| `budgetShift` | Section 1, published excess budget |
| `shiftWeight` | Section 4, recurrence bounds |
| `searchBound` | Sections 4 and 5, induction on the search |
| `linearTime` | Sections 4 and 5, induction on the search |
| `restrictValid` | Sections 3 and 6, common cherry reduction |
| `expandValid` | Sections 3 and 6, common cherry reduction |
| `restrictOrder` | Sections 3 and 6, common cherry reduction |
| `expandOrder` | Sections 3 and 6, common cherry reduction |
| `bestChild` | Section 4, minimum witness selection |
| `startingOrder` | Sections 2 and 5, initial partition |
