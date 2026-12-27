# How many tree-child networks share their tripartitions?

[Question cardona2008-tripartitions.1](../../../questions/cardona2008-tripartitions.1.json) · **Claimed** · **AI reviewed and Lean verified**

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](docs/VERIFICATION.md)

For rooted binary tree-child networks on $n\ge2$ labelled leaves, the largest family of nonisomorphic networks with identical arc tripartition **multisets** has size $(n-2)!$. Given one network, the [matching formula](lean/TripartitionFibres/Permanent.lean) counts its entire class. The multiset determines a labelled reachability order. Only the assignment of shortcut parents can vary, and the dominator sets give an independent test for each candidate arc.

For arc **sets**, write $N=n-1$ and $D=(2N-1)!!$. The maximum class size lies between $D/(2N+1)^{2\lfloor\sqrt N\rfloor+1}$ and $D$. Its logarithm is $n\log(2n)-n+O(\sqrt n\log n)$. The exact set maximum for general $n$ remains open. The [B and AB weights](lean/TripartitionFibres/Decorations.lean) leave both equivalence relations unchanged in the binary class.

Allowing arbitrary hybrid indegree gives an infinite set class already on two leaves. For each fixed $n\ge3$ the largest multiset classes can grow exponentially in the number of vertices. These [examples](lean/TripartitionFibres/WeightedWords.lean) preserve the weights simultaneously. They belong to the tree-child networks of [Cardona, Rosselló and Valiente, Sections 3, 9 and 10](https://doi.org/10.1016/j.mbs.2007.11.003). The source poses the quantitative question on page 369. Its separation theorem for incomparable hybrid parents concerns a class without shortcuts.

## Computing a multiset class size

The small-instance implementation in [verify.py](checks/verify.py) takes an ordered list of leaf vertices and a set of arcs. It infers the root, checks the degree constraints and tries every matching. This example compares a fixed-order completion with a network constructed by inserting hidden donors.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from verify import Network, reduction, layers, layouts
order, leaves, base, donors, targets = reduction(2)
network = Network(sorted(leaves), base | {(0, 2)} | set(zip(donors, targets)))
print(network.permanent())
words, pivots = layouts([0, 1])
family = [layers(word, pivots) for word in words]
print(len(family), len({g.descriptors()[0] for g in family}))
PY
~~~

The first line prints `2`. The second prints `3 1`, meaning the layouts give a single common support. The [regression output](checks/results.json) includes exhaustive small binary tree-child families, path weights, fixed-order completions and constructions with arbitrary indegree.

[Lean project](lean/TripartitionFibres.lean) · [Challenge](lean/palomar/TripartitionFibres/Challenge.lean) · [Solution](lean/palomar/TripartitionFibres/Solution.lean) · [Comparator](lean/palomar/TripartitionFibres/comparator.json) · [Metadata](lean/palomar/TripartitionFibres/formalization.yaml) · [Source archive](palomar-source.tar.gz) · [Checksum](SHA256SUMS) · [License](lean/LICENSE)

Gabriel Cardona, Francesc Rosselló and Gabriel Valiente posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, manuscript, formalization and executable checks.
