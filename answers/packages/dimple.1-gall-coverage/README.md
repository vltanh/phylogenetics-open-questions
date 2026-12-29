# Which selected subnetworks identify a rooted network?

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Sources](RESEARCH_NOTE.md) · [Verification](VERIFICATION.md)

The [DIMPLE identifiability question](../../../questions/dimple.1.json) asks what a divide-and-conquer reconstruction can recover. The experiment here observes the exact rooted topology on each chosen set of taxa, using the lowest stable ancestor and retaining internal blobs with one exit. The target is a recoverable binary network. A unary blob above the lowest stable ancestor of all taxa would be invisible even on the full set.

## Coverage rules

A family covers a set if some selected subset contains it.

| Input | Exact uniform test |
| --- | --- |
| True tree of blobs, fixed guide, level at most $k$ | At each branching vertex, map every selected set to the outgoing ports it occupies. The ordinary restriction tables on these masks must distinguish the allowed simple components. This finite test covers the full class of recoverable expansions, even with arbitrarily long hidden unary chains. |
| All guides, with or without the true guide supplied | For $k\ge1$ and $n\ge3$, cover all $d_k(n)$-sets. The order is three for levels one and two. It is four at levels three and four when $n\ge4$. At higher levels compute it by the finite deletion test on simple components of at most $k$ ports. |
| Simple gall with at least three ports | Cover the triples meeting the allowed hybrid set. A specified hybrid requires exactly the triples through it. |
| Additional data and hereditary records | For every pair of worlds with the same auxiliary data but different topologies, cover one of its minimal distinguishing sets. |
| True unmarked guide at level one with all local representative rooted triple laws | A pair must be co-observed at each vertex of degree two or three. Larger vertices can be decoded from the laws alone under the paper's positive-length, independent-inheritance model. |

For $n\ge3$ and $k\ge1$ the order satisfies
$
\min(n,3+\lfloor k/3\rfloor)\le d_k(n)\le \min(n,\max(3,k+1),\max(4,k)).
$
At $k\ge3n-9$, even the true guide and every proper restriction together can leave the topology ambiguous. The [chain construction](checks/chain.py) gives distinct binary networks whose two sides can be exchanged up to any missing label.

The proof gives polynomial reconstruction for fixed $k$ from an all-guide cover. For unit items of capacity $s$, the optimal order of the number of partitions covering all $d$-sets is $\Theta_d((n/s)^{d-1})$ when $d\le s\le n$. The grouping model uses raw first-fit permutations after pruning and splitting.

The cleaned seed topology in the pinned [DIMPLE utility](RESEARCH_NOTE.md#cleaned-seeds) can agree for different three-port galls even on every subset. Equality of cleaned topologies can also fail to project onto a smaller set. The coverage rules use exact rooted restrictions.

## Try a guide and a schedule

Use Python 3.10 or later from the package root. Internal guide vertices are tuples of children, with distinct non-tuple labels as leaves.

```sh
PYTHONPATH=code python3 -B - <<'PY'
from guide import guide_witness, uniform_order
from gall_coverage import schedule, first_fit

guide = ((0, 1, 2), (3, 4), 5)
family = [(0, 1, 2), (0, 3, 5), (3, 4)]
assert guide_witness(guide, 1, family) is None
path, pair = guide_witness(guide, 1, family[:-1])
assert path == (1,)

d = uniform_order(8, 4)
assert d == 4
orders = schedule(range(8), capacity=5, d=d)
print(first_fit(((i, 1) for i in next(orders)), 5))
PY
```

[Guide tests](code/guide.py) return a colliding pair at a failing vertex or `None` if the local maps are injective. Enumeration is intended for small components. [Path extraction](code/factor.py) takes a guide and genuine observations with covered sibling pairs and returns the edge words and local mask tables. [Ideal data](code/ideal.py) computes finite witness menus. [Rooted laws](code/laws.py) gives an exact rational pivot decoder. [Grouping](code/gall_coverage.py) supplies the schedules and per-set probability.

## Proof scope

The Lean library proves the finite criteria, gall word model, cancellation and alignment arguments, signal comparisons and schedule bounds. For the chain construction it proves the counts, nonisomorphism and explicit single-deletion isomorphisms. The paper derives the deletion graphs and verifies the blob structure. The guide and all-level results in Lean take the path equations, generator data, exposure and graph reductions specified in the [proof map](docs/FORMALIZATION.md). The graph arguments proving these hypotheses, the interpretation of coalescent laws and the complexity analysis are in the paper. The claims concern ideal information. The behavior of an inference heuristic on estimated data is outside the experiment.

[Challenge](lean/palomar/GallCoverage/Challenge.lean) · [Solution](lean/palomar/GallCoverage/Solution.lean) · [Comparator](lean/palomar/GallCoverage/comparator.json) · [Metadata](lean/palomar/GallCoverage/formalization.yaml) · [Source archive](palomar-source.zip) · [Checksum](palomar-source.sha256)

Ziyun Guang, Nicolae Sapoval, Zhi Yan, Mark Kessler and Luay Nakhleh posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, writing, Lean and executable checks.
