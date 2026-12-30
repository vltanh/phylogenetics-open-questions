# Block parsimony on phylogenetic networks

[FTMPPN and PSPN in nakhleh2005-reconstructing.2](../../../questions/nakhleh2005-reconstructing.2.json) · [kelk2019.2](../../../questions/kelk2019.2.json) · **Claimed** · **AI reviewed and Lean verified**

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source and scope](SOURCE_AUDIT.md) · [Verification](VERIFICATION.md)

When every taxon has a specified symbol at every site, choosing a common displayed tree for a block admits an efficient polynomial-time approximation scheme on binary phylogenetic networks of each fixed level \(k\). This includes level one with three exits per gall. Each block can have its own display. This score uses a supplied network and partition.

The scheme first removes unobserved parts with one exit. For any two extensions of the observed words, the sum of their vertexwise Hamming distances is at most \(4k+1\) times the sum of their parsimony scores. Holding the words on selected distance layers fixed splits the optimization into bounded regions. Exact optimization between these boundaries and averaging across shifts give a \(1+1/a\) guarantee for every positive integer \(a\). With binary weights the best shift contracts the excess over the target ratio geometrically. The dependence on the region size can be large even at level one.

## Choosing a method

| Setting | Algorithm |
| --- | --- |
| Narrow effective width \(b\) | [`exact`](checks/solve.py) groups columns up to alphabet permutation and uses min-plus Hamming transforms. After compression, a block on \(N\) vertices with \(p\) symbols takes \(O(2^k N(b+1)p^b)\) operations. |
| Wide data | [`certificate`](checks/forest.py) solves separate batches and chooses a single parent at each reticulation minimizing their combined charge. The excess over the batch lower bound equals the sum of the conflicts before reoptimization. [`search`](checks/forest.py) branches on conflicts, returning a certified interval under a node budget and the exact optimum without one. |
| Fast baseline | [`fixed`](checks/forest.py) optimizes any supplied display in \(O(Npm)\) time for \(m\ge1\) sites. Its score is at most \(k+1\) times optimum even for wildcard masks. |
| Fully observed leaves | [`scheme`](checks/scheme.py) implements the approximation scheme. [`descent`](checks/scheme.py) permits shorter bands for local improvement, including on data with masks. The scheme's ratio requires the full shift bound and fixed observations. |
| Transfer selection | [`augment`](checks/augment.py) constructs a network from a species tree with integer times. A greedy matching of transfer candidates earns at least one third of the best savings when each block uses at most one transfer from the matching. The reported lower bound on cost covers all acyclic binary augmentations within budget. |

## Example

Use Python 3.10 or later with assertions enabled. [`Network`](checks/network.py) takes vertex parent lists in topological order. The root is vertex zero. The two parents of a reticulation correspond to bits zero and one. A row gives the symbols for one observed tip. Symbols start at zero, `None` is a wildcard and an iterable gives the allowed set. The optional weights are nonnegative integers.

~~~sh
PYTHONPATH=checks python3 -B - <<'PY'
from network import Network, alignment
from solve import exact, partition
from forest import certificate, search
from scheme import scheme

net = Network([(), (0,), (0,), (2,), (2,), (3,), (3, 4), (4,), (6,)])
data = alignment(net, 2, {1: [0, 0], 5: [1, 0], 7: [0, 1], 8: [1, 1]})
print(partition(net, data, [[0], [1]])[0])
c = certificate(net, data, width=1)
print(c.lower, c.tension[6], c.refined.cost)
for out in (exact(net, data), search(net, data).solution, scheme(net, data, a=2)):
    print(out.cost, out.bits[6])
    out.check(net, data)
PY
~~~

The private score is 2. The incoming arcs of vertex 6 support competing splits, giving tension 1 and shared score 3. Either parent attains this score. The returned `words` and `bits` give a replayable witness on the original graph.

[Lean results](lean/BlockParsimony/Main.lean) · [Challenge](lean/palomar/BlockParsimony/Challenge.lean) · [Solution](lean/palomar/BlockParsimony/Solution.lean) · [Comparator](lean/palomar/BlockParsimony/comparator.json) · [Metadata](lean/palomar/BlockParsimony/formalization.yaml) · [Source archive](submission/palomar-source.zip) · [Checksum](submission/SHA256SUMS)

Luay Nakhleh, Guohua Jin, Fengmei Zhao and John Mellor-Crummey posed the network scoring problem. Steven Kelk, Fabio Pardi, Celine Scornavacca and Leo van Iersel asked the approximation question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, proofs, manuscript and executable checks.
