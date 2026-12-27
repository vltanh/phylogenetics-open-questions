# Recovering temporal phylogenetic networks from clusters recorded together

**Claimed. AI reviewed and Lean verified.** [Nakhleh and Wang](https://doi.org/10.1007/11567752_6) ask how accurately a network can be reconstructed from clusters and trees. Here the target is its rooted, leaf-labelled topology. The model is binary and temporal. Every branching vertex has a tree edge to a child, possibly a leaf.

The complete display set determines exactly the following graph on ordinary vertices. Draw an arc from `u` to `v` for each nonempty directed path from `u` to `v` whose internal vertices are all reticulations. Different binary resolutions of consecutive reticulations can have identical displays. Without consecutive reticulations the graph has a unique binary lift. A separate decoder for this tree-child case uses the displayed restrictions on three and four labels.

Keeping track of which clusters occur in the same tree matters. Pooled clusters can be identical for different temporal tree-child topologies on four labels. Nested pairs from individual trees suffice, even with incomplete records, provided each arc's pair of full descendant sets is witnessed. At fixed level and positive fixed local observation rates, a logarithmic number of independent records suffices for high probability recovery of the compressed topology. The bounds allow dependence within a record and quantify the effect of adversarial replacements. For level-one tree-child networks on $3g$ leaves, full tree records with local probability at least $\eta$ give minimax error of order $\min\{1,g\Pr[\mathrm{Binomial}(m,\eta)\le 2b]\}$ under $b$ adaptive replacements in $m$ observations. This includes randomized reconstruction.

* [Paper](docs/paper.pdf), [TeX](docs/paper.tex) and [source conventions](SOURCE_AUDIT.md)
* [Proof map](docs/FORMALIZATION.md), [Lean library](lean/SampledNetwork.lean) and [executable decoders](checks/reconstruct.py)
* [Challenge](lean/palomar/SampledNetwork/Challenge.lean), [Solution](lean/palomar/SampledNetwork/Solution.lean), [Comparator](lean/palomar/SampledNetwork/comparator.json) and [metadata](lean/palomar/SampledNetwork/formalization.yaml)
* [Verification](VERIFICATION.md), [standalone archive](submission/palomar-source.zip), [checksum](submission/palomar-source.sha256) and [license](lean/LICENSE)

## Try the decoders

Run from the package root with Python 3. The example uses a single reticulation feeding leaf `x`. The switched trees pair `x` with `a` or `b`.

```sh
PYTHONPATH=checks python3 -B - <<'PY'
from reconstruct import binary_lift, decode, nested, patterns, recover

labels = "abx"
tips = {frozenset([x]) for x in labels}
trees = [tips | {frozenset(pair)} for pair in ("ax", "bx")]
pairs = {p for tree in trees for p in nested(labels, tree)}
diagram = decode(labels, pairs)
print(sorted("".join(sorted(c)) for c in diagram[0]))
arcs, leaves = binary_lift(labels, diagram)
restricted = {p for tree in trees for p in patterns(labels, tree)}
other_arcs, other_leaves = recover(labels, restricted)
assert len(arcs) == len(other_arcs) == 7
assert leaves.keys() == other_leaves.keys()
PY
```

The diagram has vertices `a`, `abx`, `ax`, `b`, `bx` and `x`. Inserting a reticulation above `x` gives the original network. The decoders assume legal inputs with the required observations. They do not test whether arbitrary data fit the model. [Executable checks](checks/verify.py) compare reconstructed arcs by labelled topology.

The-Anh Vu-Le directed the work. The question is due to Luay Nakhleh and Li-San Wang.
