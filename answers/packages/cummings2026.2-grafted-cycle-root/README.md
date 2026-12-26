# Rooting level-1 networks with long cycles from quintet concordance factors

For [cummings2026.2](../../../questions/cummings2026.2.json), the [manuscript](docs/paper.pdf) gives generic rooted-topology identifiability for binary level-1 networks with at least one cycle and every cycle of length at least five after root suppression. The model has independent inheritance, positive finite lengths in coalescent units, interior inheritance parameters and one sample per taxon.

Given the semidirected topology, reconstruction works throughout that parameter range. Each selected quintet isolates a cycle. Signed probability contrasts determine the projected root. If it is pendant, a rational expression gives the sixth power of the root-to-cycle attenuation. Comparing these values identifies the precise bridge, even for a tree between different cycles. Shorter cycles, general higher-level networks and inference from estimated probabilities remain outside the result.

The global search `locate_global(cycles, bridges, decode)` uses at most $2\lceil\log_2 N\rceil$ adaptive queries for $N$ candidate edges. Cutting the top cycles at their hybrids gives a binary tree on which each direction is determined by a panel or by paired pendant measurements. For $n$ taxa, $N \le 2n+2\lfloor(n-2)/3\rfloor-3$. The bound assumes the semidirected input is already available.

See the [TeX](docs/paper.tex), [supporting literature and tests](docs/RESEARCH.md), [proof map](docs/FORMALIZATION.md), [Lean guide](lean/README.md) and [source bundles](SUBMISSION.md).

## Exact queries

[Network reconstruction](src/network.py) takes the cycles as ordered vertex tuples with the hybrid first, the bridges as pairs of vertices and a query function. Taxon labels are the names of the degree-one vertices. On a requested tuple of taxa, return the archive root index and the pendant attenuation raised to the sixth power, or `None` for the numerical field on a cycle root. [The decoder](src/transversal.py) computes that reply from exact rational probabilities in Table 1 order. It assumes membership in the specified model.

For example, with `src` on the Python path, the following synthetic reply reports the central gap of a five-cycle.

```python
from network import locate_network

cycles = [(0, 1, 2, 3, 4)]
bridges = list(enumerate("ABCDE"))

def reply(taxa):
    assert taxa == tuple("ABCDE")
    return 6, None

assert locate_network(cycles, bridges, reply) == frozenset((2, 3))
```

For a probability oracle `cf`, use `lambda taxa: root_response(cf(taxa))` with `root_response` from `transversal`. The `adaptive` option selects balanced panels or a fixed cover, and `centroid` selects paired comparisons or a terminal sweep. [The single-cycle interface](src/root_edge.py) accepts attachment blocks and returns an edge or the minimizing taxon set.

## Verification

From the package directory, with the dependencies in [requirements.txt](checks/requirements.txt) installed, run

```sh
python3 -B checks/verify.py
python3 -B checks/kingman.py
python3 -B checks/networks.py
python3 -B checks/sync_palomar.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

For a comparison with the source polynomials and the [pinned image solver](https://github.com/vltanh/phylogenetics-open-questions/tree/aab182797c110e99ec09815d862e86a06aecd506/answers/packages/cummings2026.4-five-cycle-images), run the following from the package directory with that solver as a sibling package.

```sh
python3 -B checks/replay_quintets.py ../cummings2026.4-five-cycle-images
```
