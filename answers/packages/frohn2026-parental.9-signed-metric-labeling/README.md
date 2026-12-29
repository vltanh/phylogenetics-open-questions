# Parental parsimony as uniform metric labeling

For [frohn2026-parental.9](../../../questions/frohn2026-parental.9.json), the Hamming parental parsimony score on a rooted binary network is the optimum of a three-label uniform metric instance minus an explicit constant. For a network on `n` vertices and an alphabet of size `q`, the graph has `O(n q²)` vertices and edges. The construction works at arbitrary reticulation depth. Each feasible lineage assignment has an extension of the shifted cost, and every coloring gives feasible lineage sets whose additive error is at most that of the coloring.

On semi-simplex tree-child networks, boundary tables retain the biological states. For binary characters the resulting signed energy has a pointwise nonnegative binary metric representation after bit flips exactly when its aggregate graph is balanced. This remains true with hidden binary variables. Three labels always suffice. A cut algorithm with branching is fixed-parameter tractable in the minimum number of interactions deleted to achieve balance.

See the [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [source audit](SOURCE_AUDIT.md), [proof map](docs/FORMALIZATION.md), [Comparator configuration](lean/palomar/SignedParsimony/comparator.json) and [metadata](lean/palomar/SignedParsimony/formalization.yaml). The score equivalence uses the published lineage characterization. The construction recovers lineage sets. The additive offset gives no multiplicative approximation guarantee for parsimony.

## Run the construction

In [instances.py](src/instances.py), labels are indexed by vertex. Use `None` at internal vertices and an observed integer at each leaf. Run this example from the package root.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from instances import Network
from uniform import Uniform

net = Network([None, 0, 1], [(0, 1), (0, 2)])
model = Uniform(net, (0, 1))
sets = {0: {0}, 1: {0}, 2: {1}}
z = model.extend(sets)
assert model.safe_decode(z) == sets
print(model.metric.value(z) - model.shift)
PY
```

[Uniform](src/uniform.py) supplies the nonnegative cost vectors in `metric.unary` and edge weights in `metric.edges`. Use the common label set `{0,1,2}`. The routine `extend` takes a feasible lineage and constructs its coloring. Use `safe_decode` on any coloring returned by an optimizer. It reads membership bits up to the cost threshold `shift + len(change)` and uses feasible singletons above it. For a signed binary energy, `ternary_cover` gives a smaller graph with `signed optimum = correction + metric optimum`.

The [signed solver](src/signed_labeling.py) takes `parts = decompose(net)`. Use `pair_tables(parts, alphabet)` for the finite-alphabet dynamic program or `energy = binary_energy(parts)` for binary observations. The call `cost, x = solve_binary(energy)` returns twice the minimum score and an optimal assignment to the free root-component vertices. Use `binary_lineages(parts, x)` to recover the lineage sets. The solver computes a minimum balancing deletion set by iterative compression unless given a suitable deletion set.

## Verification

Install [the pinned numerical dependencies](checks/requirements.txt) in a Python environment. Run from the package root.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
python3 -B checks/package_submission.py
```

The [finite checks](checks/verify.py) compare cut solutions, fixed assignments, deletions and reconstructed sets with independent integer programs and enumeration. The [uniform checks](checks/uniform_models.py) include stacked reticulations, empty internal sets, arbitrary-depth tree-child inputs, bounds on the decoding error, and a separate one-hot optimizer for small metric instances. The [proof map](docs/FORMALIZATION.md) describes the audit, required local Comparator tools and scope of the formal claims.

Martin Frohn posed the question. The-Anh Vu-Le directed the research. The native-program checker and synthetic network examples draw on [PR #1955](https://github.com/vltanh/phylogenetics-open-questions/pull/1955) at commit `2b66c048e0404893007417e613655eb39e966889`.
