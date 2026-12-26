# Adaptive trinet assembly for simple rooted level-2 networks

For [trimounet.3](../../../questions/trimounet.3.json), a deterministic algorithm starts from the labels and uses $O(n\log n)$ rooted trinet requests on a simple binary strictly level-2 component. A tournament finds a generator-preserving trinet, then side and order tests reconstruct the labeled network. A supplied reduced hierarchy of cut arcs permits the same query bound for assemblies of simple components. Parsing a large raw marker can take extra time.

For $M$ distinct queries on the exact run, $k$ independent repetitions with coverage at least $\rho$ and conditional accuracy at least $1/2+\eta$ give failure probability at most $M(1-2\rho\eta^2)^k$. Errors for different keys can be dependent within a repetition. A bound using individual reporting probabilities allows arbitrary replacements after sampling. Inferring the topology reports from loci, handling permanently missing required markers and discovering a general hierarchy remain open here.

The [manuscript](docs/paper.pdf), [source](docs/paper.tex), [literature review](docs/RESEARCH.md) and [proof map](docs/FORMALIZATION.md) specify the assumptions and the boundary of the formal results.

## Using the assembly code

[reconstruct](src/assembly.py) takes distinct labels and a function returning a rooted directed graph on each queried label triple. Vertices are dictionary keys, with sets of outgoing neighbors as values. Leaves have their labels as keys. It returns the shape, sink names, orientation witness if needed, side words and request count. Graphs are considered up to label-preserving rooted isomorphism.

For a synthetic example run the following with `src` on the Python path.

```python
from assembly import build, reconstruct, restrict

labels = tuple("abcd")
graph = build("2a", ("d",), (("b", "a"), (), ("c",), (), ()))
shape, sinks, witness, words, calls = reconstruct(
    labels, lambda q: restrict(graph, labels, q)
)
assert build(shape, sinks, words) == graph
assert calls <= 4
```

The example simulates access to the markers by restricting a known input. Its simulation cost is separate from the assembly bound. `discover_seed` and `assemble` expose the stages individually. `voted_oracle` groups bounded-size observations by labeled topology, ignores erasures represented by `None` and requires a strict majority among covered observations. A missing requested answer raises `IncompleteMarker`. `partial_order` checks exact comparisons separately for ambiguity.

`marker_failure_bound(laws, tilt, replacements)` bounds the failure probability for one marker under targeted replacements. Each pair in `laws` gives unconditional correct and wrong probabilities for an independent repetition. The remainder is the probability of erasure. Use exact fractions, a fixed tilt at least one and a nonnegative integer replacement allowance. Sum the bounds over the exact trace.

[assemble_hierarchy](src/hierarchy.py) takes a nested tuple with string leaves and a rooted trinet oracle. Each internal tuple lists at least two cut-arc children. The component assignments and correctness of the hierarchy are input assumptions. Raw exact markers may have many reticulations. The code normalizes singleton cut arcs before reading each quotient.

## Verification

From the package directory, run

```sh
python3 -B checks/verify.py
python3 -B checks/trinets.py
python3 -B checks/sync_palomar.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The [Lean guide](lean/README.md) describes the verification interfaces. See [source bundles](SUBMISSION.md) for the archive and integrity checks.
