# When hardwired clusters identify a network and how to recognize temporal realizations

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

On any structural class, hardwired multiset Robinson–Foulds distance is a metric exactly when the local child-union equations admit at most one orbit of admissible arc sets and tip assignments per cluster multiset. For reduced time-consistent tree-child networks a polynomial closure test decides existence and uniqueness and gives witnesses of ambiguity. A uniform hybrid outdegree cap guarantees separation exactly when the cap is at most one. For networks with path-cluster comparability the criterion reduces to preserving shortcut arcs.

The temporal model allows a hybrid with a tree child to have a hybrid child at the same time. Requiring a tree step between successive hybrid events suffices for separation. The obstruction at outdegree two persists with binary hybrid indegrees. Metric classes can also admit shortcuts inconsistent with any such clock. Biological assumptions and time resolution determine the relevant structural class.

## Reconstructing from a multiset

[The temporal solver](temporal.py) takes a JSON array of clusters on standard input. Repeat a cluster for every occurrence. The recognition test returns `infeasible`, `unique` or `ambiguous`. The optional `--count` uses exponential enumeration of hybrid sets.

```sh
echo '["xyzw","xzw","yzw","zw","w","x","y","z","w"]' | python3 -B temporal.py --count
```

These clusters have three realizations. With the indegree of each hybrid fixed at two, only the choices of a single additional parent at the lower hybrid remain. The [marked reconstruction](solve.py) uses a different assumption on shortcut endpoints.

Lean verifies local realization, multiset and order matching, shortcut recovery, the temporal degree threshold, the cover clock and parent-choice characterizations, least hybrid closure, uniqueness and the incoming subset product. Construction of slots from raw input, iteration cost, the interpretation of orbits and biological implications are manuscript arguments.
