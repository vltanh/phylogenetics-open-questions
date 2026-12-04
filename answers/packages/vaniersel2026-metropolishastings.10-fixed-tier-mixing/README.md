# Local fixed-reticulation mixing

Partial research draft for [vaniersel2026-metropolishastings.10](../../../questions/vaniersel2026-metropolishastings.10.json).

The walk uses rooted subtree prune-and-regraft and two-endpoint relocations on an auxiliary fixed-rank network space allowing parallel arcs. Its trace on simple networks is reversible for the uniform topology law and mixes in a polynomial number of transitions at each fixed reticulation count. The paper gives a bound on the expected number of auxiliary steps per trace transition.

- [TeX draft](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Executable sampler](local_walk.py), [checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean draft](lean/FixedTierMixing/Main.lean), [Palomar manifest](lean/palomar/FixedTierMixing/formalization.yaml), and [standalone source archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 local_walk.py 3 1 5
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The CLI takes a leaf count, reticulation count, and number of trace transitions and reports its last state and the underlying step count. A short CLI run is an example trajectory. The proof bound concerns the fixed-rank uniform model with auxiliary multigraph states. Mixing for the source's simple-only proposals and for Bayesian posterior targets remains open.

Seven Lean proof bodies remain unfinished. Lean and Comparator compilation were deferred. The graph staging and exact paired-marker codes are in the manuscript and Python.

Leo van Iersel, Remie Janssen, Mark Jones, Yukihiro Murakami, and Christopher Reichling posed the question. The-Anh Vu-Le directed this draft with research and writing assistance from OpenAI Codex. The package uses Apache-2.0.
