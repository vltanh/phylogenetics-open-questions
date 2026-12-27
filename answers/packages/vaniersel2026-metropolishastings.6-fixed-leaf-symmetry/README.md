# Symmetric and asymmetric networks at fixed leaf count

Partial research draft for [vaniersel2026-metropolishastings.6](../../../questions/vaniersel2026-metropolishastings.6.json).

At fixed leaf count, both the symmetric and asymmetric network counts grow as `exp(r log r + O(r))`. The paper gives factorial constructions, exact marked-gadget counts, and an upper bound on the frequency of contractible symmetry gadgets under reciprocal-automorphism weighting. The limiting symmetry probability for the uniform topology law remains open.

- [TeX draft](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact small-tier census](census.py), [checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean draft](lean/FixedLeafSymmetry/Main.lean), [Palomar manifest](lean/palomar/FixedLeafSymmetry/formalization.yaml), and [standalone source archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 census.py 2 5
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The census independently checks published network totals and reports exact group-order counts. The Lean draft states the finite counting steps; the graph constructions, recovery arguments, and asymptotics are in the manuscript. Seven Lean theorem bodies remain unfinished. Lean and Comparator compilation were deferred.

Leo van Iersel, Remie Janssen, Mark Jones, Yukihiro Murakami, and Christopher Reichling posed the conjecture. Josep Batle classified the low-rank motifs, and Hao Yu and Louxin Zhang provide tabulated totals. The-Anh Vu-Le directed this draft with research and writing assistance from OpenAI Codex. The package uses Apache-2.0.
