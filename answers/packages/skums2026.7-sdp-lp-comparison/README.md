# Balanced minimum evolution LP and SDP comparison

Partial research draft for [skums2026.7](../../../questions/skums2026.7.json).

At four taxa and the default height cap, the facet-strengthened LP and native SDP project to two explicit nested simplexes. Their maximum objective separation is (4/3). For (n=2^K), the package computes exact cut values for the native SDP and height-capped tree optima. The unrestricted facet LP has value one on the same cut. The largest split gaps grow as (K/3+o(K)) unrooted and (2K/3+o(K)) rooted.

- [TeX draft](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact split evaluator](comparison.py), [checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean draft](lean/BmeRelaxationComparison/Main.lean), [Palomar manifest](lean/palomar/BmeRelaxationComparison/formalization.yaml), and [standalone source archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 comparison.py 3 3
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The two CLI inputs are the height (K) and split size (p). The Python checks cover exact rational PSD constraints, 343 quartet objectives, 4,094 balanced split sizes, and 39,374 label assignments. The Lean draft records the finite inequalities used in the argument. Eight theorem bodies are unfinished. Lean and Comparator compilation were deferred.

Pavel Skums posed the question. The-Anh Vu-Le directed the draft with research and writing assistance from OpenAI Codex. The package uses Apache-2.0.
