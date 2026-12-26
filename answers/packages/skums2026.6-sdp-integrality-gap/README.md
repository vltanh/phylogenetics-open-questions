# Metric integrality gap of the balanced minimum evolution SDP

Partial research draft for [skums2026.6](../../../questions/skums2026.6.json).

The rooted and unrooted relaxations have metric gap of order `2^K` whenever `(4/3)^K >= 4n`, including the default height cap for sufficiently large inputs. The construction uses strictly positive additive tree metrics. On the unrooted model, the known cut inequalities close the gap on additive metrics and give a factor-two bound on metric inputs at the default cap. The sharp gap for arbitrary nonmetric inputs remains open.

- [TeX draft](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact rational certificates](certificate.py), [checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean draft](lean/BmeSdpGap/Main.lean), [Palomar manifest](lean/palomar/BmeSdpGap/formalization.yaml), and [standalone source archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 certificate.py 32
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The CLI reports rational primal values with certified tree-optimum lower bounds. The Lean statements cover objective masses, the metric envelope, geometric moments, block PSD, nestedness, and exactness inequalities. The witness construction and its full feasibility check are in the manuscript and Python. Nine Lean theorem bodies remain unfinished. Lean and Comparator compilation were deferred.

Pavel Skums posed the question. The-Anh Vu-Le directed the draft with research and writing assistance from OpenAI Codex. The package uses Apache-2.0.
