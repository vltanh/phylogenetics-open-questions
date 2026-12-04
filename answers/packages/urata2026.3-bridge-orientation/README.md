# Cycle-basis-free orientation

Research draft for [urata2026.3](../../../questions/urata2026.3.json).

The algorithm deletes bridges and enumerates exactly as many reticulation locations within each remaining component as its cycle rank. For any fixed polynomial-time membership test, this gives an exact FPT algorithm with the reticulation count and maximum cycle-basis length as parameters. The algorithm receives neither a cycle basis nor its length. A fixed label-independent class on level-one inputs shows why the total reticulation count by itself is insufficient for a class-generic FPT guarantee unless FPT equals W[1].

- [Draft paper, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference implementation](orientation.py), [finite checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean draft](lean/BridgeOrientation/Main.lean), [Palomar manifest](lean/palomar/BridgeOrientation/formalization.yaml), and [standalone archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 orientation.py examples/triangle.json
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The reference implementation uses numbered vertices and simple connected binary inputs. It supplies a membership predicate for the constructed selector class. The draft Lean statements cover the prescribed-indegree uniqueness, component counts, binomial estimates, and selector equivalence. Bridge decomposition, the selector parser and actual arm orientation, and complexity-theoretic reductions are justified in the manuscript. The eight unfinished theorem bodies are identified in the manifest. Lean and Comparator compilation were deferred.

Tsuyoshi Urata, Manato Yokoyama, Haruki Miyaji, and Momoko Hayamizu posed the question. The-Anh Vu-Le directed the draft with research and writing assistance from OpenAI Codex. The package is licensed under the repository's Apache-2.0 license.
