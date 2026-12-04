# Duplicate-free cycle-basis orientation

Research draft for [urata2026.2](../../../questions/urata2026.2.json).

Each basis cycle selects a vertex once. A vertex with indegree greater than two may be selected more than once. The algorithm visits the resulting indegree assignments once each by testing extensions with an integral flow. It extends the binary algorithm and gives an exponential speedup over Cartesian-product enumeration on a family with overlapping minimum-basis cycles.

- [TeX draft](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference implementation](weighted_orientation.py), [finite checks](checks/verify.py), and [recorded results](checks/results.json)
- [Lean drafts](lean/WeightedCycleOrientation/Main.lean), [Palomar manifest](lean/palomar/WeightedCycleOrientation/formalization.yaml), and [standalone source archive](submission/palomar-submission.tar.gz)

Run from the package root with Python 3.10 or newer.

```sh
python3 weighted_orientation.py examples/nonbinary-theta.json
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```

The reference implementation accepts an optional cycle basis as ordered vertex lists. With only the edges it computes a fundamental basis. Pass a minimum cycle basis to compare candidate counts with the original algorithm. The callable accepts a polynomial-time class predicate and returns a rooted orientation and its indegree excess if one exists.

The Lean draft states the finite rank inequality, matching, prefix and counting steps, and the profile-count estimate. The graph construction, the integral flow implementation, and the end-to-end complexity argument are in the manuscript. The seven unfinished theorem bodies are listed in the manifest. Lean and Comparator compilation were deferred.

Tsuyoshi Urata, Manato Yokoyama, Haruki Miyaji, and Momoko Hayamizu posed the question. The-Anh Vu-Le directed the draft with research and writing assistance from OpenAI Codex. The package uses the repository's Apache-2.0 license.
