# Verifying minimum-face realizations of circular split metrics

[phipps2012.2](../../../questions/phipps2012.2.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source review](SOURCE_AUDIT.md) · [Verification](VERIFICATION.md)

**Partial.** For a valid fixed-order COOP realization of rank \(F\), one can decide optimality in \(2^{O(F\log(F+2))}\operatorname{poly}(L)\) time for binary input length \(L\). Singleton splits do not affect the optimum. Nonoptimality has a short rational witness, placing optimality in coNP. Unrestricted polynomial-time verification and coNP-hardness remain open.

Two circular splits are incident if they cross or share an endpoint. Form a conflict graph on crossing pairs of positive splits. Join two pairs when their union contains nonincident splits. **At most two faces suffice exactly when the conflict graph is bipartite.** Its chromatic number is a lower bound at every rank. For the [nine-taxon instance](checks/examples/three_faces.json), a triangle forces three faces. A stronger certificate using two geodesic fans proves the same rank lower bound even without planarity.

## Check a candidate

Run from the package root with Python 3.11 or newer. The verifier and tests use the standard library.

~~~sh
python3 -B checks/verify_network.py checks/examples/three_faces.json
python3 -B checks/verify_network.py checks/examples/four_faces.json
~~~

The first candidate has minimum cost three. The second realizes the same metric with four faces. The verifier returns `faces`, `minimum` and `optimal`. Invalid inputs produce an error.

| JSON field | Meaning |
| --- | --- |
| `matrix` | Ordered terminal distances, as integers or quoted rational numbers. |
| `edges` | Triples `[u, v, length]` using vertex identifiers from zero. |
| `rotation` | One cyclic list of outgoing darts per vertex. Edge number \(i\) gives dart \(2i\) at its first endpoint and \(2i+1\) at its second. |
| `leaves` | Distinct degree-one vertices in matrix order, starting anywhere on one face. The mirror orientation is allowed. |

A terminal on a polygon vertex uses a zero pendant. To require positive lengths throughout, pass `--strict`. The supplied examples use the zero-pendant convention.

[The support reduction](checks/ports.py) copies one route across ordered endpoint blocks. For a face budget \(F\), `decision.kernel(matrix, F)` either rejects by a rank lower bound or returns unit-weight instances with additive optima, each represented by its order size and gap pairs. The total support has size at most \(216F^2\). A returned list may still exceed the budget in optimum cost. An empty list means cost zero.

For a matrix without a candidate, `decision.minimum(matrix, cap)` in [decision.py](checks/decision.py) returns the optimum if it lies within the cap and `None` otherwise. Its `direct=True` control tries every positive placement composition and bypasses the support reduction and event bounds. Both searches are intended for small face counts. [events.py](checks/events.py) supplies a polynomial lower and upper bound with exact tests through two faces.

## Formal scope

[Lean](lean/CoopVerify/Main.lean) proves the rank inequalities, concrete minimum, support reweighting from fractional routes, conflict and sector lemmas, hub extensions, the ordered-copy coloring lemma, the quadratic size calculation and the compressed search criterion. The [proof map](docs/FORMALIZATION.md) specifies where the argument uses planar constructions and the fractional Okamura–Seymour theorem outside Lean. The running-time analysis and Python implementation are separate from the kernel proofs.

[Challenge](lean/palomar/CoopVerify/Challenge.lean) · [Solution](lean/palomar/CoopVerify/Solution.lean) · [Comparator](lean/palomar/CoopVerify/comparator.json) · [Metadata](lean/palomar/CoopVerify/formalization.yaml) · [Standalone archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematical argument, formal proofs, manuscript and checks.

[Apache-2.0](LICENSE)
