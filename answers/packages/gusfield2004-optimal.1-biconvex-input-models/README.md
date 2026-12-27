# Biconvex graph subroutines: input size and entry access

**Partial answer.** The entry-query bounds are AI reviewed and Lean verified.

Question `gusfield2004-optimal.1` asks for linear-time biconvex recognition and minimum node cover after giving an `O(v²)` bound. The original passage does not specify an input representation.

| Input and task | Conclusion | Provenance |
| --- | --- | --- |
| Adjacency lists: recognition and minimum vertex cover | `O(v + e)` | Published algorithms preceding the question; credited below |
| Individual adjacency entries: recognition | `Ω(v²)`, even for a connected tree versus one added edge | Explicit caterpillar / induced-six-cycle family |
| Individual adjacency entries: exact cover value | `Ω(v²)`, even on connected sparse chain graphs with optimum 2 or 3 | Explicit double-star family |
| Same access: cover approximation factor below `3/2` | The same lower bound | The output size separates optimum 2 from optimum 3 |

For a family with `pq` candidate entries, every correct deterministic algorithm queries all `pq` on the baseline. A finite randomized algorithm with error at most `ε` on **every** input makes at least `(1 − 2ε)pq` expected baseline queries. Queries may be adaptive, repeated, and interspersed with unlimited computation. Taking balanced `p,q` gives the quadratic order. Reading the entire matrix supplies the matching order upper bound.

The exact edge count, neighbor lists, degrees and a convex ordering are not supplied by the entry oracle. In particular, the exact edge count would disclose which side of these promise families was supplied. The graphs have linearly many edges, but this does not make an adjacency matrix searchable in linear time.

## Prior bounds for explicit graph input

Booth–Lueker's consecutive-ones algorithm gives input-size-linear biconvex recognition by testing each side. Lipski–Preparata give the relevant matching and biconvex-ordering algorithms. Abbas–Stewart explicitly describe their `O(v + e)` recognition and matching bounds. The usual alternating-reachability pass converts a maximum matching to a minimum cover in `O(v + e)`.

- [Booth–Lueker (1976)](https://doi.org/10.1016/S0022-0000(76)80045-1)
- [Lipski–Preparata (1981)](https://doi.org/10.1007/BF00264533)
- [Abbas–Stewart (2000), Section 3](https://doi.org/10.1016/S0166-218X(99)00217-6)
- [Original question, Gusfield–Eddhu–Langley (2004), Section 3.1](https://doi.org/10.1142/S0219720004000521)

This package records prior input-size bounds and proves an elementary input-access obstruction. The literal source question remains unresolved because its intended representation is unspecified. It does not claim a new galled-tree reconstruction algorithm, a new list-input matching algorithm, or an optimal end-to-end bound for processing the original sequence matrix. A compressed conflict-graph representation is a separate input model.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Lean definitions](lean/BiconvexInput/Defs.lean), [literal graph proofs](lean/BiconvexInput/Graphs.lean), [adaptive-query proof](lean/BiconvexInput/Queries.lean), and [main results](lean/BiconvexInput/Main.lean).
- Independent [Challenge](lean/palomar/BiconvexInput/Challenge.lean), [Solution](lean/palomar/BiconvexInput/Solution.lean), Comparator configuration and v0.4 metadata.
- [Paper and Lean statements](docs/PAPER_LEAN_MAP.md), [research audit](research/AUDIT.md), and [verification record](VERIFICATION.md).
- [Palomar instructions](SUBMISSION.md), reproducible archive, manifest and checksum.

## Formal status

Entry queries reveal individual adjacency cells, with no degree, edge-count or ordering information. Randomized trees use finite seeds and per-input error bounds. The source question leaves the representation unspecified, so the catalogue answer remains partial.

AI review checked the chain graphs, the induced six-cycle obstruction, the transcript induction and the common-seed error bound. Lean verified the library and Solution using only standard axioms.

The [verification record](checks/integration-verification.json) documents acceptance of the target statements by NanoDa and the default Lean kernel. The [verification guide](VERIFICATION.md) describes the finite graph checks and axiom audit.

## Reproduction

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/check_package.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BiconvexInput/comparator.json
```

The project pins Lean and Mathlib to `v4.37.0-rc1`. The archive checker requires PyYAML and jsonschema. Run it before rebuilding the PDF or regenerate the archive from the desired PDF with `python3 checks/build_package.py`.

## Credits and license

See [credits](docs/CREDITS.md) and the [Apache-2.0 license](LICENSE).
