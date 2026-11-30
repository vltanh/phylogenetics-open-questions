# Quadratic reconstruction and consensus for compressed 1-nested networks

**Result status: Claimed.** The requested quadratic reconstruction and O(tn²) consensus improvement are claimed for the complete source-compatible input class. This is a source-reviewed research draft; Lean remains uncompiled.

**Question:** `huber2023-computing.3`, DOI [10.7155/jgaa.00633](https://doi.org/10.7155/jgaa.00633), Discussion, p. 560.

**Result.** Reconstruct the authors' exact canonical network from an NC1–NC5-compatible set-pair system of `M` pairs on `n` taxa in deterministic `O(Mn+M+n)` time. Their bound `M ≤ 3n−2` gives `O(n²)`. Replacing the cubic reconstruction stage improves their complete consensus algorithm from `O(tn²+n³)` to **`O(tn²)`**, with the original thresholds `(1/2, 2/3)` and the same output.

The algorithm sorts pairs by decreasing `(|S|,|H|)`, scans one pointer per taxon, identifies minimal members of each nonempty-H fibre, and emits the exact Hasse arcs plus the missing arc of every one-sided cycle. Array-backed binary tries give deterministic grouping. The production routine takes compatibility as an input promise; the expensive compatibility checker is a separate diagnostic.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Production reconstruction routine](implementation/reconstruct.py), [small input example](implementation/example.json).
- [Complete Lean proof draft](lean/QuadraticConsensus/Main.lean), split into definitions, order, scan, covers, completion, and arithmetic.
- [Standalone Palomar challenge](lean/palomar/QuadraticConsensus/Challenge.lean), [matching solution](lean/palomar/QuadraticConsensus/Solution.lean), [comparator](lean/palomar/QuadraticConsensus/comparator.json), and [v0.4 metadata](lean/palomar/QuadraticConsensus/formalization.yaml).
- [Submission instructions](docs/SUBMISSION.md), [source audit](docs/SOURCE_AUDIT.md), [theorem map](docs/THEOREMS.md), [verification record](docs/VERIFICATION.md).
- [Reproducible submission archive](submission/palomar-submission.zip) and [checksums](submission/SHA256SUMS).

## Verification status

The new mathematical argument was independently reviewed by a second AI agent. The Lean files are **source-reviewed drafts, uncompiled and not kernel checked**, as requested. The proof development and solution contain no `sorry`, `admit`, custom axioms, or external proof certificates. Only the standalone challenge has its 12 intentional target placeholders.

The formal graph result is actual adjacency equality on the same labelled vertices, including the source Algorithm 3 guard and one-sided-cycle completion. Existing source Theorems 12/19 supply the compressed-network/encoding interpretation; source Lemma 21 supplies the size bound. These credited results are not introduced as opaque Lean axioms. Runtime phase accounting is a conventional paper proof; Lean proves the exact scan-write bound and finite budget inequalities, not Python execution or word-RAM operational semantics.

All 56 compatible systems through three taxa and 360 additional valid systems on four through nine taxa pass independent source-versus-fast Hasse and completed-graph checks. The 416 systems contain 1,172 reticulation vertices in total. The checker independently recomputes actual descendant and strict-descendant leaf sets. The production bitstring routine passes the same cases.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 implementation/reconstruct.py implementation/example.json
python3 checks/check_package.py
```

`check_package.py` additionally uses PyYAML and jsonschema when available to validate the metadata against the included official v0.4 schema. No command above invokes Lean. Optional future elaboration, comparator and axiom-audit commands are in `docs/SUBMISSION.md`; none was executed for this draft.

The TeX/PDF, Lean source, implementation, metadata and checks are kept in one question directory, following `fischer2025-perfect.3-fixing-taxon-extremum`.
