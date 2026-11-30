# Local compatibility with a linear family of missing quartets

Research draft for catalogue question **alon2014.4**, from Alon, Snir and Yuster, *On the compatibility of quartet trees* (2014), Section 6, p. 1506, [DOI](https://doi.org/10.1137/130941043).

## Result

For a thin partial quartet system on at least five taxa, suppose distinct missing four-sets share at most one taxon. Then the system is compatible exactly when every three specified quartets are compatible; its compatible binary tree is unique. It suffices to check triples on at most six taxa. This gives an exact O(n^5) recognition and reconstruction algorithm, returning either the unique tree or an incompatible set of at most three observed quartets. Two missing four-sets sharing two taxa already permit a thirteen-quartet counterexample. An explicit construction permits m² missing four-sets on 7m taxa.

This is a positive-class answer, not a classification of arbitrary missing patterns. The original paper already treats dense negative examples. Prior-art screening did not locate this linear-hole result; historical priority and human expert review remain pending.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean development](lean/LinearQuartets), with explicit finite certificates and a general soundness proof.
- [Independent Palomar Challenge](lean/palomar/LinearQuartets/Challenge.lean), [Solution](lean/palomar/LinearQuartets/Solution.lean), [Comparator configuration](lean/palomar/LinearQuartets/comparator.json), and [v0.4 metadata](lean/palomar/LinearQuartets/formalization.yaml).
- [Research and proof mapping](RESEARCH.md), [submission instructions](SUBMISSION.md), and [verification receipt](checks/verification.json).
- [Executable recognition/reconstruction prototype](checks/solve.py).

## Verification status

**Source-reviewed, uncompiled Lean draft.** No Lean compilation, kernel replay, executed axiom audit, Comparator/NanoDa run, or Palomar submission is claimed. Library and Solution contain complete proof scripts without admitted proofs or custom axioms. The twelve `sorry` placeholders occur only in the independent Challenge.

Exact Python checks passed for 22 finite pruning certificates; all 405 one-hole five-table assignments; 1,575 valid six-tree/deletion cases; 3,150 corrupted six-table cases; all 286 triples in the counterexample; and 60 reconstructed trees on 7–12 taxa. A separate implementation using literal unrooted trees and shortest-path four-point tests independently verified the five/six profile lists, the full-minus-one local theorem, and the counterexample. These finite checks support the unrestricted-n patching proof; they do not replace it.

The formal representation uses a complete quartet table whose every five-restriction is one of the fifteen binary tree tables. The classical equivalence with actual binary trees is an explicit literature dependency. Python extraction, Newick generation, and machine-operation accounting are outside the Lean proof. All numbered paper results have matching formal statements; algorithmic consequences are explained separately.

## Run exact checks and the prototype

Python 3.11 or later, standard library only:

```bash
python checks/verify.py
python lean/scripts/source_audit.py
python checks/solve.py examples/compatible-five.json
```

Input taxa are integers 0 through n−1. A quartet is a sorted four-element list and a digit: 0 means ab|cd, 1 means ac|bd, and 2 means ad|bc for a<b<c<d. Omitted supports are missing. The solver reports whether the missing pattern is in the class, then returns a completion and Newick tree or an explicit incompatible observed triple. Inputs outside the class are reported without a compatibility verdict.

`checks/generate.py` regenerates the literal five/six profiles and all certificates. The checked-in certificates are sufficient for verification; regeneration is not required. Lean and Mathlib versions are pinned in `lean/lean-toolchain`, `lean/lakefile.toml`, and `lean/lake-manifest.json`.

## Credit

The-Anh Vu-Le is the repository maintainer, following the reference layout. OpenAI agents drafted the mathematics, proofs, program, and manuscript and performed source review. No human endorsement or line-by-line human review is claimed. See the metadata for provenance and the paper for mathematical dependencies.

## Reproducible handoff

`PALOMAR.json` records the immutable scoped source revision and exact submission
paths. `palomar-submission.zip` and `PAYLOAD.sha256` contain the source package;
`palomar-submission.zip.sha256` records its hash. Run
`python checks/check_submission.py` and
`python checks/package_submission.py --check` for static/package checks.
The metadata check requires PyYAML and jsonschema. See `REVIEW.md` for independent
checks and explicit verification limits.
