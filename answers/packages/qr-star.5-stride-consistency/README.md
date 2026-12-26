# Rooting species trees under gene duplication and loss with STRIDE and DISCO+QR

[Question](../../../questions/qr-star.5.json) · [Draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](PROOF_MAP.md)

With one starting lineage and a supplied true unrooted tree, the true root eventually becomes the unique STRIDE minimum almost surely for sufficiently small loss and positive duplication exposure on nonsingleton root sides. For DISCO+QR with a fixed quintet sample, such rates exist exactly when each nonsingleton root side has a sampled quintet with one species outside that side and four inside spanning both child clades. Without such a witness the true edge always ties an adjacent edge.

The existence question has a positive answer for each method in different regions of a branch-dependent linear birth and death model. Rapid duplication on root-child edges followed by extensive terminal loss supplies the QR signal. With exhaustive sampling and at least five species, the condition holds for pendant roots and for splits with at least four species on each side. For a root side with three species, a quintet containing the triple suffices for the implemented QR weights to reject truth with probability tending to one under strictly positive rates and durations. The results concern topology with exact gene trees and no incomplete lineage sorting. STRIDE probability calibration and universal consistency are outside the claim.

## Verification

Lean verifies the STRIDE lossless genealogy and root certificate, error and moment bounds, the QR comparisons, geometric estimates, normalization and strong laws under the stated hypotheses. The continuous-time construction, conditional Yule topology, DISCO restriction property, tree projections, central limit application and correspondence to software are manuscript arguments.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The [Challenge](lean/palomar/StrideConsistency/Challenge.lean) supplies independent statements with deliberate placeholders. `sync_interfaces.py` compares their definitions and headers to the library. The [Solution](lean/palomar/StrideConsistency/Solution.lean) links each statement to the corresponding proof. Local checks require Python 3.10 or later with PyYAML and jsonschema, plus the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/quintets.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The optional comparisons use unmodified checkouts of [STRIDE](https://github.com/davidemms/STRIDE/tree/4bc570b3a1efffe96215eab185ef89b4271c375c), [DISCO](https://github.com/JSdoubleL/DISCO/tree/e22ded463331fa3c9dac01ed9416fce9755045b5) and [Quintet Rooting](https://github.com/ytabatabaee/Quintet-Rooting/tree/70882c495e9f72b1464a050583518527e879cd7b). The QR and DISCO replay uses NumPy 2.5.5, DendroPy 5.1.3 and TreeSwift 1.1.51.

```sh
python3 checks/verify.py --upstream /path/to/STRIDE
python3 checks/quintets.py --upstream /path/to/Quintet-Rooting --disco /path/to/DISCO/disco.py
```

[Source archive](submission.zip) · [Inventory](source_manifest.json) · [License](LICENSE)
