# Removal budgets and internal gaps in haplotype assembly

The [paper](docs/paper.pdf) studies Gramm's questions `gramm2003-consensus.32` and `gramm2003-consensus.33`. A collection of fragments fits a pair of haplotypes if each fragment agrees with its assigned haplotype at every observed SNP. Missing entries impose no constraint.

## Which parameter helps?

| Parameter | Binary diploid matrices with unit costs |
| --- | --- |
| Fragments removed | FPT by deleting vertices in the row conflict graph |
| SNP positions removed | FPT by deleting column vertices in a graph encoding the mixed columns |
| Entries removed | FPT by deleting cell vertices in the fragment graph, or by minimum error correction |
| Maximum internal gap size alone | NP-hard even with exactly one internal missing position in every row |

The positive results allow arbitrary missing patterns. Each reduction preserves the budget and uses the published algorithm for Odd Cycle Transversal. The hardness transfer uses published gapless error correction hardness and a padding construction. An algorithm polynomial for each fixed gap size would imply P = NP.

The equivalence of erasure and correction budgets holds more generally for arbitrary allele alphabets, ploidy and nonnegative integer cell weights. A correction must keep the observed support. The complexity conclusions above concern the binary diploid case.

## Verification

Lean verifies the witness transformations, graph reductions and gap construction. The [research summary](RESEARCH.md) identifies the published complexity inputs. The [formalization guide](docs/FORMALIZATION.md) maps the [manuscript](docs/paper.tex) to the [proofs](lean/EntryRepair), [statement exports](lean/palomar/EntryRepair) and [tests](checks/verify.py).

Follow the [local checks](SUBMISSION.md) to reproduce the build, audit, Comparator and source archive checks. For a small exact example run `python3 -B checks/repair.py < checks/example.json`. The executable solver uses enumeration and is intended for small inputs.
