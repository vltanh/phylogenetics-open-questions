# Checkpoint: what is established and what remains open

## Established in the stated model

- Exact projection/affine-score correspondence and concatenation laws.
- Independent programming of every pair's gap memory by concrete columns.
- Exact continuation equivalence and minimal finite-memory cardinality for all nonnegative directional opening/extension costs, including zero-opening collapse.
- Exact characterization of the nonghost boundary by timestamp comparisons, with a strict-cycle obstruction.
- A common finite suffix cannot in general determine the required next gap opening.
- Exact fixed-profile merge recurrence, attainment, canonical-state invariance, within-profile projection invariance, and a concrete reference implementation.

## Not established

- A complete faithful extension of Hein's combined nucleotide/amino-acid model or the current MACSE executable.
- Legal biological realization of every private-pair column.
- Discovery or revision of ghost/frameshift annotations from raw unaligned nucleotides.
- Full state-space reachability at a single fixed profile-prefix cell.
- A runtime lower bound, polynomial algorithm for unbounded exact affine profile merging, or large-profile practical benchmark.
- Lean kernel verification, Comparator/NanoDa validation, human review, external submission, or exhaustive novelty.

## Why this attempt stops here

The mathematical characterization is complete for the explicit projection. Extending it to original FS+ biology requires a precise source-faithful semantics that the 2011 discussion does not itself supply. Continuing to write generic finite-state machinery would not discharge that gap. This package preserves the exact result and a reusable solver while leaving the original question partial.

## Next useful attack

Write a finite codon/event transducer retaining all nucleotide payloads. Prove the projection/affine-cost bridge first. Then determine whether legal event columns permit private pair writes. If they do, apply the established memory theorem; if they do not, identify the invariant coupling pair histories and seek an exact compressed profile algorithm. The ordinary timestamp theorem supplies a comparison model for that invariant.
