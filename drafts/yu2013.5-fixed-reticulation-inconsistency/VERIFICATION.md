# Verification record

The pinned Lean build and both 17-target axiom audits passed. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. Comparator passed using Lean’s default kernel. NanoDa was unavailable locally.

## Completed

- Read the original network-branch MDC model and distinguished it from optimal displayed-tree scoring.
- Independent review checked the network graphs, score table, coalescent history distribution, expected-risk identity and uniform bound.
- Three exact score calculations agree on all 30 network/gene-tree pairs: complete vertex-map/path enumeration, bottom-up ancestral configurations, and hybrid-leaf cluster counts. The first enumeration contains 115 valid histories.
- Exact genealogy distributions normalize and give the claimed risk polynomial on a full interpolation grid of degrees `(1,3,1)`; the paper and Lean source derive that identity directly from finite histories.
- All fifteen rational witness probabilities and the four-point difference law agree. Exact convolution verifies the geometric bound through 40 loci.
- Source review matches the fifteen gene adjacency lists to the independently computed probability clade codes.
- The Challenge and Solution have 17 identical target signatures and matching definition copies. The kernel checked each of the 30 graph-cost entries separately.
- Admission scan excludes `sorry`, `admit`, new `axiom` declarations and `native_decide` from proof-bearing sources. Intentional Challenge placeholders are excluded.
- Metadata checked against the official `formalization.yaml` v0.4 schema.
- Final manuscript rendered and visually reviewed.
- Reproducible archive checked byte-for-byte against current source files and its SHA-256 manifest.

The checks used Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The formal model is the finite genealogy transition law. The continuous-time interpretation and strong-law consequence throughout the parameter region remain manuscript arguments.
