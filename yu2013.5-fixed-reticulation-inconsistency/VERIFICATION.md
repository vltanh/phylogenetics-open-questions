# Verification record

Date: 29 November 2026. **Source-reviewed, uncompiled research draft.**

## Completed

- Read the original network-branch MDC model and distinguished it from optimal displayed-tree scoring.
- Independent mathematical review of the two actual graphs, the score table, the coalescent history distribution, polynomial comparison and uniform bound.
- Three exact score calculations agree on all 30 network/gene-tree pairs: complete vertex-map/path enumeration, bottom-up ancestral configurations, and hybrid-leaf cluster counts. The first enumeration contains 115 valid histories.
- Exact genealogy distributions normalize and give the claimed risk polynomial on a full interpolation grid of degrees `(1,3,1)`; the paper and Lean source derive that identity directly from finite histories.
- All fifteen rational witness probabilities and the four-point difference law agree. Exact convolution verifies the geometric bound through 40 loci.
- Source review matches the fifteen gene adjacency lists to the independently computed probability clade codes.
- Seventeen Challenge/Solution headers and independent definition copies are synchronized. Final integration review checked explicit argument forwarding and the notation/noncomputability scopes for real-valued definitions.
- Admission scan excludes `sorry`, `admit`, new `axiom` declarations and `native_decide` from proof-bearing sources. Intentional Challenge placeholders are excluded.
- Metadata checked against the official `formalization.yaml` v0.4 schema.
- Final manuscript rendered and visually reviewed.
- Reproducible archive checked byte-for-byte against current source files and its SHA-256 manifest.

## Not performed

Lean compilation, kernel verification, an executed axiom audit, Comparator replay, NanoDa replay, external Palomar submission and human peer review. The supplied project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` for those subsequent checks. Compilation was not requested and is not represented as successful.

The generic continuous-time Kingman-process construction is not a new formal theorem here. The formal model is the finite, explicitly enumerated standard genealogy transition law used by the manuscript. No network score or expected-risk inequality is assumed as a hypothesis.
