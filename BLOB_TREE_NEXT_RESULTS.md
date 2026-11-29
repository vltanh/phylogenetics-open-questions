# Tree-of-blobs research: next results

Research date: 29 November 2026. Base revision:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

This batch follows the separate work in [PR #15](https://github.com/vltanh/phylogenetics-open-questions/pull/15).
It does not duplicate that PR's root-blob positivity or quadratic oracle reconstruction.
The oldest directly relevant catalogue candidates were checked first. Several were
already covered by later publications; the new work therefore targets specific
remaining mathematical questions and useful extensions.

## Selected questions

| Priority | Question | Direction | Status |
| --- | --- | --- | --- |
| 1 | `ectoblob.8` | A quartet objective that selects the distinct CF entry on both sides of the anomaly threshold; concrete grafting proof for tree metrics | Draft in preparation |
| 2 | `allman2023.5` | Sharp bounds on total-seed amplification in B-quartet inference, and explicit false-positive cascades | Draft in preparation; the published quintic algorithm is prior work |
| 3 | `allman2025.1` | What displayed-tree topological observations cannot reveal about a three-blob, and what metric observations restore | Draft in preparation |

The three investigations ran in parallel. The first is the strongest candidate
for follow-up implementation: a new scoring criterion can be used by an optimizer,
but an exact global optimization guarantee must not be confused with a polynomial-time
algorithm or an arbitrary heuristic's guarantee.

## Literature corrections and stopped routes

* **`allman2023.4`:** TINNiK already develops the singular cut-model test requested
  in the earlier identifiability paper. See Allman, Baños, Mitchell and Rhodes,
  [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2), the testing section and
  Appendix C. We do not present that test as a new result.
* **`allman2023.5`:** the same paper's B-quartet inference algorithm explicitly
  processes each newly inferred quartet against O(n) neighbors, giving O(n^5)
  worst-case time for arbitrary input classifications. The new amplification
  analysis does not claim a faster general closure algorithm.
* **`allman2023.6`:** [Allman et al. (2024), Proposition 22](https://doi.org/10.1007/s11538-024-01339-4)
  already identifies a cut edge's length from a four-taxon witness, without a
  network-level restriction. The hard case is an edge without such a witness,
  especially next to a nontrivial blob; the older catalogue wording that nothing
  is known beyond level one was too broad.
* **`tinnik.6`:** [Allman et al. (2025), Proposition 5.1](https://doi.org/10.1007/s11538-025-01545-8)
  explicitly proves generic tree-of-blobs identifiability under the displayed-tree,
  independent-inheritance coalescent, and common-inheritance coalescent models.
  Repackaging generic model transfer would duplicate that work.
* **`holtgrefe2025-level2.1` and `.2`:** an external September 2026 research draft
  already claims the all-level, multi-blob NANUQ circularity and exact-support
  extension for binary, LSA, outer-labelled planar galled networks. Its
  [pinned source-to-result ledger](https://github.com/Sodelin/Work-on-Samuel-Alexander-Research-/blob/cba23504ec7c63936ab60e5c3beb65d296c2e9c5/research/nanuq-all-level-2026-09-29/SOURCE-RESULT-LEDGER.md)
  distinguishes that claim from the unproved statistical inference and full Lean
  correspondence. Its parameter-family extension advances `.3` but leaves general
  multi-blob parameter composition open. We did not re-prove or endorse those
  external claims and did not choose them as new discoveries.
* **`xu2023.4`:** PR #15 already stopped the proposed distance-certificate route
  after locating its prior art in Dress et al. (2010). That route remains stopped.

## Evidence policy

The requested deliverables are mathematical drafts and reviewed Lean source, with
no compilation requested. Accordingly, this batch must not report a Lean build,
Lean kernel check, axiom audit, Comparator acceptance, NanoDa acceptance, or Palomar
registration. The independent Challenge files contain intentional theorem
placeholders; the proof libraries and Solutions must contain no admissions.

Each package follows the reference directory's `docs/`, `lean/`, `checks/`,
`lean/palomar/<Namespace>/`, and reproduction-script layout. The exact
paper-to-Lean scope is recorded in its README and formalization metadata. Published
background theorems and any model-to-formalization boundary are identified explicitly.
The papers receive source review and rendered-PDF inspection. Finite computations
are supporting checks, not substitutes for the stated proofs.

## Open work

* Faster arbitrary-table B-rule closure remains open in this batch. A proposed
  structural characterization of closed overlap components is only a research
  lead until proved.
* A practical optimizer for the anomaly-tolerant score needs its own algorithmic
  analysis. A search restricted to a supplied set of topologies does not inherit
  the global theorem without a closure/completeness argument.
* A topological impossibility statement for displayed trees does not transfer to
  metric gene-tree observations, independent-inheritance coalescent data, or
  a model that routes multiple lineages independently.
