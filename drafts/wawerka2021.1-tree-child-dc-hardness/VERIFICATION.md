# Verification record

## Mathematical review

The constructing agent derived the exact network, time certificate, depth table, cost telescoping identity, and integer threshold reduction. A second agent independently checked the graph degrees, tree-child/normal/temporal restrictions, suppression behavior, exact counts, and the gap calculation `L - mH - D = 3`. A third agent reviewed the Lean source and corrected concrete API and proof-structure risks. This is agent review, not independent human peer review.

## Executed exact checks

`python3 checks/verify.py` completed successfully with:

```json
{"instances": 82, "literal_switchings": 700, "status": "passed"}
```

The checker constructs adjacency lists independently, selects reticulation arcs, suppresses unary vertices, builds the exact binary gene tree, computes species root paths, and recursively evaluates the source's DC equation. It checks all claimed degree restrictions, reachability and acyclicity, tree-child structure, contemporaneous-leaf temporal times, absence of shortcut arcs, exact depth increments, `0 <= delta <= 2m+4n`, the score identity, LCA bounds, nonnegative thresholds, every budget `0 <= k <= m`, and the gap of at least three for every no-coloring. It also checks network/taxon/gene size formulas.

The 82 cases include all simple graphs on three terminals with zero or one nonterminal, six selected graphs with two nonterminals, and four loop/parallel-edge stress examples with one through four nonterminals. Every reticulation switching in these instances is checked. These computations are falsification checks, not a substitute for the general proof.

`checks/check_sources.py` checks shared theorem-free Challenge definitions, identical statement headers, independent import directions, absence of admitted proofs/custom axioms in proof modules and Solution, pinned configuration, metadata/config agreement, and manuscript artifact presence. The formalization metadata is also validated against the official v0.4 JSON schema. `checks/package.py --check` verifies every manifest hash and byte-identical deterministic ZIP regeneration.

## PDF

The six-page LaTeX manuscript was compiled twice with pdfLaTeX, rendered to images, and visually inspected page by page. The construction figure, depth table, statement correspondence, references, and page boundaries are legible with no cropped content. Rendering intermediates are not included in the archive.

## Pinned Lean and kernel verification

The full pinned build passes on Lean/Mathlib `v4.37.0-rc1`. The enforcing
`lean/scripts/Audit.lean` checks all 930 library and Solution declarations and permits only
`propext`, `Classical.choice` and `Quot.sound`. Comparator accepts all 26 original targets
with both NanoDa and Lean default kernels. Intentional specification holes occur only in
Challenge, which is excluded from the proof-library audit.

Comparison against the immutable PR #193 source archive verifies all 105 original theorem
statements and every construction body. The only statement annotations added select the
already intended natural parameter `L`; definitions also receive the explicit existing
`Vertex n L` binder type. Proof repairs preserve the manuscript routes through literal
adjacency, temporal ranks, finite paths, cost telescoping, bounds and the reduction. They
resolve reserved constructor syntax, pinned simp cycles, finite arithmetic, list composition
normalization and explicit witnesses. No mathematical hypothesis has been added.

The independent Challenge imports only the theorem-free `Defs` module. Solution target
headers are generated literally from the library statements. This gives both environments
the same constructor and match-helper definitions without importing the reduction proofs
into the Challenge.

The formalized content is the concrete graph-to-depth-to-cost reduction, structural
certificates, and polynomial counts. Fixed-three-terminal cut hardness and the source's
switching characterization remain credited mathematical background. Machine encodings of
complexity classes are outside the formal scope. Both source articles were read and their
MUL gene-tree convention and signed cost match the development. No direct prior published
resolution of this exact restriction was located in the bounded literature search. The
unpublished complete result stays Claimed. Human specialist review and external Palomar
submission have not been performed.
