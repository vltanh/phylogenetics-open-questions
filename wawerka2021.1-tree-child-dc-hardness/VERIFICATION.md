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

`checks/check_sources.py` checks exact Challenge definitions, identical statement headers, independent import directions, absence of admitted proofs/custom axioms in proof modules and Solution, pinned configuration, metadata/config agreement, and manuscript artifact presence. The formalization metadata is also validated against the official v0.4 JSON schema. `checks/package.py --check` verifies every manifest hash and byte-identical deterministic ZIP regeneration.

## PDF

The six-page LaTeX manuscript was compiled twice with pdfLaTeX, rendered to images, and visually inspected page by page. The construction figure, depth table, statement correspondence, references, and page boundaries are legible with no cropped content. Rendering intermediates are not included in the archive.

## Lean status

**The Lean draft has not been compiled or kernel checked.** No Lean, Lake, axiom audit, Comparator, Nanoda, or Palomar service was executed. Complete proof terms/tactic scripts are present and source-reviewed, but elaboration errors may remain. Metadata describes review rather than formal certification.

Intentional `sorry` placeholders occur only in the independent Challenge. Proof-development sources and Solution contain no `sorry`, `admit`, `sorryAx`, custom `axiom`, or unsafe proof escape. The supplied axiom-audit script is unexecuted; permitted standard axioms are `propext`, `Quot.sound`, and `Classical.choice`, not an observed audit result.

The formalized content is the concrete graph-to-depth-to-cost reduction, structural certificates, and polynomial counts. The source problem's switching characterization and fixed-three-terminal cut hardness are credited literature dependencies. Machine encodings of complexity classes are outside the formalization scope, exactly as stated in the manuscript.
