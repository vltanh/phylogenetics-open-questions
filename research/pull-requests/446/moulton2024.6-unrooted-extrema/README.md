# Sharp Pauplin–Fair Proportion comparisons on arbitrary unrooted trees

**Catalogue status: Partial — `moulton2024.6`.** The four comparison results below are claimed. The broad further-work question also asks about other indices and generalizations, which remain open.

For every unrooted phylogenetic tree with `n ≥ 3` taxa, arbitrary internal degrees, nonnegative edge lengths and total length `L > 0`, the following bounds are sharp:

| Quantity | Exact maximum (supremum for strictly positive lengths) |
|---|---|
| Pauplin / unrooted Fair Proportion | `(n−1)/2` |
| Unrooted Fair Proportion / Pauplin | `2^(n−2)/(n−1)` |
| `(Pauplin − Fair Proportion)/L` | `(n−3)/(4(n−1))` |
| `(Fair Proportion − Pauplin)/L` | `0` at `n=3`; `1/24` at `n=4`; `1/16` at `n=5`; `11/160` at `n≥6` |

Explicit trees realize every extremum. A positive-weight concentration construction proves the same suprema when every edge length is strictly positive. The reverse additive extremum requires at most four leaf-to-edge path vertices, regardless of the total number of taxa.

## Prior work and contribution

The selected question points to Wicke–Steel (2020), §6, which asks for unrooted extremal comparisons and nonbinary extensions. Their rooted binary Theorems 1 and 3 already give related extremal constants; the binary half-coefficient counterparts and coefficient optimization method are explicitly credited. This package treats the complete Pauplin/unrooted-FP comparison on arbitrary unrooted trees, including multifurcations.

Manson–Steel (2023) already discusses extending rooted FP–ES coincidence to nonbinary trees. That result is **answered in literature and is not claimed here**. The bounded search found no earlier answer to the precise four unrooted comparisons; publication priority is not certified. See `SOURCE_AUDIT.md`, `REPOSITORY_AUDIT.md` and `SELECTION.md`.

## Deliverables and formal status

- `docs/paper.pdf` and `docs/paper.tex`: five-page manuscript with complete proofs, precise scope and paper-to-Lean table.
- `lean/Unrooted/`: source-reviewed proof draft on actual inductive finite trees and marked leaf-to-edge views.
- `lean/palomar/Unrooted/`: independent Challenge/Solution, **31 literally matched targets**, **19 copied definitions/types**, Comparator configuration and v0.4 metadata.
- `lean/scripts/Audit.lean`: enforcing axiom-dependency audit prepared for execution.
- `checks/verify.py`: independent rational checks on actual graphs.
- `submission/source.tar.gz`: reproducible complete source archive with checksums.

**Lean was not compiled.** No elaboration, kernel verification, Comparator, NanoDa, axiom-audit execution or external Palomar submission is claimed. Canonical proofs and Solution contain no intentional proof holes or custom axioms. Challenge holes are deliberate.

The formal tree model retains arbitrary-degree rooted off-path subtrees and the far component of each marked edge. Its recursively computed path product is exactly the degree-minus-one product in the original coefficient definition. The original pair-distance representation is independently checked by the graph executable; a graph-library conversion theorem is outside the formal boundary.

## Validation and reproduction

Install `checks/requirements.txt`, then run:

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/validate_package.py
python checks/build_bundle.py --check
```

The graph check exhaustively covers **131 unlabelled phylogenetic trees with 3–9 taxa**, including every multifurcation: **12,482 leaf–edge cases** and **524 strictly positive weight checks**. It checks the original pair-distance Pauplin formula, both completeness identities, and exact equality of all four observed extrema with the formulas. Finite checks corroborate the all-size proof; they do not replace it.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. AI-assisted authorship and uncompiled status are disclosed in manuscript and metadata.
