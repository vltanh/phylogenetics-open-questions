# Verification record

**Status: Partial research result; complete, source-reviewed Lean draft.**
No Lean compilation or kernel acceptance is claimed. The manuscript and the
formal interfaces use positive rational metric costs. The theorem proofs often
establish stronger algebraic statements under weaker hypotheses.

## Mathematical and source review

The main proof was reviewed independently by two collaborating agents. A second
agent read the finite-column definitions and all 724 lines of the long-word and
frozen-profile development. The review checked the following substantive points:

- Each row is an arbitrary finite set of `L` occupied columns, so its ungapped
  word is literally the required homopolymer. Pair costs count intersections and
  the two directed differences; unordered within-class pairs are represented by
  half the ordered sum, whose diagonal terms vanish.
- The within-class lower bounds count changed/frozen pairs and discard only
  nonnegative costs. The cross bound follows from an actual finite-set inclusion,
  without assuming a desired count inequality as part of the alignment model.
- `FrozenProfile` preserves the residual profile after selected rows and all-gap
  columns are erased. It allows arbitrary insertion of new columns. For `k < p`,
  surviving rows produce ordered disjoint anchors; for `k = p`, the global bound
  supplies the endpoint. No fixed-coordinate assumption is used to restrict the
  full-neighborhood conclusion.
- The sign split uses `0 <= R_A + R_B <= L k`; its negative-coefficient branch
  reverses the displacement inequality in the correct direction. A literal
  block transfer attains the lower bound.
- The metric triangle, positivity, symmetry and zero-characterization targets
  explicitly check the three-symbol scoring function. The integer-metric family
  and ratio apply for every positive word length.

Relevant finite-set APIs were inspected at the pinned Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including cardinality of products,
disjoint unions, differences/intersections, and existence of subsets of a given
cardinality. This is source/API review, not evidence of successful elaboration.

The independently generated Challenge copies the fixed definitions and imports
only Mathlib. All 28 Solution signatures are copied from the source declarations
and export the corresponding proof terms. `sync_interfaces.py --check` checks
their exact textual correspondence. `docs/target-map.json` identifies each source
declaration. The Challenge's 28 intentional placeholders are excluded from the
proof admission count.

## Independent finite checks

| Program | Model and checks | Observed passing counts |
| --- | --- | --- |
| `checks/verify.py` | Set partitions of singleton-row columns, including fresh columns; literal per-column pair score; count bounds; exact optima; metric and integer-family checks | 3,381 partitions, 59,126 anchor cases, 13,524 literal scores, 128 budget optima, 108 metric triangles, 40 integer-family cases |
| `checks/independent_singleton.py` | Ordered literal alignments; deletion of selected rows and erasure of all-gap columns before comparing residual profiles | 15,297 alignments, 45,259 neighborhood decisions, 115 exact budget optima |
| `checks/independent_long.py` | Unpruned dynamic program over frozen-profile columns and every selected row's consumed residues; any nonempty column transition allowed | 672 exact budget optima, 336,144 dynamic-programming states |

The long-word checker covers `1 <= p <= 4`, `p <= q <= 5`, lengths
`1, 2, 3, 5`, budgets through `min(p,3)`, and four rational metrics, including the
triangle-equality boundary. It exhausts every allocation of the row budget to
the two letter classes. It uses actual column counts and does not prune to the
attaining witness family. The singleton and long-word checkers were independently
written by a different agent and rerun from the packaged copies.

The diagnostic in `checks/solver.py` uses exact `Fraction` arithmetic. It is an
optimizer only for the characterized family; its Python implementation is not a
formally refined Lean program. Finite checks support the interpretation and
implementation and do not replace the universal proof.

## Package checks

`checks/audit.py` checks all 28 interfaces, the proof-source admission scan,
dependency pins, the official v0.4 metadata schema, and the paper/PDF artifacts.
It records a source-audit receipt. With `--archive` it also checks the ZIP's exact
file set, contents, manifest and outer checksum. `checks/package.py` writes a
deterministic ZIP using fixed timestamps and permissions.

The metadata schema is copied without modification from
`mathlib-initiative/formalization.yaml`, commit
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, path `schema/v0.4.schema.json`.
It is Apache-2.0, the license already included in this package. This provenance
is recorded in `checks/schema-provenance.json`.

The five-page PDF was rendered and visually reviewed page by page. All equations,
tables and bibliography entries fit without clipping. The final target table uses
ragged-right cells to avoid excessive interword spacing.

## Commands

```sh
python checks/verify.py
python checks/independent_singleton.py
python checks/independent_long.py
python lean/scripts/sync_interfaces.py --check
python checks/audit.py
python checks/package.py
python checks/audit.py --archive
```

Python 3.11 or later, PyYAML and jsonschema are needed for the package audit.
The mathematical enumerators use only the Python standard library. The schema
and archive checks do not contact an external service.

## Downstream boundary

Lean compilation, actual axiom-dependency inspection, Comparator, NanoDa, external
Palomar submission and human peer review have **not** been performed. The listed
standard axioms are permitted downstream; they are not an executed axiom report.
Bibliographic screening is bounded and does not certify publication priority.
