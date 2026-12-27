# Source review record

**Reviewed as a draft; no compilation or kernel verification performed.**

The authoring agent and a second research agent independently reviewed the
mathematical argument, the geometric hypotheses, and the Lean proof source.
The review addressed the following substantive points.

| Point | Source treatment |
| --- | --- |
| Edge multiplicity | Supports are Boolean functions on separate finite edge indices; parallel edges are never identified. |
| Ordinary graph geometry | `leaf_chart_exists` derives the unique incident leaf edge and an edge partition from loop-free endpoints and degree one. No occurrence correspondence is a premise. |
| Suppression | An admissible support avoiding a deleted leaf selects either both remaining edges at its degree-three neighbour or neither. Collapse and expansion are inverse support maps. |
| Raw card representatives | `subdivision_pattern_count` proves a bijection of all supported occurrences before and after suppressing a degree-two nonterminal, separately from equivalence of the full graphs. |
| Topology | Subdivision inserts a fresh nonterminal vertex; vertex relabelling is invertible and fixes ambient terminal names. Loops contribute degree two. Terminal-free cycle components remain present. |
| Host-to-card bridge | `degree_reindex`, edge-orientation transport, and `chart_count` relate independently defined card selections to avoiding host selections. |
| Global count | `leaf_kelly_identity` sums actual card counts through that bridge; it is not merely an abstract incidence identity with graph transport assumed. |
| Formal scope | The primitive graph theorem, local transport, and numerical reconstruction step match the paper. Isomorphic-deck interpretation and unlabelled grouping are explicitly prose consequences. |

Source review corrected explicit classical decidability for `patternWeight`,
noncomputability of the two cardinality definitions, three simplifications
requiring the body of `plainDegree`, and several Mathlib theorem names and
argument orders checked against available source. The final independent
review found no remaining concrete mathematical or source issue. This
assessment does not imply that Lean accepted the files.

`scripts/check_package.py` (run from `lean/`) verifies thirteen exact target
statement copies, independent primitive definitions in the Challenge,
absence of proof holes or added axioms in all eight library/Solution files,
and pinned dependencies. This check is syntactic. The supplied `Audit.lean`
and Comparator configuration remain unexecuted.

The independent Python enumeration checks actual finite host graphs and
their suppressed multigraph cards; it does not read the Lean files or use
their propositions as assumptions. It passed all 355 hosts, 132,707 local
support pairs, and 33,595 pattern entries. Its finite coverage is a separate
implementation check, not the proof of the unbounded theorem.
