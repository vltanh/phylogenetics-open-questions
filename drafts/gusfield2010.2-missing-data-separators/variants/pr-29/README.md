# Exponential legal-separator output at low missingness

**Question:** `gusfield2010.2` (Gusfield, 2010, Section 4.3.1, p. 394).
Can the complete-data bound for enumerating legal minimal separators of the
partition-intersection graph extend to missing data?

**Result:** the explicit enumeration extension fails even for compatible binary
matrices with distinct rows and arbitrarily low missingness in every individual
row and column. This is an output-size obstruction, not a hardness claim for
recognition or implicit representations.

## Exact family

For every `q ≥ 1` and `p ≥ 0`, set `r = 3pq`. The construction has:

| Quantity | Exact value or bound |
| --- | --- |
| Taxa | `n = 3(p+1)q + 1` |
| Characters | `m = (3p+2)q + 2` |
| States per character | Both binary states are observed |
| Input rows | Pairwise distinct |
| Missing entries | `6q²` |
| Missing fraction in each row | Strictly less than `1/(p+1)` |
| Missing fraction in each column | Strictly less than `1/(p+1)` |
| Minimal separators of the specified pair | Exactly `2^q` |
| Size of each separator | `(3p+1)q < m` |
| Legality | At most one state of each character |
| Compatibility | An explicit completion and parent-tree realization |

The core characters are `s,t,a_i,b_i`. Three rows for each `i` observe ones on
`{s,a_i}`, `{a_i,b_i}`, and `{b_i,t}`, respectively, and miss the other core
entries. All marker entries in those rows are zero. Complete background rows
have core zeros and nested marker-one prefixes. Every minimal separator of
`(s,1)` and `(t,1)` consists of every marker-zero vertex plus one of
`(a_i,1),(b_i,1)` for each `i`.

The graph product construction itself is classical: see
[Berry–Pogorelcnik–Simonet (2010), Figure 3](https://doi.org/10.3390/a3020197).
The contribution here is the explicit compatible binary character realization,
the simultaneous per-row and per-column density refinement, and the formal
proof draft. General exponential minimal-separator behavior was also noted in
[Gysel (2013)](https://arxiv.org/abs/1303.3931). No claim that the underlying
graph observation is new is made.

## Manuscript and formal status

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Main Lean theorem](lean/MissingSeparators/Main.lean).
- [Independent Challenge](lean/palomar/MissingSeparators/Challenge.lean),
  [Solution](lean/palomar/MissingSeparators/Solution.lean),
  [Comparator configuration](lean/palomar/MissingSeparators/comparator.json), and
  [v0.4 metadata](lean/palomar/MissingSeparators/formalization.yaml).
- [Source and novelty audit](docs/source-audit.md).

**Manually audited Lean draft; kernel and Comparator not run.** Compilation was
not required for this task and has not been performed. Complete proof terms
are supplied, with no intentional theorem holes or added axioms in the library
or Solution. The ten Challenge holes are intentional. Static checks establish
source/statement synchronization only; they do not establish elaboration or
kernel acceptance. No external submission or acceptance is claimed.

The definitions use the actual optional-Boolean matrix, actual co-observation
adjacency, walks after vertex removal, and inclusion-minimal separation. The
perfect-phylogeny witness is an explicit parent tree: parent depth decreases,
its leaves are exactly the taxa, and each character has one specified changing
edge. It can contain subdivision vertices; suppressing unary vertices preserves
the character partitions.

## Paper-to-Lean map

All names below are in namespace `MissingSeparators`.

| Paper | Principal declarations | Module |
| --- | --- | --- |
| Lemma 1: dimensions, distinct rows, observations and missing counts | `card_characters`, `card_taxa`, `matrix_rows_distinct`, `all_states_observed`, `missing_row_edge`, `missing_row_background`, `missing_total`, `missing_column_bound` | `Matrix` |
| Lemma 2: explicit compatible completion | `completed_completes`, `tree_realizes` | `Completion` |
| Lemma 3: exact separation criterion | `separates_iff` | `Graph` |
| Theorem 4: all minimal separators, exact count, legality, output lower bound | `minimal_iff_choice`, `choice_family_card`, `minimal_iff_mem_family`, `minimal_is_legal_and_size`, `enumeration_output_bound` | `Separators` |
| Corollary 5: arbitrarily low missingness | `dense_rows`, `dense_columns`, `dense_compatible_obstruction` | `Matrix`, `Main` |

The finite list-length bound is formalized. Interpreting it as a running-time
obstruction uses the usual convention that an explicit output takes at least
one step per emitted item; a machine model is not formalized.

## Reproduce the checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/check_draft.py
cd lean
python3 scripts/sync_challenge_defs.py --check
```

The independent program builds the matrix and graph, then uses generic BFS
after vertex deletion. It exhausts every possible candidate separator on nine
small parameter pairs through `q=3,r=2`. It also checks the explicit tree,
every mutation edge, the formulas, and 504 separator witnesses across 24 dense
cases. These finite computations passed; they are supplementary evidence.
The observed results are recorded in [the verification report](checks/verification.json).

Rebuild the manuscript with `tectonic --untrusted docs/paper.tex`, or with
`latexmk -pdf paper.tex` from `docs/` in a complete TeX Live installation.

Commands supplied for later kernel verification:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MissingSeparators/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The prepared Palomar project path
is `gusfield2010.2-missing-data-separators/lean`. The ordinary Comparator sandbox
and both kernel checks remain enabled.

## Boundary

The construction counts all minimal separators of one fixed pair; the entire
graph may have additional minimal separators. It does not show that every
small amount of missing data causes large output, nor that typical biological
data do. It does not rule out preprocessing, a compact description of these
separators, polynomial-delay enumeration, or other formulations of the
perfect-phylogeny problem.
