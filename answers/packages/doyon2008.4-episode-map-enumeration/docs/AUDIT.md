# Source and fidelity audit

## Mathematical review

The ancestor convention is descendant <= ancestor in both orders. The lower
envelope at v is the supremum of original bounds over descendants of v; the upper
envelope is the infimum of original bounds over ancestors of v. Both include v.
A feasible map is monotone and respects every endpoint. The proof uses ordinary
preorder and complete-lattice laws only. Its hypotheses do not assume that a
normalization or optimizer is correct.

The pair obstruction is exact even when individual endpoint intervals are empty:
feasibility is equivalent to `lower d <= upper a` for every `d <= a`. Under that
condition the lower envelope itself witnesses feasibility. Coordinate pinning
requires only that each pinned value lies in its original interval. Normalization
preserves whole maps, so it preserves any map-dependent score, not only ME.

Species-tree vertices alone do not generally form a lattice. The paper explicitly
adjoins a bottom sentinel: incomparable vertices have bottom meet, comparable
vertices have their lower vertex as meet, and join is LCA. Original nonbottom
lower endpoints exclude the sentinel from every feasible map. This concrete
construction is a paper-level application, not an unprovided Lean instance.

Every search result assumes an explicit exact-completion interface. The proof
inducts on the number of remaining letters, deals with the zero case and rejected
prefixes, and uses cancellation of a common prefix for branch disjointness. The
finite-set semantics alone would hide duplicates; the separate sibling-disjointness
theorem supplies the reason a depth-first iterator needs no output deduplication.
The concrete iterator and resource accounting remain paper-level arguments.

The empty alphabet is allowed by the formal count statements. The ME application
of the anchored family is stated only when at least one species site exists.
The noninterval-support example checks all three possible locations.

## Paper and source correspondence

| Paper | Declarations in `EpisodeMaps` |
| --- | --- |
| Lemma 1(a) | `self_le_lowerHull`, `upperHull_le_self` |
| Lemma 1(b) | `lowerHull_monotone`, `upperHull_monotone` |
| Lemma 1(c) | `lowerHull_le_of_monotone`, `le_upperHull_of_monotone` |
| Theorem 2 | `feasible_normalize_iff` |
| Theorem 3 | `feasible_iff_pairwise`, `feasible_iff_hulls` |
| Lemma 4 | `feasible_pinned_iff` |
| Theorem 5 | `normalized_pinned_budget_iff` |
| Theorem 6 | `mem_search_iff` |
| Corollary 7 | `mem_search_root_iff` |
| Theorem 8 | `search_branches_disjoint` |
| Proposition 9 | `anchored_surjective`, `anchored_map_count`, `anchored_occupied_count` |
| Proposition 10 | `optimal_support_gap` |

The script `lean/scripts/sync_challenge.py` copies exact theorem signatures from
the proof library and imports its shared definition module. It regenerates both
submission modules, the Comparator configuration, and the axiom-audit script. All helpers are
inside this question directory.

## Verification levels

- Mathematical arguments: written and reviewed at source level by AI agents.
- Lean sources: pinned build passed. The canonical counting type gets its
  `Fintype` instance from the existing equivalence with finite functions.
- Static integrity: the Challenge imports the shared definition-only module.
  All eighteen original signatures are preserved, and the proof library and
  Solution pass the source admission scan.
- Python implementation: independently compared with literal exhaustive search in
  972 small instances, including arbitrary nonmonotone input endpoints and pins.
- PDF: rebuilt from LaTeX, with resolved references, and visually inspected.
- The pinned axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.
  The sandboxed Comparator checked all eighteen targets with NanoDa and Lean’s
  default kernel. The raw PR archive matches the original 32 changed files.
