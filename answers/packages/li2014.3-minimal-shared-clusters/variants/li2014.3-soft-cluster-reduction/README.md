# Minimum common soft clusters and longest reduction sequences

**Verification, 29 November 2026.** The pinned Lean build, axiom audit and sandboxed Comparator passed. The draft notes below record the original review.

**Question:** `li2014.3` — Li's 2014 thesis asks for an efficient method to find minimal common sibling-subtree groupings and a longest sequence of such reductions in two multifurcating trees.

**Result:** A polynomial pair-closure algorithm finds a minimum-cardinality common soft cluster and every inclusion-minimal one. An exchange theorem and a literal quotient proof show that **every completed sequence of inclusion-minimal contractions has maximum length**, including every possible tie choice. The results hold for any number of complete rooted input trees on the same finite taxon set, with no bound on multifurcation degree.

**Verification status:** The mathematical arguments and Lean source were reviewed by collaborating agents, and independent exact Python checks passed. These are **Lean proof drafts, not compiled or kernel-verified proofs**. Lean compilation, axiom extraction, Comparator execution and NanoDa replay were not run. The Palomar files are prepared for later replay; no submission or acceptance is claimed.

## What the algorithm does

Two clusters are compatible if one contains the other or they are disjoint. Let `F` be the union of the input trees' node-cluster families. A set is stable if it is compatible with every member of `F`.

For every pair of distinct taxa `{a,b}`, start with that pair and repeatedly absorb any input cluster that crosses the current set:

```text
A ← {a,b}
while some C in F crosses A:
    A ← A ∪ C
return A
```

Each absorption is forced inside every stable superset of the seed. It adds a taxon, so the process terminates and returns the unique smallest stable superset, independently of the absorption order. Every inclusion-minimal nontrivial stable set is the closure of each pair it contains. Consequently, choosing a smallest pair closure gives a globally minimum common soft cluster.

The proof includes the exact source interpretation: for a full tree hierarchy, a stable set with at least two taxa is an existing node cluster or a union of children of one node in the hierarchy's Hasse diagram. It also proves that contracting such a set produces another full input hierarchy, even when the contracted set was not originally a node.

To obtain a longest reduction sequence, repeatedly choose an inclusion-minimal nontrivial stable set and contract it to one new taxon. A minimum-cardinality pair closure is one permitted choice. The exchange theorem ensures that the chosen cluster can be placed in a maximum admissible hierarchy without losing any clusters; quotient transport then proves optimality by induction.

The sequence includes the final contraction of all remaining taxa. Omitting that final root contraction subtracts one when the initial input has at least two taxa. A one-taxon input has length zero. The objective is the number of cluster reductions, with no claim about optimizing hybridization number or downstream solver running time.

## Executable example

Run from this directory:

```bash
python3 checks/solve.py checks/example.json
python3 checks/verify.py
python3 lean/scripts/check_draft.py
```

The JSON format represents a leaf by a string and an internal node by a list of at least two children. Trees must have the same distinct leaf labels. The supplied example is

```json
{
  "trees": [
    [["a", "b", "c"], ["d", "e", "f"]],
    [["a", "b", "d"], ["c", "e", "f"]]
  ]
}
```

Its two minimum common soft clusters are `{a,b}` and `{e,f}`, each of size two. Neither is a node cluster in either input tree. The implementation returns a longest sequence `{a,b}`, `{e,f}`, `{a,b,c,d,e,f}` of length three. Full output is recorded in [checks/example-output.json](checks/example-output.json).

For an arbitrary finite input cluster family, `close`, `pair_candidates`, `minimal_clusters` and `reduce_greedily` are directly importable from `checks/solve.py`. The executable implementation is independent Python, not extracted Lean code. Filtering out the all-taxa pair closure gives the complete proper-cluster search; a proper nontrivial solution exists exactly when some proper pair closure exists.

## Operation bounds

A worklist maintains the current size and the intersection count with every input cluster. Each taxon enters once, and each input cluster is queued at most once. For `n` taxa and `m` input node clusters, a seed uses `O(m n)` indexed taxon/cluster operations. All pairs use `O(m n³)`; choosing the minimum requires no extra asymptotic search. For `q` rooted trees, `m = O(q n)`, yielding `O(q n⁴)` for a minimum cluster and `O(n⁴)` for two trees.

Recomputing pair closures after each quotient gives the conservative bound `O(m n⁴)` for a longest sequence, or `O(q n⁵)` for `q` trees and `O(n⁵)` for two trees. Optional enumeration of all inclusion-minimal candidates uses an additional polynomial subset filter. Python's integer masks are a convenient representation; these bounds count indexed operations, not unit-cost operations on arbitrarily large integers. The runtime accounting is independently reviewed, not a Lean cost theorem.

## Paper and formal correspondence

The complete manuscript is available as [PDF](docs/paper.pdf) and [TeX source](docs/paper.tex). The library entry point is [lean/SoftCluster/Main.lean](lean/SoftCluster/Main.lean). All clusters are literal finite sets; the quotient taxon type is `Option {x // x ∉ A}`. There is no fixed-size surrogate or assumed graph-to-event correspondence.

| Paper claim | Lean declarations in `SoftCluster` |
| --- | --- |
| Theorem 1: exact sibling-union bridge | `soft_cluster_iff`, `common_soft_cluster_iff` |
| Lemma 2: forced absorption and growth | `crossing_forces`, `crossing_grows` |
| Theorem 3: least closure and scheduling | `closureFuel_terminates`, `closure_spec`, `terminal_run_unique`, `closure_monotone`, `closure_idempotent` |
| Theorem 4: all minimal clusters and global minimum | `pair_candidate_spec`, `minimal_is_pair_closure`, `minimal_candidates_exact`, `minimum_candidates_exact` |
| Theorem 5: intersection, differences and strong minimal clusters | `stable_inter`, `stable_sdiff_of_crossing`, `minimal_large_is_strong` |
| Theorem 6: pair exchange | `pair_exchange` |
| Theorem 7: arbitrary minimal-cluster exchange | `minimal_exchange`, `maximum_contains_minimal` |
| Theorem 8: literal quotient transport | `stable_quotient_iff`, `contracted_input_hierarchy`, `quotient_admissible`, `lift_admissible`, `quotient_card`, `quotient_card_lt`; proof identity `lift_project_eq` |
| Theorem 9: existence, global optimality and all tie choices | `greedy_run_exists`, `greedy_run_optimal`, `greedy_lengths_equal` |

The precise optimality statement is: every completed greedy run of length `k` produces a maximum admissible hierarchy `H` with `H.card = n + k`. An admissible hierarchy is full, contains no empty set, and consists entirely of input-compatible clusters. Contracting a minimal cluster `A` removes exactly `A.card` hierarchy members and `A.card - 1` taxa, so it removes exactly one nontrivial hierarchy member. This distinction is explicit in the proofs.

## Independent checks

The stored report [checks/verification.json](checks/verification.json) records:

- 1,324 arbitrary cluster families, including every essential family through four taxa;
- 19,984 seed-closure checks against direct enumeration of all compatible supersets;
- all 268 rooted multifurcating hierarchies through five taxa, checking literal sibling unions against compatibility;
- all 693 ordered two-tree profiles with two to four taxa;
- 1,927 greedy-length comparisons against independent exhaustive maximum-hierarchy enumeration, also enumerating every possible minimal choice at every stage;
- 1,057 literal quotient cases, checking stable-set equivalence, input-hierarchy contraction, lifting and exact cardinality offsets;
- additional arbitrary families through seven taxa, plus legal traces, reverse schedules, idempotence and the worklist operation budgets.

These finite checks supplement the proofs for arbitrary finite inputs. They do not establish Lean elaboration or kernel acceptance. The source checker separately verifies four literal definition blocks, all 29 library/Challenge/Solution headers, the import graph, and the absence of proof holes or custom axioms outside the intentional Challenge holes. Its report is [checks/source-consistency.json](checks/source-consistency.json).

## Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `lean/palomar/SoftCluster/Challenge.lean` imports only Mathlib, copies theorem-free canonical definitions and exposes 29 intentional theorem holes.
- `Solution.lean` imports the proved library and repeats all target headers exactly.
- `comparator.json` lists every target and requests NanoDa replay, permitting only `propext`, `Quot.sound` and `Classical.choice`.
- `formalization.yaml` uses schema v0.4, records the paper-to-Lean map and the uncompiled status.
- `lean/scripts/check_draft.py` checks source consistency without running Lean.
- `lean/scripts/Audit.lean` and `verify_lean.sh` prepare later compilation and axiom inspection; they have not been executed.

The intended standard axiom list is not an observed kernel audit. The exact reference pins are retained: Lean `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with the reference dependency manifest. No toolchain or Mathlib build was performed.

## Sources and scope

[Zhijiang Li's thesis](https://hdl.handle.net/10222/53976), *Fixed-Parameter Algorithm for Hybridization Number of Two Multifurcating Trees* (August 2014), §7.1, printed pp.83–84, defines the sibling-grouping problem and discusses an exponential child-subset search; Chapter 8, p.96, asks for an efficient minimum-cluster/longest-sequence algorithm. The university [primary PDF](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/fe7f80da-348a-4971-8193-d08e4fba8475/content) was inspected through indexed source passages on 2026-11-29; full PDF retrieval was unavailable. Its indexed title page confirms August 2014.

[Dress, Moulton, Steel and Wu, *On Patchworks and Hierarchies*](https://arxiv.org/abs/1202.2460v1) (2012), especially Proposition 4.2, supplies established background on adjoints and saturated patchworks. The elementary compatibility and saturation properties are credited to that framework and are reproved in Lean. This package does not claim those notions as new.

[Li and Zeh, ESA 2017](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2017.56), §3.4, p.56:8, defines the cluster partition there using common node clusters. The present algorithm also allows soft clusters created by grouping sibling subtrees. A targeted primary-source search found no explicit later resolution of the precise sibling-union minimum/longest-sequence question; this draft makes no publication-priority claim.

The complete claims concern the stated same-leaf-set soft-cluster contraction operation. They do not solve partial-tree supertree problems, optimize an entire phylogenetic network, or assert a hybridization-score decomposition. The draft and formalization were generated with OpenAI Codex and reviewed by collaborating agents; no human line-by-line review or source-author endorsement is claimed.
