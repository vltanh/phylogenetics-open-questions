# An elementary quartet oracle for bounded-level networks

**Verification, 29 November 2026.** The pinned Lean build, axiom audit and sandboxed Comparator passed. The draft notes below record the original review.

**Question:** `gambette2012-quartets.1`, from Gambette, Berry and Paul, *Quartets and Unrooted Phylogenetic Networks* (2012), Section 8. [Original paper](https://doi.org/10.1142/S0219720012500047) · [author manuscript](https://igm.univ-mlv.fr/~gambette/2010GambetteBerryPaul.pdf).

**Result:** an end-to-end exact algorithm for the source's undirected quartet-consistency model, with constant-time quartet queries after explicit preprocessing. If the input has `N` vertices, `n` taxa and level at most `k`, the operation bounds are

| Operation | Bound |
|---|---|
| Preprocessing | `O(N + n² + (1+k)⁵ 4ᵏ n)` |
| One quartet query | `O(1)` |
| Enumerating every consistent quartet | `O(N + n² + (1+k)⁵ 4ᵏ n + n⁴)` |
| Working storage, excluding output | `O(N + n² + (1+k)⁴ n)` |

For fixed `k`, enumeration is `O(N+n⁴)`, optimal in the explicit-output model. The constant depends exponentially on `k`. The catalogue question remains **partial**: this does not establish a fourth-power bound uniform in growing level. General MSO enumeration already implies fixed-level asymptotic bounds; the contribution here is an explicit elementary table, runnable code, literal graph certificates, and complete proof drafts. Historical novelty of this particular construction has not been established.

## What the algorithm does

Contract blobs to a bridge tree, prune unmarked branches, and suppress degree-two tree nodes. The reduced tree has at most `2n−2` vertices even if the original network contains arbitrarily long chains of two-port blobs. A quartet is either forced by a two-two bridge split or reduces to four distinct ports of one central blob.

Inside that blob, record each port's generator side and its order along the side. Retaining the four ports and suppressing all other degree-two vertices leaves at most `2k+2` vertices. A blob with `s` generator sides has at most `24s⁴` signature slots. Every possible slot is computed before queries start, using an exact subset-connectivity solver. A query uses tree table lookups and one signature-table lookup; it performs no graph search.

The input is a connected simple undirected graph with degrees one and three, and its degree-one vertices are precisely the taxa. The implementation also accepts triangles, extending the original source's convention. It computes graph-consistent quartets, with no rooting, reticulation orientation, branch lengths or inheritance probabilities.

## Proof status and exact scope

**These are source-reviewed Lean proof drafts. No Lean compilation, kernel check, axiom audit, NanoDa run or Comparator run was performed.** The library and Solution contain no proof holes or custom axioms. The Challenge contains exactly 15 intentional theorem holes. The textual audit checks those facts and matching statement headers; it is not a compiler.

The numbered paper statements match the Lean targets exactly:

| Paper | Result |
|---|---|
| Lemma 2.1 | Exact colored reachability through a literal bridge gluing |
| Theorem 2.2(a–d) | Empty-branch pruning, one-terminal relocation, forced bridge split, forbidden crossing |
| Theorem 2.3 | Four arbitrary connected attached graphs reduce to their four core ports |
| Theorem 3.1 | Unmarked degree-two suppression, including an already existing shortcut edge |
| Theorem 4.1(a–b) | Correctness of individual graph rewrites and finite rewrite traces |
| Theorems 4.2–4.3 | Exact finite subset solver and transport of its answer to the original graph |
| Lemma 5.1(a–c) | Explicit count identities and the `2k+2` kernel bound from supplied count data |
| Lemma 5.2 | The `24s⁴` signature-slot count |

The definitions use literal adjacency relations and finite walks in complementary vertex sets. There is no assumption that a central oracle returns the correct answer. The standard equivalence between two disjoint walks and two disjoint paths follows by removing repeated portions of each walk.

The formalization does **not** verify the Python executable or its parser, Tarjan bridge search, bridge-tree construction, four-point/LCA dispatcher, generator extraction, extraction of graph degree counts, BFS implementation, or runtime analysis. The paper explains these algorithmic steps explicitly and the independent tests exercise them. The formal count lemma takes its vertex, handshaking and Euler identities as supplied integer data. These boundaries are also in the paper and Palomar metadata.

## Files and reproduction

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and rendered draft.
- `docs/research-audit.md`: original-source fidelity, existing results, and selection/novelty limits.
- `lean/QuartetOracle/`: definitions and complete proof drafts.
- `lean/palomar/QuartetOracle/`: independent Challenge, Solution, comparator and v0.4 metadata.
- `lean/scripts/check_draft.py`: textual header/definition/source audit.
- `lean/scripts/Audit.lean`: prepared axiom-print commands, not executed.
- `checks/oracle.py`: end-to-end exact preprocessing, queries and enumeration.
- `checks/certificates.py`: optional literal graph reduction traces and independent checker.
- `checks/verify.py`, `checks/results.json`: reproducible independent checks and recorded results.
- `checks/example.json`, `checks/example-output.json`: a level-three network on six taxa.

Run from this directory with Python 3 and its standard library:

```bash
python checks/verify.py
python lean/scripts/check_draft.py
python checks/oracle.py checks/example.json --max-level 3
```

The Python library streams enumeration through `all_quartets()`. The JSON CLI materializes the output and can therefore use an additional `O(n⁴)` output storage. Python indexing uses the normal expected-cost convention for sets/dictionaries; the stated worst-case word-RAM bound uses dense arrays and the direct-address signature table.

The optional certificates record actual bridge sides and actual degree-two neighbors. Each step corresponds to a proved reduction rule, up to bijective renaming and quartet symmetry. They are useful for auditing selected queries, but can have size linear in the full input. Their construction and checking are outside the constant-time query bound. The Python checker has not been extracted from Lean.

## Recorded verification

All recorded Python and textual checks passed:

- **86 networks**, covering levels zero through three.
- **10,101** independent simple-path quartet decisions and **6,192** decisions under permutations of query order.
- **474** independently checked reduction certificates; **474** corrupted claimed answers rejected.
- **3,264** decisions covering all simple graphs with four or five vertices.
- **1,152** exhaustive suppression checks, including existing shortcut edges.
- **15** long-chain transport checks: a five-taxon network with twenty diamond blobs has 88 vertices and reduces to an eight-node tree. These compare with the underlying tree, not an exhaustive path search of the long chain.
- A leafless pendant blob is pruned correctly; the level-three six-port `K4` example uses an eight-vertex kernel and 3,024 canonical signature entries.
- **15** Challenge/Solution target headers match; no proof holes or custom axioms occur in the solution sources or shared definitions.

Lean is pinned to `v4.37.0-rc1`, and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference layout. Dependencies were not downloaded or built. The package is prepared for later Palomar submission; no submission has been made.

## Remaining work

The useful next improvements are to verify the preprocessing invariants and extract a decision procedure, reduce the dependence on `k`, and assess the exact construction against a broader literature search. Reconstruction from incomplete quartets is a different problem. Earlier Willson higher-indegree weight proposals were not duplicated here; the source/PR overlap is recorded in the research audit.
