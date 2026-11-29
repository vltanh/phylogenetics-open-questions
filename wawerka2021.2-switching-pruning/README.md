# Switching pruning: a polynomial query and a hard optimization boundary

**Question `wawerka2021.2` (also restated as `wawerka2022.2`): partial progress.**

A specified set of vertices can disappear together in a switching exactly when deleting that set leaves every taxon reachable from the root. A linear graph traversal constructs a switching witness or identifies an unreachable taxon. Optimizing which marked tree vertices disappear is harder: an explicit binary network translates minimum surviving marked weight into **Vertex Cover**, and maximum pruned marked weight into **Independent Set**, with exact optimum values and approximation factors.

The hardness holds even when the network is **stack-free and reticulation-visible, every reticulation has a leaf child, and every marked weight is one**. The construction also gives the full family of jointly prunable marked sets: precisely the independent sets of the source cubic graph. Every marked vertex is individually prunable, so separate optional-vertex flags lose necessary information.

## Scope

The marked objective counts vertices surviving **after unlabelled-leaf pruning and before unary suppression**. Auxiliary tree vertices are unmarked and cost zero. This is a pruning objective; it is not the source paper's deep-coalescence score. The source example also contracts the parent of a pruned vertex. We do not supply a corrected reconciliation dynamic program or settle the full original question.

The general reachability criterion is an elementary arborescence argument, and its singleton case is the familiar visibility/dominator criterion. Those underlying ideas are credited as background. Publication priority for this particular construction/application has not been established.

## Deliverables

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical definitions](lean/SwitchingPruning/Defs.lean), [general avoidance proof](lean/SwitchingPruning/Avoidance.lean), [literal network proof](lean/SwitchingPruning/Network.lean), and [weighted reductions](lean/SwitchingPruning/Reduction.lean).
- [Palomar Challenge](lean/palomar/SwitchingPruning/Challenge.lean), [Solution](lean/palomar/SwitchingPruning/Solution.lean), [comparator configuration](lean/palomar/SwitchingPruning/comparator.json), and [v0.4 metadata](lean/palomar/SwitchingPruning/formalization.yaml).
- [Executable witness solver](checks/solver.py), [independent enumerator](checks/verify.py), [example input](checks/example.json), and [recorded results](checks/verification.json).

**Verification level: source-reviewed, uncompiled Lean draft.** No compiler, kernel acceptance, executed axiom audit, Comparator, NanoDa, or external Palomar submission is claimed. The proof modules and Solution contain no `sorry`, `admit`, or new axioms; only the 17 Challenge placeholders are intentional. Source checks establish agreement of the statements, not kernel verification.

## Main statements and formal coverage

| Result | Formal statements |
| --- | --- |
| Prescribed simultaneous pruning iff root-to-taxon reachability after deletion | `simultaneous_pruning_iff` |
| Unavoidable vertices and visibility | `unavoidable_vertex_iff` |
| Actual binary degrees, acyclicity, root connectivity, leaf-child reticulations | `constructed_binary`, `arc_increases`, `constructed_root_connected`, `reticulation_leaf_child`, `reticulation_visible` |
| Every valid switching is represented; actual marked-to-leaf paths | `all_switchings`, `mark_reaches_leaf`, `survivors_eq_used` |
| Jointly prunable marks are exactly independent sets | `marked_joint_pruning_iff` |
| Exact weighted thresholds and minimum/maximum values | `survival_budget_iff`, `pruning_budget_iff`, `minimum_survival_eq_cover`, `maximum_pruning_eq_independent` |
| Approximation factors transfer both ways | `survival_ratio_transfer`, `pruning_ratio_transfer` |

The proof uses literal graph arcs and directed walks. The general switching selects parents for **all** original vertices, including vertices outside the reachable set. Rank induction proves root connectivity before pruning. The reduction proves its network promises and all-switching correspondence rather than assuming a graph representation theorem. A cover converts to a switching with surviving set **contained in** the cover; an independent set converts to a switching pruning **at least** that set. These are the precise directions needed for the weighted equalities.

Complexity classes, the external cubic Vertex Cover/Independent Set hardness theorem, runtime analysis, and the elementary equivalence between iterative leaf removal and leaf reachability remain paper-level arguments. Unary suppression and gene reconciliation scores are outside the Lean model.

The Challenge imports only the shared theorem-free `Defs` module. This preserves the identity of its inductive graph and path types without importing the proof library. The Solution imports `Main`; the source checker compares all 17 theorem headers and their common variable context.

## Reproduction

From this directory:

```sh
python -B checks/verify.py
python checks/solver.py checks/example.json
python lean/scripts/check_package.py
```

The solver accepts a JSON DAG, root, taxon leaf set and forbidden vertices. On success it returns a selected parent for every nonroot vertex, the pruned set, and the live vertices before suppression. It also reports the unary vertices separately. On failure it returns an unreachable taxon and the vertices reached after deletion. It does not solve the NP-hard marked optimization problem.

| Independent check | Passed |
| --- | ---: |
| Rooted ranked DAGs through six vertices | 2,903 |
| Their literal switchings | 15,018 |
| Arbitrary forbidden sets, including root/leaf deletions | 178,878 |
| Constructed feasible switching witnesses | 11,045 |
| Explicit binary networks from cubic graphs | 75 |
| Switchings of those networks | 76,872 |
| Prescribed marked-set queries | 6,036 |
| Weighted minimum/maximum pairs | 900 |

The cubic cases include all labelled simple cubic graphs on four and six vertices, plus the cube, Petersen graph, two disjoint copies of `K4`, and a cubic multigraph on two vertices. The original graph may be disconnected, but the constructed phylogenetic network is root-connected.

The outstanding formal replay commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SwitchingPruning/comparator.json
```

Lean `v4.37.0-rc1` and the exact Mathlib dependency revision are pinned as in the reference package. Palomar project path: `wawerka2021.2-switching-pruning/lean`.

## Sources and screening record

- [Wawerka et al., WABI 2021](https://doi.org/10.4230/LIPIcs.WABI.2021.17): definitions on p. 17:3; the removal/dynamic-programming question in Section 5.4, p. 17:11. [Primary PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol201-wabi2021/LIPIcs.WABI.2021.17/LIPIcs.WABI.2021.17.pdf).
- [Wawerka et al., 2022 journal article](https://doi.org/10.1186/s13015-022-00218-8): displayed-tree pruning after Lemma 7; the same open issue in “Beyond tree-child networks.” Full text inspected.
- [Alimonti–Kann (2000)](https://doi.org/10.1016/S0304-3975(98)00158-3): Section 3, pp. 126–129 supplies external APX-completeness of Vertex Cover and Independent Set on simple cubic graphs. The paragraph after Figure 4 on p. 129 explicitly extends the bounded-degree results to graphs where every vertex has degree exactly three; Section 2 distinguishes these classes. [Accessible author preprint](https://www.cs.yale.edu/homes/aspnes/pinewiki/attachments/MarkovChains/alimanti-mis-cubic.pdf).

The older `vaniersel2008.1/.3` haplotyping questions were screened first. The [2015 primary paper](https://doi.org/10.1109/TCBB.2014.2352031) solves compatibility graphs pasted along a bounded number of edges and explicitly leaves unrestricted `PH(*,2)` open. Extending its local solutions requires controlling interactions across unbounded adhesions; no new proof was established here, so this route was parked. The Wawerka construction supplies a concrete tractable-query/hard-optimization boundary. No earlier GDL package or prior Fitch result is reused as a new question.

## Attribution

The-Anh Vu-Le directed the project. OpenAI Codex drafted the argument, proof source, manuscript and code, with independent agent source and finite-model reviews. Independent human review, historical novelty assessment and formal replay remain outstanding. Apache-2.0, as in the repository.

## Submission archive

[submission/source.tar.gz](submission/source.tar.gz) contains this complete directory,
including the paper, Lean project, Palomar metadata, checks, and [LICENSE](LICENSE).
[submission/SHA256SUMS](submission/SHA256SUMS) records source-file digests;
[submission/source.tar.gz.sha256](submission/source.tar.gz.sha256) records the archive digest.
The archive is prepared for formal replay; compilation and external submission remain pending.
