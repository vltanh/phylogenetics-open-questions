# An ordered-antichain obstruction to tree-based arc augmentation

**Status: Claimed.** This directory addresses catalogue question
[`fischer2020-treebased.5`](../../questions.tsv), Conjecture 6.6 of
[Fischer and Francis (2020)](https://doi.org/10.1016/j.dam.2019.12.019).
The mathematical proof and Lean draft have received source review. **Lean compilation,
kernel verification, the axiom audit, Comparator and Nanoda have not been run.**

The conjecture proposed that every rooted phylogenetic network can become tree-based by
adding directed arcs on the same leaf set, with minimum addition count satisfying
`ℓ(N) ≤ e(N) ≤ 2ℓ(N)`. The paper gives a binary network with eleven vertices and one
labelled leaf for which **`ℓ(N) = 1` and `e(N) = 3`**, disproving its upper inequality.
The source paper's Figure 14 explicitly includes one-leaf binary networks.

## Results and why the lower bound is general

The new obstruction applies to any sequence of ordered antichains. If a network has
`n` labelled leaves and contains `q` antichains of size greater than `n`, with every
vertex in an earlier antichain reaching every vertex in a later one, then at least
`q` arc additions are necessary. A spanning support tree with `n` leaves cannot retain
any such antichain. One insertion cannot destroy two ordered antichains: it would
create a directed cycle.

The result permits every legal addition sequence, including subdivisions of linking
arcs inserted by earlier operations. The lower bound is proved for the actual graph
operation; its hypotheses do not assume a numerical distance bound or its conclusion.

The counterexample has vertex set `0,…,10`, root `0`, labelled leaf `10`, and arcs

```text
(0,1) (0,2)
(1,3) (1,4) (2,3) (2,4)
(3,5) (4,6)
(5,7) (5,8) (6,7) (6,8)
(7,9) (8,9) (9,10)
```

The sets `{1,2}`, `{5,6}`, `{7,8}` give the three-addition lower bound. The paper supplies
the three operations and a Hamiltonian support path in the augmented network.
No claim of global vertex-minimality is made.

## Paper and precise Lean alignment

The primary draft is [docs/paper.pdf](docs/paper.pdf), with source
[docs/paper.tex](docs/paper.tex). Every mathematical result of that paper has a matching
proof body in the Lean draft. This statement concerns the source-level correspondence,
not a successful compiler or kernel run.

| Paper result | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1.1: `ℓ=1`, `e=3` | `Counterexample.fischer_francis_counterexample` | `Concrete` |
| Lemma 2.1: antichains are bounded by sink count | `antichain_card_le_leaf_count`, `Support.exists_leaf_assignment` | `OrderedAntichains`, `SupportTree` |
| Lemma 2.2: at most one ordered antichain destroyed per insertion | `one_insertion_cannot_affect_two_ordered_sets`, `RawStep.certified` | `OrderedAntichains`, `Subdivision` |
| Theorem 2.3: arbitrary legal sequence lower bound | `raw_sequence_support_lower_bound` | `SupportTree` |
| Proposition 3.1: leaf surplus exactly one | `Counterexample.leaf_surplus_one` | `Concrete` |
| Proposition 3.2: at least three additions | `Counterexample.every_augmentation_needs_three` | `Concrete` |
| Proposition 3.3: explicit three additions suffice | `Counterexample.threeAdditions`, `Counterexample.finalSupport` | `Concrete` |
| Network validity | `binary_degrees`, `all_stage_degrees`, `graph_acyclic`, `all_stage_root_reaches` | `Concrete` |

Names above are in `RootedArcAddition`, unless already qualified further. The minimum
distance is expressed as existence of a legal length-three augmentation and a lower
bound against every legal sequence. `LeafSurplusOne` records a spanning arborescence
with one extra leaf and excludes a spanning arborescence with no extra leaf.
Arborescence connectivity is proved from its parent and rank conditions.

## Stronger results retained as partial formalization

[docs/extensions.pdf](docs/extensions.pdf) records the following stronger mathematical
claims, with complete handwritten arguments and explicit constructions:

- For every `m,n ≥ 1`, an explicit network `N_(m,n)` has `n` leaves, `ℓ=1` and `e=m+1`.
  The `n=1` family is binary. Thus no function of leaf surplus alone can bound the
  required arc additions, even in the binary one-leaf class.
- Every nontrivial rooted network admits an explicit polynomial-time augmentation
  using at most `|V|−2` additions. If a convention admits the single isolated labelled
  vertex, it has `ℓ=e=0` and the uniform bound is `max(0,|V|−2)`.
- The lower inequality `ℓ≤e` follows by the known path-cover characterization and an
  elementary one-addition argument.

**These extension claims have only partial Lean formalization.** The generic lower-bound
theorem and the eleven-vertex instance are in Lean; the full parameterized family,
its general optimal construction, the arbitrary-input algorithm, and the path-cover
lemmas remain to be translated. They are not included in the Palomar challenge's
claimed proof scope. [docs/research-notes.md](docs/research-notes.md) records the work.

## Repository and literature audit

[docs/novelty-audit.md](docs/novelty-audit.md) records the exact searches, source scope and
related literature. The audit searched `main`, all 308 fetched remote references,
and GitHub issue/PR search. It found no prior repository treatment of this question.
The unrelated Bienvenu Conjecture 6.6 generated false positives and was excluded.
The raw audit is in [checks/repository_audit.json](checks/repository_audit.json).

No earlier literature resolution of the stated upper inequality was found. Existing
leaf-addition, path-cover and support-network results are credited in the paper and
audit. This is a search report, not a guarantee of novelty.

## Verification performed

- Source-level mathematical review by a separate agent found no gap in the obstruction,
  the concrete counterexample, or the stronger family construction.
- Python exhaustively checked all 144 legal one-addition choices and all 30,116 legal
  two-addition sequences from the eleven-vertex graph, including additions on previously
  added arcs. None gives a Hamiltonian path; the displayed third addition succeeds.
- The family checker verified 120 instances, `1≤m≤20`, `1≤n≤6`.
- The arbitrary-network construction was replayed on 50 family instances and the source
  paper's Figure 14 network.
- Package checks compare Challenge definitions byte for byte with the library and
  compare Challenge/Solution theorem statements. They also check for proof holes in
  the library and Solution. These checks do not execute Lean.

The finite Lean certificates use `decide`, not `native_decide`. No additional axioms
or proof holes appear in the library or Solution source. The Challenge has three
intentional `sorry` placeholders, as in the reference layout.

## Reproduction and Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. Lean and Mathlib are
pinned to `v4.37.0-rc1`.

```sh
python3 checks/verify_package.py
python3 checks/family.py
python3 checks/exhaustive.py
python3 checks/augment_any.py

cd lean
python3 scripts/sync_challenge_defs.py --check
# The following are prepared for a later verification run; not run here:
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RootedArcAddition/comparator.json
```

The Palomar directory contains the standalone `Challenge.lean`, `Solution.lean`,
`formalization.yaml` and `comparator.json`. A submission should name
`fischer2020-treebased.5-arc-addition-counterexample/lean` as its project path.
The source package is prepared for submission review; no Palomar acceptance or formal
verification result is claimed. `submission/PR_BODY.md` supplies the proposed PR text.

Rebuild the PDFs by running `pdflatex` twice on each `.tex` file in `docs/`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI's GPT-6 Astra Pro agents developed the proof,
wrote the draft Lean source and paper, and performed independent source reviews.
No human review is claimed. Apache-2.0, following the repository license.
