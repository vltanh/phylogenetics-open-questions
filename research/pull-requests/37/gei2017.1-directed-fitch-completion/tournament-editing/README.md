# Tournament editing to directed Fitch graphs

**Question `gei2017.1`: unrestricted arc editing is NP-complete already on tournament inputs**, via the exact identity

\[
\operatorname{OPT}_{\rm Fitch}(T)=2\operatorname{FAST}(T).
\]

Here an arc reversal costs two edits: deleting the present arc and inserting its reverse. `FAST` is minimum feedback arc set in a tournament. The result extends to every digraph class containing all transitive tournaments and contained in the directed cographs, and to arbitrary nonnegative integer prices that charge equally for the two directions of each pair.

This extends the question's earlier **arc-addition** package. General-input **arc deletion remains open here**. Publication priority for the new tournament identity has not been established: the accessible 2023 paper proves a more general confidence-weight hardness result; we could inspect only the abstract of its expanded 2026 version.

## What is supplied

- [Manuscript PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex), with complete mathematical proofs, the exact scope of the complexity conclusions, and a paper-to-Lean map.
- [Lean definitions](lean/FitchEditing/Defs.lean) and [proof draft](lean/FitchEditing/Main.lean), including literal graph costs and unrestricted graph witnesses.
- [Palomar Challenge](lean/palomar/FitchEditing/Challenge.lean), [Solution](lean/palomar/FitchEditing/Solution.lean), [comparator configuration](lean/palomar/FitchEditing/comparator.json), and [v0.4 metadata](lean/palomar/FitchEditing/formalization.yaml).
- [Executable rounding tool](checks/solver.py) and [independent checks](checks/verify.py), with [results](checks/verification.json).

**Verification level:** the mathematics and source were reviewed; the Lean draft was not compiled. Comparator, NanoDa, and the axiom printer have not run. The solution and proof library contain no `sorry`, `admit`, or declared axioms. The 14 Challenge placeholders are intentional. These source checks do not establish elaboration or kernel acceptance. No external Palomar submission is claimed.

## Why the equality holds

Every directed cograph has a cotree built from disjoint union, bidirected join, and ordered join. At a symmetric node with child blocks `A` and `B`, every cross pair costs one edit against a tournament. The two possible block orders have total reversal costs whose sum is twice that cost, so one costs no more. At an ordered node retain its prescribed block order. Round the children recursively.

This produces a total order without increasing literal arc-edit cost. A total order's edit cost is exactly twice the weight of its backwards input arcs. Every total order is a Fitch graph, so the lower bound and upper bound match.

The rounding takes `O(n²)` arithmetic operations from a supplied cotree: each unordered leaf pair contributes at its unique least common ancestor. It is a useful conversion for candidate solutions, not a polynomial algorithm for the NP-hard global optimization.

Approximation ratios transfer without loss in both directions. In particular, the **known unweighted tournament FAST PTAS** gives a PTAS for Fitch editing on tournaments. We make no APX-hardness claim for that restriction, and no arbitrary-weight PTAS claim.

## Formal model and boundaries

The formalization represents each graph by an arbitrary binary cotree shape and a **bijection from its typed leaves to the input vertices**. Quantification covers every shape, size, and labeling; there is no fixed tree family assumption. Typed leaf addresses ensure that every vertex appears exactly once.

`literalCost` is the double sum of changed directed arcs. `editCost_eq_literal` proves that the recursive cost actually equals it. `round` computes a concrete cotree with only ordered joins. The library proves that its relation is an irreflexive transitive tournament, and that the original cost does not increase.

`Fitch` states the published structural restrictions on a Fitch cotree. The equivalence between these cotrees and arbitrary edge-marked phylogenetic trees is a **cited external characterization**. It is not a new axiom in Lean. The code additionally defines actual marked binary trees, their root-to-leaf paths and LCA-to-recipient xenology relation, and proves directly that every comb ordering has a marked caterpillar witness.

The external complexity results are tournament FAST NP-hardness, its unweighted PTAS, and polynomial Fitch recognition. Computational complexity classes, runtime bounds and the encoding equivalence between list orders and parenthesized orders are not formalized. The finite cost identities, all-budget reductions and approximation inequalities are in Lean. The empty input is handled separately with zero cost; the cotree encoding represents nonempty finite inputs.

| Paper result | Lean target |
| --- | --- |
| Lemma 2.1: actual arc-cost decomposition | `editCost_eq_literal` |
| Theorem 2.2: constructive order and cost bound | `round_ordered`, `ordered_tournament`, `ordered_transitive`, `round_literal_le` |
| Lemma 2.3: order cost is twice feedback cost | `ordered_cost_twice` |
| Theorem 3.1: every budget and exact minimum | `all_budget_equivalence`, `optimum_doubles` |
| Theorem 3.2: Fitch and directed-cograph specializations | `fitch_edit_iff_ranking`, `cograph_edit_iff_ranking` |
| Theorem 3.3: approximation preservation | `approximation_transfer`, `approximation_lift` |
| Lemma 4.1: literal marked caterpillars and leaf count | `marked_comb_explains`, `comb_leaf_count` |

All targets are in `FitchEditing.Main`. The Challenge imports only the **theorem-free canonical definition module**, while the Solution imports the proof library. The source checker verifies this boundary and compares all 14 headers literally after whitespace normalization. The canonical module has inductive types, so sharing its theorem-free declarations avoids treating unrelated copied inductive types as definitionally equal.

## Independent checks

The checker uses actual edge-marked rooted binary trees and computes the path from each pair's LCA to the receiving leaf. It does not define Fitch graphs to be the output of the rounding algorithm.

| Check | Passed |
| --- | ---: |
| Actual marked-tree representations, 1–5 leaves | 27,893 |
| Every tournament optimum, 1–5 vertices | 1,099 |
| All cotree roundings, 1–4 vertices | 61,833 |
| Additional unequal nonnegative integer pair prices | 250 |
| Distinct Fitch graph counts for 1–5 vertices | 1, 4, 26, 243, 2,992 |

The checker also compares the literal marked-tree graph sets with the Fitch-cotree condition through five vertices, checks all order witnesses there, and confirms two material examples: optimal Fitch targets need not themselves be orders, and the identity fails on a general acyclic non-tournament input.

```sh
python checks/verify.py
python lean/scripts/check_package.py
python checks/solver.py checks/example.json
```

To run the currently outstanding formal checks in a Lean environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FitchEditing/comparator.json
```

Lean `v4.37.0-rc1` and the exact Mathlib revision are pinned, as in the reference package. The Palomar project path is `gei2017.1-directed-fitch-completion/tournament-editing/lean`.

## Sources and novelty audit

- [Geiß et al. (2018)](https://doi.org/10.1007/s00285-018-1260-8), original modification questions and Fitch structure.
- [Hellmuth et al., *Fitch Graph Completion* (2023)](https://arxiv.org/abs/2306.06878), full text inspected: cotree characterization, recognition, and unrestricted confidence-weight hardness with large negative pair scores.
- [Hellmuth et al., *Partial Fitch graphs* (2026)](https://doi.org/10.1007/s10878-026-01452-1), abstract inspected; complete hardness section unavailable. No claim that this expanded paper omits the tournament result.
- [Charbit–Thomassé–Yeo (2007)](https://doi.org/10.1017/S0963548306007887), tournament feedback arc set NP-hardness. [Author manuscript](https://perso.ens-lyon.fr/stephan.thomasse/liste/feedback.pdf).
- [Kenyon-Mathieu–Schudy (2007)](https://doi.org/10.1145/1250790.1250806), tournament FAST PTAS. [Author manuscript](https://cs.brown.edu/people/wschudy/papers/fast_conf.pdf).

Before this track, `habib2013.1` was screened: uniqueness of an inclusion-minimal cograph sandwich can be tested using a polynomial feasibility oracle and forced-edge intersection. That generic observation was parked because its novelty was doubtful and a direct identity for unweighted Fitch editing was stronger. No claim about minimum-cardinality cograph editing or interval-sandwich uniqueness follows from that observation.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex drafted the mathematics, code, checks, and manuscript; publication priority and independent human review remain outstanding. Apache-2.0, as in the repository.
