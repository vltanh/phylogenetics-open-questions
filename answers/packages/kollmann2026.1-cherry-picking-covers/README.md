# Cherry-picking covers of nonbinary phylogenies

Catalogue question kollmann2026.1 asks for the ordinary covering number of an arbitrary multifurcating phylogeny and whether an eight-or-more-leaf star always needs exactly two fewer sequences than leaves. The sequences must be shortest on the full tree. Each induced subtree can end with its own surviving leaf. [Original question and definitions](https://arxiv.org/abs/2608.19916) · [Paper](paper.pdf) · [TeX source](paper.tex)

* **Arbitrary phylogenies.** An incidence test decides in polynomial time whether one sequence reduces a prescribed family of induced subtrees. At each stage any eligible pair can be used. An exact subset recurrence then computes the least number of ordinary sequences for any requested family. The complete family has exponentially many requests in the number of leaves.
* **Uniform quantitative bound.** On any reference tree with n ≥ 3 leaves, every complete cover has at least (9 − √33)n/6 − 1 sequences. The finite quadratic bound in the paper can be stronger. Counting only pairs gives ⌈n/2⌉.
* **Eight-leaf star.** Exactly six sequences are necessary and sufficient. Lean checks the six explicit sequences, and two independent exhaustive computations exclude five. The all-orders star assertion remains open for n ≥ 9. A polynomial algorithm in the number of leaves or a shape recursion for general nonbinary trees also remains open.

## Agreement between the paper and Lean

Every reference tree is represented by a laminar family of finite clades, with taxa indexed by natural numbers. For the restricted tree, the root and all live singleton clades are added explicitly. A legal full-tree sequence deletes one live leaf at each operation until a singleton remains. Its action on a sampled subtree skips every operation whose ordered pair is no longer a cherry.

| Paper statement | Checked declaration and precise scope |
| --- | --- |
| Common-parent criterion and length | [Phylogeny.lean](Phylogeny.lean) proves `cherry_iff_common_parent` for every laminar hierarchy, live set and pair of distinct live leaves. [CherryPickingCovers.lean](CherryPickingCovers.lean) proves `valid_length` and `reduces_iff` for actual valid sequences and nonempty subsets of their live set. |
| Theorem 2.1, arbitrary first deletion | [GreedyRecognition.lean](GreedyRecognition.lean) proves `can_delete` for every eligible pair of a feasible instance. `greedy_iff` states that deterministic greedy recognition succeeds exactly when one valid sequence serves all requested traces on a nonempty live set, given fuel at least its cardinality minus one. |
| Theorem 2.2, ordinary covering | [CoverAlgorithm.lean](CoverAlgorithm.lean) proves `cover_step` for the operational cover and a budget of at most k + 1. [GreedyRecognition.lean](GreedyRecognition.lean) proves `greedy_cover` at every budget. [MinimumCover.lean](MinimumCover.lean) proves `cover_by_card` and `minimum_cover_spec` for every nonempty live set, laminar hierarchy and finite requested family. The latter gives an executable natural number and proves it is least among all actual sequence-list budgets. Its `minimum_coarser` proves monotonicity when clades are deleted, so every eight-leaf phylogeny needs at least six sequences. |
| Theorem 3.1, all full covers | [DegreeBounds.lean](DegreeBounds.lean) derives degrees and induced wedges from valid sequence operations. [UniformLower.lean](UniformLower.lean) proves `complete_quadratic` when n ≥ 3 and k ≤ n − 1 for an indexed family of exactly k sequences, and `cover_linear` for every sufficient budget k with n ≥ 3. |
| Theorem 4.1, six sequences suffice | [EightStar.lean](EightStar.lean) proves `star_eight_upper` on the star with labels 0 through 7. It validates all six complete sequences and checks coverage of every nontrivial subset in the kernel. |
| Theorem 4.1, finite reduction for necessity | [EightReduction.lean](EightReduction.lean) proves `sequence_tree`, `induced_within`, `five_obstruction`, `star_eight_lower` and `star_eight_exact`. The unconditional `star_eight_sandwich` places the minimum between five and six. These extract the supporting graphs from any five covering sequences and prove the exact minimum under two explicitly stated finite graph obstructions. [FiniteTables.lean](FiniteTables.lean) gives the finite Boolean specifications `sevenTable` and `lowTable`, proves each equivalent to its obstruction, and proves `exact_of_tables`. |
| Lemma 4.2 and the eight-label bounded-degree table | The two obstruction values are external exhaustive results. The Lean theorem takes them as hypotheses. [finite_search.cpp](finite_search.cpp) and [independent_finite.py](independent_finite.py) implement independent proofs of their values. The complexity bounds in the paper count operations in a tabulated incidence-matrix implementation. |

The original source gave the star-to-spanning-tree equivalence and computed the answer for four through seven leaves. It also gives a linear-time recursion for ordinary binary-tree covers and for the survival variant on all phylogenies. Recognition of one class of restrictions on a star is classical tree convexity. The paper reviews its relationship to join trees and explains where the fixed phylogenetic hierarchy enters the exchange proof.

## Reproduction

The Lean release and dependency revisions are pinned to Lean and Mathlib 4.19.0. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
c++ -std=c++20 -O3 -Wall -Wextra -pedantic finite_search.cpp -o /tmp/cherry-picking-finite
/tmp/cherry-picking-finite
```

The direct reduction oracle uses only the Python standard library. It runs every shortest full-tree sequence on actual restricted, unary-suppressed rooted trees, comparing with greedy acceptance for 58,314 request families and checking minimum budgets on all phylogenies with up to four leaves. The deterministic five-leaf sample contains 20 trees. In total the oracle checks 51 phylogenies and 4,714 full sequences.

The C++20 proof generates labelled trees by Prüfer words. On seven leaves, 38 first-tree orbits give 27,461,674 compatible quadruples, including 6,386,365 which cover every large subset. None can be completed by a forest of at most two edges. On eight leaves, for maximum degree four, 134,960 candidate trees include 560 double-stars. There are 317 initial double-star triple orbits and 8,993 possible fourth extensions. None admits a fifth tree covering the remaining pairs and triples.

The second proof needs OR-Tools for the seven-label integer model. It permits four arbitrary forests and tests the two possible forms of the additional two-edge forest. Both models are infeasible. On eight labels it enumerates seven-edge subsets directly and intersects the supports of the missing rows. The final counts are the same as in the independent Prüfer implementation.

```sh
python3 -m venv /tmp/cherry-picking-check-env
/tmp/cherry-picking-check-env/bin/pip install ortools==9.15.6755
/tmp/cherry-picking-check-env/bin/python independent_finite.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
