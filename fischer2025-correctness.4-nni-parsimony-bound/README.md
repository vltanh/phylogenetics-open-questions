# Sharp parsimony thresholds and global cumulative correctness

Question: [`fischer2025-correctness.4`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), improving the sufficient NNI bound in Fischer's 2025 paper.

## Results

For a binary tree on `n` leaves, let `A_k(T)` contain every binary character with parsimony score `k` on `T`, once each.

| Alignment | Strict preference over every NNI neighbor | Sharp boundary example, for every `k >= 2` |
| --- | --- | --- |
| `A_k(T)` | `n >= 3k + 3` | At `n = 3k + 2`, branch sizes `(2,2,2,3k-4)` give a strictly better neighbor. |
| `A_<=k(T)` | `n >= 2k + 5` | At `n = 2k + 4`, branch sizes `(2,2,2,2k-2)` give a tie. |

For `k = 1`, both differences equal `2` at every edge. For the exact-score alignment, the edge-specific sufficient condition improves to `n + s >= 3k + 3`, where `s` counts the singleton incident branches.

The cumulative alignment has a complete edge criterion: its NNI gap is positive precisely when

```text
k - 1 <= sum_i floor((n_i - 1)/2),
```

and otherwise the gap is zero. It is never negative. The two NNI alternatives at an edge have the same aggregate gap.

There is also a global result, with no size restriction. For every binary competitor `U`,

```text
score(A_<=k(T), U) - score(A_<=k(T), T)
    >= |A_<=k(T) \ A_<=k(U)| >= 0.
```

Equality holds exactly when the two cumulative alignments are identical. Thus the generating tree is always a global weak optimum, and all tied optimizers are characterized by their cumulative alignments.

More generally, every nonincreasing weight `w(score_on_T)` gives a nonnegative global score gap. Equality occurs exactly when all cumulative alignments at positive drops `w(k) > w(k+1)` coincide. The proof decomposes the weight sequence into a constant baseline plus nonnegative cumulative cutoffs. This covers unequal score-layer multiplicities when those multiplicities are nonincreasing.

The exact-layer global conjecture remains open. Global uniqueness for a single cumulative cutoff requires an additional cumulative-injectivity theorem; the sharp NNI cutoff alone does not establish it. A proposed proof of the sharp global `2k+5` cutoff is recorded in [RESEARCH_CHECKPOINT.md](RESEARCH_CHECKPOINT.md), with independent finite checks. Its concrete structural graph lemmas are not yet formalized, so it is kept outside the paper and Palomar claims.

## Proof and actual-tree correspondence

For each incident subtree put `m_i = max(n_i - 2, 0)` and let `P_m` be the independence polynomial of a path on `m` vertices, with weight `2x` per chosen vertex. Define `P = product_i P_(m_i)` and write its coefficients as `c_j`.

The proof derives, from the actual binary leaf assignments and Fitch scores,

```text
exact-score gap = 2 (c_(k-1) - c_(k-2)),
cumulative gap  = 2 c_(k-1).
```

The new coefficient theorem applies to any number of path components: among path forests on `N >= 3j+1` vertices, a single path minimizes `c_(j+1)-c_j`, and that minimum is positive. Joining two paths leaves a correction equal to `4x^2` times a smaller path forest, giving a short lexicographic induction.

`NNIParsimony.nniGap` is defined by exhaustive tree recursion, not by the displayed polynomial formula. `Fitch.lean` proves the bridge, including shape-independent root profiles and all 81 combinations of four Fitch root sets. As in the paper, the identification of a Fitch score with the graph-theoretic minimum number of changes uses the classical Fitch theorem as mathematical background; that separate graph theorem is not re-formalized here.

`Global.lean` derives the entire actual score histogram from `tree_profile` and proves a finite rearrangement theorem. It indexes actual leaf-assignment positions and handles any bijection between two complete lists, including a common taxon labeling. The equality of score distributions is proved, not assumed in the tree-level theorem. Shape-independent score counts are classical background, explicitly credited to Fischer, Galla, Herbst, and Steel (2014) and their predecessors.

Both complementary binary characters are counted. Pinning one leaf state divides all gaps by two and preserves every conclusion.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: draft paper and rendered copy.
- `lean/NNIParsimony/`: definitions and proof drafts for the exact and cumulative theorems.
- `lean/palomar/NNIParsimony/`: independent Challenge, proved-draft Solution, Comparator configuration, and `formalization.yaml`.
- `lean/scripts/Audit.lean`: future kernel axiom audit commands.
- `checks/verify.py`: independent exact finite checks of the local results.
- `checks/global_verify.py`: every ordered pair of labeled binary trees through six leaves, checking the global bounds and equality criteria.
- `checks/gap.py`: exact NNI comparison from four branch sizes.
- `checks/source_audit.py`: source/package consistency checks.
- `SOURCES.md`: literature and novelty audit, attribution, and remaining scope.
- `SUBMISSION.md`: prepared Palomar submission instructions and honest validation status.

## Verification status

**Source-reviewed, uncompiled Lean draft.** There are no proof holes outside the deliberately incomplete Challenge, and no added axioms. Agents checked the mathematical argument, paper/statement correspondence, and relevant APIs against the pinned Mathlib source. Lean compilation, Comparator, NanoDa, and a kernel axiom audit have not run. Consequently no kernel-verified proof or successful Palomar submission is claimed; elaboration fixes may still be needed.

The independent checker passed:

- 81 Fitch root-set configurations;
- 1,120 combinations of four rooted branch shapes with at most 11 total leaves, covering 1,644,048 leaf assignments;
- 511 path-deletion graphs;
- 7,337 path-forest partitions through 24 vertices;
- 10,358 four-branch size patterns through 48 leaves;
- both sharp boundary families for `2 <= k <= 200`;
- all 124 labeled binary trees for `3 <= n <= 6`, all 11,260 ordered tree pairs, 56,064 cumulative comparisons, and 89,138 monotone-weight comparisons.

Receipts are in `checks/verification.json`, `checks/global-verification.json`, and `checks/source-audit.json`. Finite checks supplement the uniform arguments and do not establish the unbounded theorems by themselves.

Run from this directory:

```bash
python checks/verify.py
python checks/global_verify.py
python checks/source_audit.py
python checks/gap.py 2 2 2 5 --score 3
```

The last command returns exact-score gap `-4` and cumulative gap `8`. It computes polynomial coefficients and does not enumerate the exponentially many characters.

## Sources and credit

The source question is Fischer, *On the correctness of Maximum Parsimony for data with few substitutions in the NNI neighborhood of phylogenetic trees*, Annals of Combinatorics 29 (2025), 615–635, [DOI](https://doi.org/10.1007/s00026-024-00725-y), [arXiv](https://arxiv.org/abs/2403.01282), Section 4. Its sufficient bound is `n > 9k-11 + sqrt(9k^2-22k+17)`, in particular `n >= 12k`.

Fitch's recursion and the rooted singleton counts are established background. The contribution here is the path-forest coefficient comparison, its sharp exact-score threshold and witnesses, the complete cumulative NNI comparison, and the global cumulative and nonincreasing-weight consequences with exact equality criteria. No claim is made that the source's NNI setup or classical counting formulas are new.

The maintainer directed the research and packaging. OpenAI ChatGPT agents using GPT-6 Astra Pro developed and reviewed the draft argument, Lean source, checks, and manuscript. No human line-by-line review is claimed.
