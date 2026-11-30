# Sharp parsimony thresholds and global cumulative correctness

**Result: Claimed.** The original NNI-bound question is settled by a sharp threshold. The broader global exact-score question remains open.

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

The exact-layer global conjecture remains open. For cumulative data, Qian, Wu, and Xie already proved injectivity at `n >= 2k+5` in [Theorem 1.2 of their author manuscript](https://math.sjtu.edu.cn/faculty/ykwu/data/Paper/split202507.pdf). Combining that prior result with the global equality criterion above gives sharp global uniqueness among binary competitors. This cited mathematical consequence is outside the standalone Lean targets, which do not formalize or assume their graph theorem. The independently rediscovered route in [RESEARCH_CHECKPOINT.md](RESEARCH_CHECKPOINT.md) is explicitly retired as prior work.

**Standalone global structural formalization: Partial.** The complete restriction and cherry-minor reconstruction development remains unfinished. It is not needed by the proved local or global weak results.

### Concrete cherry-recovery algorithm

For every pair of alignment rows, count matches minus differences. If `k >= 1` and `n >= 2k+3`, exactly the cherries attain

```text
2^(k+1) * binomial(n-2-k, k).
```

The exact correlation generating function is `2(1-x) product_i P_(n_i-1)`, where the `n_i` are the sizes of rooted subtrees hanging from the path between the two leaves. This follows from literal endpoint-conditioned Fitch enumeration. A path-separator inequality proves the criterion, and a noncherry family ties at `n=2k+2` for every `k>=2`.

Qian–Wu–Xie already establish cherry recognition at this leaf-number bound using paired VC dimension. The extension here supplies a concrete quantitative derivation, count-only implementation, and matching Lean draft for binary trees; it does not claim their recognition theorem as new. `checks/cherries.py` computes all cherries in `O(n²L)` elementary additions with `O(n²)` counters for an explicitly supplied complete cumulative alignment of `L` characters.

### Full reconstruction and input recognition — Partial

The [full reconstruction checkpoint](research/FULL_RECONSTRUCTION_CHECKPOINT.md) gives a mathematical algorithm and executable implementation for `k >= 1`, `n >= 2k+5`. It either rejects an input alignment or reconstructs the unique binary tree whose complete cumulative alignment equals that input. Completeness is checked through distinctness, the known cutoff cardinality, and full-input membership on the returned tree.

`checks/reconstruct.py` recursively reconstructs one cherry minor and tests every possible attachment edge. Complement closure halves the alignment at each level, giving `O(n²L)` elementary operations, with a conservative `O(n²L log L)` counter-bit bound. The dedicated checker passed 1,185 reconstructions through 15 leaves and cutoff five, plus 100 invalid alignments certified by an exhaustive oracle. The argument uses the credited Qian–Wu–Xie injectivity theorem. Five structural Lean correspondences remain unfinished; this **Partial** checkpoint is outside the paper and its 48 Palomar targets.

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

`Correlation.lean` uses an actual list of rooted subtrees along a two-endpoint path, fixes the endpoint states, and enumerates all other states by the same Fitch recursion. It proves the exact generating formula and the leaf-count form of cherry recognition, with equality equivalent to the branch list having length one. No cherry-recognition interface or unproved reconstruction field is introduced.

Both complementary binary characters are counted. Pinning one leaf state divides all gaps by two and preserves every conclusion.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: draft paper and rendered copy.
- `lean/NNIParsimony/`: definitions and proof drafts for the exact and cumulative theorems.
- `lean/palomar/NNIParsimony/`: independent Challenge, proved-draft Solution, Comparator configuration, and `formalization.yaml`.
- `lean/scripts/Audit.lean`: future kernel axiom audit commands.
- `checks/verify.py`: independent exact finite checks of the local results.
- `checks/global_verify.py`: every ordered pair of labeled binary trees through six leaves, checking the global bounds and equality criteria.
- `checks/correlation_verify.py`: exact two-leaf polynomials and cherry recovery on every labeled tree through seven leaves, plus coefficient and boundary checks.
- `checks/cherries.py`: recover cherries from an explicit complete cumulative alignment.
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
- all 124 labeled binary trees for `3 <= n <= 6`, all 11,260 ordered tree pairs, 56,064 cumulative comparisons, and 89,138 monotone-weight comparisons;
- all 1,069 labeled trees for `3 <= n <= 7`, 21,591 endpoint polynomial checks, 41,415 cherry-statistic cases, and 2,010 complete-alignment algorithm recoveries;
- all 18,459 positive branch-size partitions through 28 total branch leaves, 257,330 coefficient comparisons, and 199 noncherry boundary examples.

Receipts are in `checks/verification.json`, `checks/global-verification.json`, `checks/correlation-verification.json`, and `checks/source-audit.json`. Finite checks supplement the uniform arguments and do not establish the unbounded theorems by themselves.

Run from this directory:

```bash
python checks/verify.py
python checks/global_verify.py
python checks/correlation_verify.py
python checks/source_audit.py
python checks/gap.py 2 2 2 5 --score 3
```

The last command returns exact-score gap `-4` and cumulative gap `8`. It computes polynomial coefficients and does not enumerate the exponentially many characters.

For the cherry algorithm, supply one binary character per line, once each and including both complements:

```bash
python checks/cherries.py alignment.txt --score 2
```

The input is assumed to be the complete cumulative alignment of the generating tree; the theorem applies when `n >= 2k+3`. Output leaf indices are one-based.

## Sources and credit

The source question is Fischer, *On the correctness of Maximum Parsimony for data with few substitutions in the NNI neighborhood of phylogenetic trees*, Annals of Combinatorics 29 (2025), 615–635, [DOI](https://doi.org/10.1007/s00026-024-00725-y), [arXiv](https://arxiv.org/abs/2403.01282), Section 4. Its sufficient bound is `n > 9k-11 + sqrt(9k^2-22k+17)`, in particular `n >= 12k`.

Fitch's recursion and the rooted singleton counts are established background. The contribution here is the path-forest coefficient comparison, its sharp exact-score threshold and witnesses, the complete cumulative NNI comparison, and the global cumulative and nonincreasing-weight consequences with exact equality criteria. No claim is made that the source's NNI setup or classical counting formulas are new.

The maintainer directed the research and packaging. OpenAI ChatGPT agents using GPT-6 Astra Pro developed and reviewed the draft argument, Lean source, checks, and manuscript. No human line-by-line review is claimed.
