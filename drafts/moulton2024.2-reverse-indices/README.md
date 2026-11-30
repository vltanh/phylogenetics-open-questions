# [Claimed] Reverse constructions for phylogenetic diversity indices

**Question:** `moulton2024.2`. **Status:** Claimed, for the explicit reverse construction and its exact algebraic limits described below. **Lean:** source-reviewed draft; not compiled or kernel-checked. **Submission:** package prepared for Palomar; not externally submitted.

The question asks how the association from clusters to splits can produce cluster-based diversity indices from split-based ones. We give such a construction for every complete linear split index, characterize when it exactly reverses a weighted lift, and determine the range of the source paper's fixed half-lift. The nonnegative construction is classical finite conditioning; the contribution is its precise application and limits in this diversity-index framework. See [LITERATURE_AUDIT.md](LITERATURE_AUDIT.md) for attribution and search limits.

## Construction and results

Let $X$ be a finite nonempty taxon set and let $g_S\in\mathbb R^X$ be the coefficient row of a complete linear split index, so $\sum_x g_S(x)=1$. For a nonempty proper cluster $C$, use its split $S=C\mid(X\setminus C)$, and put

$$
p_C=\sum_{x\in C}g_S(x),\qquad
h_C(x)=
\begin{cases}
g_S(x)/p_C,&x\in C,\ p_C\ne0,\\
1/|C|,&x\in C,\ p_C=0,\\
0,&x\notin C.
\end{cases}
$$

Every $h_C$ is supported on $C$ and sums to one. Hence $\Phi(\omega)(x)=\sum_C\omega(C)h_C(x)$ is a complete linear cluster index. Nonnegative input rows give nonnegative output rows. Complementary clusters use the same split row with their respective sides. If the cluster system contains $X$, its row is chosen uniformly: $X$ has no associated proper split, so this is an explicit convention.

The package establishes the following exact statements.

| Result | Scope |
| --- | --- |
| Weighted reconstruction | $g=p h_C+(1-p)h_{X\setminus C}$, with $p=\sum_Cg$, holds exactly when each side of mass zero has an identically zero restriction of $g$. Every nonnegative complete row satisfies this condition. |
| All reconstruction choices | The parameter $p$ is forced. A side of nonzero mass has the unique normalized row. A side of mass zero and zero restriction admits every supported complete row; in the nonnegative class these are all probability rows on that side. |
| Fixed half-lift | A complete row is the half-average of two supported complete side rows exactly when each side has mass $1/2$. Its unique inverse has row $2g$ on each side, zero elsewhere. |
| Signed affine construction | $a_C(x)=2g(x)+(1-2p_C)/\lvert C\rvert$ on $C$, and zero elsewhere, always defines a complete supported row. Together with $p_C$, it reconstructs the original restriction. It may have negative entries. |
| Positivity obstruction | If $C$ contains two distinct taxa and its complement is nonempty, no affine map from the probability simplex to itself can agree with the exact half-inverse on all supported half-lifts. The proof needs only midpoint identities between pairs of point masses and probability outputs on those point masses. |
| Published-index applications | The normalized reverse sends unrooted Fair Proportion and Shapley rows to cluster Fair Proportion rows. Every generalized Pauplin row from a genuine cut-matrix right inverse has side mass $1/2$, including signed and noncircular cases, and therefore has the exact inverse $2g$ on the selected side. |

Linearity here concerns the cluster weights after the input coefficient matrix is fixed. Normalizing an input row by its side mass is generally nonlinear as a transformation of coefficient matrices.

For example, the split $\{a\}\mid\{b,c\}$ with row $g=(2/3,1/6,1/6)$ gives cluster rows $(1,0,0)$ and $(0,1/2,1/2)$. Their mixture with weights $2/3,1/3$ recovers $g$; their half-average does not.

## Files and use

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): draft paper and source.
- [lean/ReverseIndices](lean/ReverseIndices): definitions, proofs, and the literal source-formula application.
- [lean/palomar/ReverseIndices](lean/palomar/ReverseIndices): independent challenge definitions, matching solution, and Palomar metadata.
- [submission/source.tar.gz](submission/source.tar.gz): reproducible complete source package and SHA-256 manifest.
- [checks/reverse.py](checks/reverse.py): exact rational construction for a supplied coefficient matrix.
- [checks/SOURCE_REVIEW.md](checks/SOURCE_REVIEW.md): mathematical and formalization review boundary.
- [STATUS.md](STATUS.md), [LITERATURE_AUDIT.md](LITERATURE_AUDIT.md), and [REPOSITORY_AUDIT.md](REPOSITORY_AUDIT.md): claim scope and selection evidence.

From this directory:

```sh
python checks/reverse.py checks/example.json
python checks/verify.py
python checks/package.py
python submission/build.py --check
```

The JSON input names the taxa, requested clusters, and one coefficient row for each associated split. Rational strings such as `"2/3"` are accepted. The implementation identifies complementary presentations of a split, rejects duplicate split rows, and reports whether scalar reconstruction and the fixed half-lift are exact. It uses uniform rows for zero-mass sides and for the full cluster. Signed zero-mass cases with a nonzero restriction are reported as inexact rather than silently asserted to reconstruct.

Exact checks passed for 560 sampled row cases, including 24 signed singular cases, and 101 literal Pauplin rows from eight invertible cut matrices. Of those source rows, 46 have negative entries. These are finite checks, separate from the general mathematical proofs. No Lean elaboration, kernel check, executed axiom audit, Comparator run, NanoDa run, or external acceptance is claimed.

The five-page manuscript has **58 matching independent Lean targets and 21 copied definitions**. Source/interface checks, v0.4 metadata validation, pinned-dependency checks, all-page PDF review and deterministic archive checks passed. `checks/requirements.txt` lists the Python packages needed for metadata validation; the exact arithmetic implementation itself uses only the standard library.

## Source

V. Moulton, A. Spillner and K. Wicke, *Phylogenetic Diversity Indices from an Affine and Projective Viewpoint*, Bulletin of Mathematical Biology **86**, 103 (2024), [doi:10.1007/s11538-024-01332-x](https://doi.org/10.1007/s11538-024-01332-x), Sections 5–8. The source already gives forward lifts, unequal side allocations, and the Fair Proportion–Shapley relationship. Those are credited prior results.
