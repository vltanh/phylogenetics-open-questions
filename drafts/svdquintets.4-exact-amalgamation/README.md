# Exact quintet amalgamation and the limits of quartet reduction

**Claimed.** This package addresses `svdquintets.4`: developing methods to infer larger trees from quintet inputs. It supplies an exact optimizer for weighted agreement with **intact binary quintets**, together with a complete characterization of quartet-representable scores on five taxa and a sharp failure example for naive quartet expansion.

The broad assembly direction already has literature precedents. Calamai–Rubei characterize compatible quintet systems; Vachaspati's 2016 slides explain generic tripartition dynamic programming and mention quintet inference; Yakici's 2023 thesis assembles inferred quintets using matrix representation with parsimony. These precedents and the established constrained tree dynamic-programming framework are explicitly credited. This package does not claim the first quintet assembly method. See [the search record](docs/SEARCH.md) for inspected sources, repository coverage, and access limits.

The [five-page manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give four complete mathematical claims. The Lean draft supplies matching proof terms, reviewed against pinned source APIs. **Lean has not been compiled; its finite reduction certificates, axiom audit and Comparator have not been executed.** There is no claim of kernel verification or Palomar submission.

## Results

Write `(ab,c,de)` for the quintet with cherries `{a,b}` and `{d,e}` and middle leaf `c`. For nonnegative input weights, the objective is

\[
\Phi(T)=\sum_q w_q\,\mathbf 1\{T|_q=q\}.
\]

Each record contributes only if its entire five-leaf topology agrees.

| Paper | Result | Main Lean targets |
| --- | --- | --- |
| Theorem 1 | A displayed quintet contributes at exactly one internal vertex, where its selected taxa form the three incident parts `ab | c | de`. Pruning and suppression preserve this identity for any number of taxa. | `quintet_locality`, `weighted_quintet_locality`, `anchored_score_of_valid` |
| Theorem 2 | A constrained cluster dynamic program detects feasibility and attains the exact maximum of the intact-quintet objective. Allowed cluster families need not be closed under subsets. | `dp_feasible_iff`, `dp_optimal`, `anchored_dp_optimal` |
| Theorem 3 | A score table on one five-taxon set admits additive quartet weights exactly when its five middle-taxon block sums agree. The incidence matrix has rank 11; an explicit inverse and nonnegative shifts are supplied. | `incidence_semantics`, `representable_iff_balanced`, `transfer_inverse`, `incidence_rank`, `transfer_blockShift`, `exists_nonnegative_shift` |
| Theorem 4 | Expanding every input quintet into its five equally weighted quartets has **no positive multiplicative approximation guarantee** for intact agreement. A unique expanded-score winner can match none of the inputs. | The five `counterexample_*` targets in [the Challenge](lean/palomar/QuintetAmalgamation/Challenge.lean) |

### Exact assembly

Anchor a taxon `r`, and let `U = X − {r}`. For an allowed cluster `A`, use

\[
F(A)=\max_{B\dot\cup C=A}\{F(B)+F(C)+W(B,C,X\setminus A)\},
\]

where `W` sums the weights of quintets whose two cherries and middle taxon occupy distinct parts. Singletons have score zero; disallowed or infeasible subproblems have bottom value, distinct from zero. The optimum is `F(U)`. Guide trees can supply a family of clusters, and the algorithm can combine their clusters into new trees.

After input parsing, aggregation and family construction, `m` nonzero records and `c` allowed clusters require `O((m+1)c²)` arithmetic and bitmask/membership operations and `O(c+m+n)` working storage. More precisely, the operation count is `O(c²+ms)` for `s` inspected child pairs. Unrestricted search uses `O((m+1)3^(n−1))` operations and `O(2^(n−1)+m+n)` storage. These are operation counts, not rational bit-complexity bounds. Unrestricted optimization is exponential; constrained optimization is exact within the supplied family.

### When quartet weights work

Order the 15 quintets first by middle taxon `0,…,4`, then by the three lexicographic pairings of the other four taxa. Order quartet coordinates by missing taxon and the same pairings. Let `A[i,j]` record whether quintet `i` displays quartet `j`. A score table `w` is `Aa` precisely when the sums of its five consecutive blocks of three coordinates are equal. If their common sum is `S`,

\[
a=\frac{Aw-2w}{3}-\frac{4S}{15}\mathbf 1.
\]

Adding a constant within each quartet-coordinate group can make all quartet weights nonnegative, while adding the same constant to every candidate's score. This criterion concerns one fixed five-taxon score table. It is not claimed to be a necessary rowwise criterion for sums over interacting five-taxon subsets.

For the failure example, give weight one to `(02,1,34)`, `(01,2,34)`, `(04,3,12)`, `(03,4,12)` and zero elsewhere. The intact optimum is one. Quartet expansion uniquely selects `(12,0,34)`, whose intact score is zero. This is a limitation of that specified reduction, not a hardness theorem for quintet optimization.

## Run the algorithms

Python 3.10 or later, standard library only:

```sh
python3 src/quintet_dp.py examples/input.json
python3 src/quartet_reduction.py examples/expansion_counterexample.json
```

The six-taxon assembly example returns score `23/2`; [its output](examples/output.json) includes a binary tree, selected splits and local scores. The second command reports that the counterexample's intact score table has unequal block sums and cannot be represented exactly by quartet weights. The matrix check below additionally verifies the expanded-score winner.

An input record has this shape:

```json
{"left": ["a", "b"], "middle": "c", "right": ["d", "e"], "weight": "3/2"}
```

The input object supplies `taxa` and `quintets`, with optional `anchor`. Weights must be nonnegative integers or rational strings; binary floating-point input is rejected. Repeated records are combined. Sparse and conflicting records are allowed.

To constrain the search, provide `allowed_clusters`, a list of nonempty taxon lists excluding the anchor, and/or `guide_trees`, a list of objects with `edges` arrays. Each guide must be an actual connected unrooted binary tree with exactly the listed taxon leaves; internal vertex names are distinct strings. The family automatically includes all non-anchor singletons and `U`. With neither field present, all nonempty subsets of `U` are allowed. An empty supplied family can be infeasible; a feasible optimum of zero is reported separately. Output reconstruction is iterative, including for deep caterpillars.

## Verification and formal scope

Completed checks:

```sh
python3 checks/verify.py
python3 checks/matrix.py
python3 lean/scripts/check_package.py
```

The independent graph oracle deletes leaves and suppresses degree-two vertices. Across all 1,065 unrooted binary trees on five through seven taxa, it checked **307,350** quintet-center identities. Eighteen exact brute-force comparisons checked the dynamic program on conflicting rational data, both unrestricted and constrained by guide unions. Further checks cover anchor invariance, infeasibility versus zero, and reconstruction on 1,100 taxa. The separate matrix check verifies all 225 semantic incidence entries, the matrix identity, rank 11, 15 rational inverse examples, nonnegative shifts, and the zero-agreement counterexample.

The formal source proves actual tree pruning, display/locality, weighted and anchor identities, exact feasibility and attained optimality, and all finite matrix claims. It does not take the locality theorem as an assumption. The five-leaf certificate covers every reduced representative by a proved enumeration-completeness argument. Python parsing and execution, operation counts, guide selection and sequence-level statistical accuracy are outside the formal proof. Details appear in [the review record](docs/REVIEW.md).

The package pins Lean and Mathlib to `v4.37.0-rc1`; the Mathlib commit is recorded in `lake-manifest.json`. Only the standalone Challenge has intentional admissions. The implementation and Solution have none. These commands are supplied for **future external validation**, and have not been run here:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuintetAmalgamation/comparator.json
```

The source-only package checker confirms copied definition blocks and all 17 target signatures, plus their agreement with Comparator and metadata. It is not a Lean elaborator or kernel checker.

## Palomar package and layout

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. The project path for submission is **`svdquintets.4-exact-amalgamation/lean`**. The [Palomar directory](lean/palomar/QuintetAmalgamation/) contains a Mathlib-only Challenge, matching Solution, Comparator configuration and v0.4 metadata. External kernel validation remains outstanding; the package has not been submitted.

| Path | Contents |
| --- | --- |
| `docs/` | Manuscript PDF/LaTeX, prior-work audit and review record |
| `src/` | Exact rational assembly and quartet-representation programs |
| `checks/` | Independent graph and matrix calculations |
| `examples/` | Input/output and the quartet-expansion counterexample |
| `lean/QuintetAmalgamation/` | Shared definitions, actual-tree proofs, constrained optimization and matrix proofs |
| `lean/palomar/QuintetAmalgamation/` | Submission statements, solution and configuration |
| `lean/scripts/` | Source alignment checker, target list and future axiom audit |

## Remaining work

The deterministic claims are complete within their stated scope. Statistical estimation of input quintets, selection of an adequate restricted family, large-data performance engineering, and a global representability criterion across interacting quintet supports remain separate questions. Literature already answers the broad existence of quintet-assembly methods; this package strengthens that direction with a specific exact objective and its structural guarantees.

The-Anh Vu-Le directed the work. OpenAI ChatGPT prepared the mathematics, code and draft formalization with parallel independent source reviews. No human line-by-line review is claimed. Apache-2.0; see the repository [license](../../docs/LICENSE).
