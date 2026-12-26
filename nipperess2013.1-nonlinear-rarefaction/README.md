# Exact rarefaction moments of realized order-one phylogenetic diversity

A partial answer to catalogue question **`nipperess2013.1`**: compute every real moment of realized order-one phylogenetic diversity under uniform sampling without replacement, on any finite rooted clock tree with arbitrary nonnegative tip abundances. In particular, the algorithm computes the exact mathematical mean and variance in **O(V m²) scalar arithmetic operations per moment**, after local exponential/logarithmic evaluations, for V nodes and a sample of m individuals.

The [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), [Lean draft](lean/NonlinearRarefaction/Main.lean), and [Palomar files](lean/palomar/NonlinearRarefaction/) accompany a runnable [reference algorithm](algorithm.py).

**Verification status:** mathematically and source-reviewed, **uncompiled Lean draft**. The proof library and Solution contain no intentional holes or custom axioms; the independent Challenge contains 17 deliberate theorem placeholders. No Lean elaboration, kernel validation, axiom-audit execution, Comparator/NanoDa run, or Palomar submission has occurred. Numerical and source-integrity checks passed. This is a submission package for review, not a claim of successful submission or kernel verification.

## Result and relation to the question

Nipperess and Matsen [2013](https://doi.org/10.1111/2041-210X.12042) obtained exact moments for Faith's phylogenetic diversity and asked for nonlinear abundance-sensitive extensions. Chao, Chiu and Jost [2010](https://doi.org/10.1098/rstb.2010.0272) define the order-one total diversity on a clock tree of height T as

\[
D_1(S)=T\exp X(S),\qquad
X(S)=-\sum_v\frac{\ell_v}{T}\frac{k_v(S)}m\log\frac{k_v(S)}m.
\]

Here S is an actual m-subset of the distinct observed individuals and k_v(S) counts its descendants of node v. The zero-count summand is zero. The factor T is part of **total** phylogenetic diversity; dividing by T gives its mean-diversity version.

For any real s, assign local factors

\[
f_v^{(s)}(k)=\exp\!\left(-s\frac{\ell_v}{T}\frac{k}{m}\log\frac{k}{m}\right).
\]

At a tip with n_v observed individuals, set F_v(k)=choose(n_v,k) f_v(k). At a binary fork, use

\[
F_v(k)=f_v(k)\sum_{i=0}^kF_l(i)F_r(k-i).
\]

Then, with N observations in total,

\[
\mathbb E[D_1^s]=T^s\frac{F_{\rm root}^{(s)}(m)}{\binom Nm}.
\]

The proof constructs the finite sample space and the bijection splitting an actual subset between child subtrees. It does not assume independence of descendant counts. The generic product theorem allows arbitrary signed local count responses and arbitrary tree geometry; it is a specialization of classical sum-product computation, not a new general inference principle ([Kschischang, Frey and Loeliger 2001](https://doi.org/10.1109/18.910572)).

Hsieh and Chao [2017](https://doi.org/10.1093/sysbio/syw073), equations (6) and (8), transform expected branch-frequency profiles. For q=1 on a clock tree, that target is T exp(E[X]). We prove that it is at most E[D1], with equality exactly when X is constant over all possible samples. These are distinct statistical targets; the result does not invalidate their definition. Two unit branches with observed counts (2,1), rarefied to two individuals, give mean **5/3**, variance **2/9**, and transformed expected profile **2^(2/3)**.

This is a strengthened partial result: all real moments, every finite clock topology, arbitrary tip counts, and a sharp equality criterion. **Nonclock trees with a sample-dependent normalizer and order-two diversity remain open here.** Soft placement uncertainty, extrapolation, reference-tree uncertainty, and unconditional biological sampling variance are also outside the result. A focused literature search found no identical result; research priority has not been certified. See [source and fidelity audit](docs/AUDIT.md) and [selection record](docs/SELECTION.md).

## Run the algorithm and checks

The implementation and checks use only Python's standard library.

```sh
python3 algorithm.py
python3 checks/verify.py
python3 checks/integrity.py
```

`algorithm.py` without arguments runs the three-individual example. With a JSON filename it accepts a tree and a target depth, for example:

```json
{"tree": {"length": 0, "children": [{"length": 1, "count": 2}, {"length": 1, "count": 1}]}, "depth": 2}
```

The JSON adapter collapses unmarked unary length edges and refines larger forks using zero-length binary nodes. This preserves the length-based q=1 statistic. Arbitrary node-dependent factors passed to `partition` are evaluated on the resulting representation, so the adapter does not promise invariance of every generic product. Internal marks are represented by additional zero-length tips; the q=1 specialization accepts them only if every resulting observation tip has the same positive depth. Nonclock input is rejected.

`partition(tree, m, factor)` uses exact arithmetic when `factor` returns `Fraction`. `moments(tree, m, orders, precision)` uses numerical `Decimal` arithmetic, including exp and log; default precision is 60 digits, and the result is not interval certified. It accepts positive, zero, fractional and negative real moment orders represented numerically. `mean_variance` returns the first moment and the second central moment. The unit-cost arithmetic bound does not bound bit complexity or transcendental evaluation cost.

The independent subset oracle passed 224 signed rational product cases, 224 binomial normalizations, and 756 high-precision moment cases, plus clock-normalizer, variance, Jensen, unary/multifurcation, and nonclock-rejection checks. These finite checks support the implementation; they do not prove the universal theorems.

## Paper–Lean correspondence

| Paper | Lean declarations |
| --- | --- |
| Lemma 1: actual sample cardinalities | `card_obs`, `card_samples`, `samples_nonempty` |
| Lemma 2: splitting subsets and convolution | `subset_split`, `subsetSum_tip`, `subsetSum_fork` |
| Theorem 3: exact product recurrence | `dp_correct`, `average_product` |
| Lemma 4: clock normalization | `clock_lineage` |
| Theorem 5: all real moments | `weight_exp_score`, `exact_moment` |
| Lemma 6: exact variance | `variance_eq`, `exact_variance` |
| Theorem 7: gap and exact equality criterion | `profile_le_mean`, `profile_eq_mean_iff`, `profile_lt_mean` |
| Proposition 8: arithmetic budget | `operation_bound` |

`operation_bound` proves the bound on the explicitly defined recursive budget. The paper explains why postorder tabulation fits that budget; the Lean development is not a verification of extracted-program time or memory. The algebraic statements use total real division and an empty-family average of zero. The biological moment statements require 1 ≤ m ≤ N and a positive common depth.

The Challenge imports **only Mathlib** and copies `Defs.lean` literally. Solution signatures are literal copies of the corresponding library and Challenge statements. `checks/integrity.py` enforces this correspondence, the exported list, the pinned dependency, and the absence of intentional proof holes outside the Challenge.

## Palomar package and unrun validation commands

The project path is `nipperess2013.1-nonlinear-rarefaction/lean`; the metadata and comparator configuration are in `lean/palomar/NonlinearRarefaction/`. The package follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

Lean is pinned to **v4.37.0-rc1**, and the dependency manifest pins Mathlib to **31ce06eaadf4a200c0e1407c5f10953cf606b8f8**. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`. The enforcing audit traverses the library and Solution and throws an error for any other axiom, including `sorryAx`. These settings are intended validation gates; actual axiom dependencies have not been computed.

For a future compiler/Palomar validation run, from `lean/`:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/NonlinearRarefaction/comparator.json
```

These commands have **not** been run. Compiler or API corrections may remain. The comparator command follows the reference project and needs its usual sandbox environment.

`python3 checks/package.py` rebuilds [the source archive](submission/source.tar.gz) and [SHA-256 manifest](submission/SHA256SUMS). The archive contains the entire standalone question directory except generated caches and the archive itself. Rebuild the PDF by running `pdflatex paper.tex` twice in `docs/`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex produced the mathematical argument, formal draft, implementation and manuscript; a separate coordinating agent reviewed the finite-subset model, important Mathlib APIs, and package scope. No human line-by-line review is claimed. The metadata records the automation and uncompiled status. Apache-2.0; see [LICENSE](LICENSE).
