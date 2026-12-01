# Variance of leaf-depth variance: Yule and PDA formulas

**Question:** `fischer2023-balance.14` — Tree shape and balance, theoretical.  
**Result:** **Claimed**, complete for both requested models and every positive leaf count.  
**Formal status:** pinned Lean build and all 24 Solution and library axiom checks passed.

For leaf depths $d_1,\ldots,d_n$, write

$$
V=\frac1n\sum_i d_i^2-\left(\frac1n\sum_i d_i\right)^2,
\quad H_n=\sum_{j=1}^n\frac1j,
\quad K_n=\sum_{j=1}^n\frac1{j^2},
\quad R_n=\prod_{j=1}^{n-1}\frac{2j}{2j-1}.
$$

This contribution gives explicit formulas for the variance of the random statistic $V$:

$$
\operatorname{Var}_{\mathrm Y}(V)=
\frac{124n^3+1095n^2+2336n-27}{9n^3}
-\frac{8(n+1)}{n^2}H_n^2
-\frac{2(13n^2+98n+77)}{n^3}H_n
-\frac{4(n^2-1)}{n^2}K_n,
$$

$$
\begin{aligned}
\operatorname{Var}_{\mathrm{PDA}}(V)={}&
-\frac{(n-1)^2}{4n^2}R_n^2
+\left(-\frac{11n}{24}-\frac{47}{48}+\frac5{6n}
+\frac{35}{48n^2}-\frac1{8n^3}\right)R_n\\
&+\frac{8n^2}{45}+\frac{244n}{105}-\frac{754}{315}
-\frac1{15n}-\frac{26}{63n^2}+\frac{13}{35n^3}.
\end{aligned}
$$

Both formulas hold for every $n\ge1$. They are zero for $n=1,2,3$; at $n=4$, they give $121/1152$ and $121/1600$, respectively. Here PDA means the uniform law on leaf-labelled rooted binary trees. The paper explains its equivalent shape law obtained from uniform ordered trees.

The formulas require $O(n)$ rational arithmetic operations and a constant number of running accumulators. This bound counts arithmetic operations, not bit operations. The contribution also supplies every PDA joint moment $\sum_T S(T)^aQ(T)^b$ with $a+2b\le4$, as a nine-entry finite coefficient table.

## Prior work and novelty

The two means of $V$ were already derived by [Coronado, Mir, Rosselló and Rotger (2020)](https://doi.org/10.1186/s12859-020-3405-1). They are reproduced and credited as consistency checks. The new claims are the two variances requested in [Fischer et al., Chapter 7 (2023)](https://doi.org/10.1007/978-3-031-39800-1). The later [Bauman–Rosenberg basis-statistics preprint](https://arxiv.org/abs/2610.40894) explicitly excludes this statistic from its two bases. The repository and literature screen, including the reason for parking adjacent question `.13`, is in [docs/RESEARCH.md](docs/RESEARCH.md).

## Contents

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact rational evaluator](checks/evaluate.py), using only the Python standard library.
- [Lean proof library](lean/LeafVariance/Main.lean), with actual tree histories and actual ordered-tree sums.
- [Independent Challenge](lean/palomar/LeafVariance/Challenge.lean), [matching Solution](lean/palomar/LeafVariance/Solution.lean), strict Comparator configuration, and official-schema metadata.
- [Verification record](VERIFICATION.md) and [submission instructions](SUBMISSION.md).
- `submission.zip`, `MANIFEST.sha256`, and `submission.sha256`: deterministic submission bundle and checksums.

## Evaluate and reproduce the checks

```sh
python3 checks/evaluate.py 100 --model both
python3 checks/verify.py
python3 checks/verify_pda_tables.py
```

The evaluator prints exact means, variances, and second moments. The enumerator checks 19,767 non-plane shapes through 16 leaves under both laws. The independent PDA checker reads the literal Lean source and checks all nine polynomial expansions and all nine coefficient equations.

The optional Yule symbolic checker and packaging validator use the versions listed in `checks/requirements-validation.txt`:

```sh
python3 -m pip install -r checks/requirements-validation.txt
python3 checks/verify_yule_certificates.py
python3 checks/package.py
```

The Palomar interface fixes 91 literal primitive definitions and contains 24 intended theorem placeholders in the independent Challenge. Each Solution and library target depends only on `propext`, `Classical.choice`, and `Quot.sound`. The standard identification of the PDA shape law with the uniform ordered-tree experiment is proved in the manuscript. Comparator and NanoDa replay remain pending.
