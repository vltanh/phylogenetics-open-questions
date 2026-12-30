# Additive error barriers for metric sum-of-pairs alignment

**Partial answer to `bonizzoni2001.4`.** Assume $\mathrm{P}\ne\mathrm{NP}$. For $k$ explicitly listed rows of maximum length $L$, no polynomial-time algorithm guarantees feasible cost within additive $Ck^{2-\gamma}(1+L)^B$ of optimum for any fixed rational metric on at least two letters and a gap. For the ternary unit metric and marker extensions of binary metrics the same exclusion holds for $Ck^B(1+L)^{1-\gamma}$. Here $C>0$, $B\ge0$ and $0<\gamma\le1$ are fixed. The bounds persist for fully polynomial schemes with these additive terms multiplied by $(1+1/\epsilon)^B$ on top of the usual relative error.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Marker encoding](encode.py) · [Checks](check.py) · [Lean statements](lean/palomar/RepeatSP/Solution.lean)

## Why the additive gap grows

Copying each row $s$ times multiplies the optimum by $s^2$. Selecting one representative of each original row uniformly gives the lower bound. To scale the optimum by $t$ while keeping the row count fixed, repeat each word $t$ times between markers with distinct binary labels. A cheap marker pins down matching cuts in every row. An expensive marker pays the optimal alignment cost for both adjacent copies.

[Bonizzoni and Della Vedova](https://doi.org/10.1016/S0304-3975(99)00324-2) prove exact hardness for the binary metric with distances $d(a,b)=d(b,\bot)=1$ and $d(a,\bot)=2$. [Elias](https://doi.org/10.1089/cmb.2006.13.1323) proves exact hardness for each fixed rational metric with at least two letters. [Just](https://doi.org/10.1089/106652701753307511) uses a nonmetric score for the approximation hardness reduction.

Exact metric hardness and integrality exclude an FPTAS unless $\mathrm{P}=\mathrm{NP}$. Replication and marked repetition amplify additive gaps, preserving the relative separation at positive optima. A constant relative gap, MAX SNP-hardness and the status of an ordinary PTAS remain open here.

## Encoding and checks

Use `a` and `b` for letters and `#` for the marker separator. The input diameter is the maximum distance after clearing denominators, including distances to the gap. Set the distance from the fresh separator to every other symbol equal to that diameter. The example uses unit distances.

```sh
echo '{"words":["ab","ba"],"copies":2,"diameter":1}' | python3 -B encode.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks solve small instances by shortest paths on the alignment grid with unordered pair costs. The manuscript and Lean sum ordered pairs, doubling all costs. The scaling identities are the same in both conventions.

## Verification

Lean proves the padded bound, integer precision and decoding lemmas, the row replication and marked repetition identities, the binary label construction and the length bound. The marker proof uses explicit distance hypotheses, verified for the unit metric. The manuscript checks the other metric extensions, invokes published NP-hardness and derives the polynomial-time contradictions.

The [Challenge](lean/palomar/RepeatSP/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/RepeatSP/comparator.json). The audit covers the library and Solution.

| Declaration in `RepeatSPChallenge` | Manuscript |
|---|---|
| `drift` | Theorem 3, cursor drift |
| `hit` | Theorem 3, unanimous columns |
| `synchronize` | Theorem 3, common cuts in a good marker |
| `project` | Theorem 3, separator erasure |
| `extract` | Theorem 3, intervening alignment cost |
| `repeatLower` | Theorem 3, total lower bound |
| `repeatUpper` | Theorem 3, alignment construction |
| `averagePair` | Proposition 2, independent representatives |
| `copyLower` | Proposition 2, lower bound |
| `copyUpper` | Proposition 2, identical copies |
| `amplify` | Theorem 3, optimum for the explicit encoding |
| `upper` | Section 1, padded cost |
| `exactAt` | Section 1, exact precision |
| `recover` | Section 1, decoding an optimal value |
| `gap` | Section 1, threshold decision |
| `size` | Section 3, length of a marked row |
| `indices` | Section 3, distinct binary labels |
| `unitGuard` | Section 3, unit metric projection |
