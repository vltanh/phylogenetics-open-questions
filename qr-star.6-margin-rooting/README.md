# A maximum of positive-margin residuals for consistent species-tree rooting

**Status:** **Claimed (solved)** for `qr-star.6`.

**Question:** `qr-star.6`, from Tabatabaee, Roch and Warnow (2023). **Result:** a constructive answer to the request for consistent nonlinear rooting costs: a maximum of invariant and positive-margin order residuals, followed by a maximum across quintets. The algorithm roots a supplied correct unrooted species tree of any size without a separate rooted-shape classifier or fitted penalty weights.

The [draft paper](docs/paper.pdf), [Lean source](lean/MarginRooting/Schedule.lean), [reference CLI](checks/root_margin.py) and [Palomar submission archive](submission.zip) are included. The Lean development is a **source-reviewed, uncompiled proof draft**. No Lean compilation, kernel verification, executable axiom audit, Comparator or NanoDa run has been performed. The archive is prepared for submission, not submitted to a registry.

## Result

For a candidate rooted quintet signature $r$, empirical topology frequencies $f$, and positive margin $\tau$, use

\[
D_\tau(r,f)=\max\left(\{0\}\cup
\{|f_i-f_j|:\text{the signature requires }p_i=p_j\}\cup
\{\tau+f_j-f_i:\text{the signature requires }p_i>p_j\}\right).
\]

The global cost is the **maximum** of these local costs over a fixed root-identifying quintet family $Q$. Each candidate supplies its own invariant and order constraints; no preliminary empirical shape classification is used.

Suppose every empirical coordinate is within $e\ge0$ of its population value, and every required true order gap is at least $g>0$. If

\[
4e<\tau\le g,
\]

the true candidate is the unique global minimizer. In particular, $\tau=5e$ and $g\ge5e$ give true score at most $2e$ and every false score at least $3e$. A complete finite certificate separates **all 10,920 ordered pairs of distinct labeled rooted-quintet signatures**, covering all 105 rooted quintets and all three shapes.

For $m\ge1$ independent complete gene-topology observations, put

\[
e_m(\delta)=\sqrt{\frac{\log(30|Q|/\delta)}{2m}},\qquad \tau=c e_m(\delta),\quad c>4.
\]

Then

\[
m\ge\frac{c^2}{2g^2}\log\frac{30|Q|}{\delta}
\quad\Longrightarrow\quad
\Pr(\text{true root is not the unique minimizer})\le\delta.
\]

The default multiplier is $c=5$, giving constant 25. The formal probability proof constructs the actual IID product measure and derives Hoeffding concentration from Mathlib's bounded-variable and independent-sum subgaussian theorems. Quintet restrictions of the same gene tree may be arbitrarily dependent.

### Consistency needs a vanishing calibration

The implementation defaults to

\[
\delta_m=\frac{\delta}{(m+1)^2},\qquad
\tau_m=5\sqrt{\frac{\log(30|Q|/\delta)+2\log(m+1)}{2m}}.
\]

The source proof includes the scalar limits for this concrete schedule. This margin tends to zero while dominating the $m^{-1/2}$ noise scale. At every fixed positive-gap model, the failure probability is eventually at most $\delta/(m+1)^2$, hence tends to zero. A fixed value of $\delta$ in the first radius gives a finite-sample guarantee; it alone is not a statistical-consistency claim. The CLI exposes fixed calibration explicitly for that purpose.

## Run the rooting algorithm

From this directory:

```sh
python3 checks/root_margin.py \
  --species species.nwk --genes genes.nwk --delta .05 --output roots.json
```

Use `--calibration fixed` for the fixed-sample formula. The default is `--calibration vanishing`.

The species file must contain one unrooted binary tree on at least five taxa; the gene file contains one or more complete binary gene trees on the same taxon set. Newick branch lengths, internal labels, quoted taxon labels and comments are accepted. The algorithm ignores branch lengths and gene roots. It reports a directly usable `rooted_topology_newick` string without branch lengths, the chosen root edge, all exact numerical ties, every candidate score, the selected quintets, the fifteen-category counts, the margin, `calibration` and `effective_delta`. The numerical gap $g$ is not an input; the stated confidence certificate is conditional on $g\ge\tau$.

The quintet construction selects a witness at each internal species-tree vertex and removes duplicates, giving $\lceil(n-2)/3\rceil\le |Q|\le n-2$. A quintet witnesses a vertex if it meets all three incident components. A family identifies every root edge exactly when it witnesses every internal vertex. The paper gives the graph proof and credits the existing linear-encoding and triplet-cover ideas.

The transparent implementation costs $O(mn|Q|+n^2|Q|)$ in naive traversals, with $O(n|Q|)$ score evaluations and stored views. It is a working reference implementation, not a performance claim against the optimized QR software. Scores use floating-point arithmetic; the proof is a theorem about the mathematical objective, not a verified Newick parser or numerical implementation.

## Verification and proof correspondence

Run the independent checks:

```sh
python3 checks/build_tables.py --check
python3 checks/verify_root_margin.py
python3 checks/verify_msc.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py --check
```

The graph and score check covers 1,065 labeled unrooted trees on five through seven taxa, all 6,750 quintet families on five and six taxa, 224,070 rooted/unrooted topology-extraction comparisons, and 10,920 exact rational wrong-score comparisons. An independent Kingman-history enumerator checks 81 positive-length MSC laws across the three canonical shapes and 8,424 further wrong-score comparisons. No stochastic simulation is used for these checks.

| Paper claim | Lean source declarations |
| --- | --- |
| Theorem 1: all 105 signatures separated | `all_signatures_separated` |
| Theorem 2: deterministic global bounds and unique minimizer | `true_global_score_le`, `false_global_score_ge`, `global_unique_minimum`, `global_argmin_correct`, `five_error_bounds` |
| Lemma 3: actual IID concentration | `iid_coordinate_deviation`, `iid_uniform_deviation` |
| Theorem 4: finite rooting error | `iid_root_failure_bound` |
| Theorem 5: confidence and sample budget | `iid_root_confidence`, `iid_root_confidence_five` |
| Theorem 6: consistency under a vanishing schedule | `iid_root_consistent` |
| Corollary 7: the concrete default schedule | `polynomial_confidence_valid`, `polynomial_confidence_vanishes`, `polynomial_confidence_radius_vanishes`, `iid_root_consistent_polynomial` |

Definitions in the independent Palomar Challenge are copied byte-for-byte from `TableData.lean` and `Defs.lean`. The Solution imports the substantive proofs and states identical theorem headers. Intentional theorem holes occur only in the Challenge; the source development uses no `sorry`, `admit`, custom axiom or `native_decide`. See [VERIFICATION.md](VERIFICATION.md) for the exact verification boundary and [RESEARCH.md](RESEARCH.md) for the selection and novelty audit.

## What the result does and leaves open

The formal claims use the explicit ADR signature table, an injective restriction map and bounded IID observations. The paper separately instantiates them using the published MSC laws and a hand-proved graph construction. The all-taxon guarantee assumes a correct supplied unrooted species topology, independent true gene trees, one lineage per species, and finite positive internal coalescent lengths.

This is a new objective and proof construction for the nonlinear-cost direction. General rooting identifiability, the ADR inequalities, and linear-size quintet encodings are prior results. We do not claim an improved worst-case branch-length order, optimal constants or better empirical accuracy than QR-STAR. Gene-tree estimation error, missing taxa, correlated loci, adaptive quintet sampling and optimized implementation remain open extensions.

Primary sources: [ADR 2011](https://doi.org/10.1007/s00285-010-0355-7), [QR 2022](https://doi.org/10.1093/bioinformatics/btac224), [QR-STAR 2023](https://doi.org/10.1089/cmb.2023.0185), and [Tabatabaee's 2025 dissertation, Chapter 4](https://www.ideals.illinois.edu/items/139482).
