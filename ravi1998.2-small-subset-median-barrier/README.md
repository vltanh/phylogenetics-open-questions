# Medians of small leaf sets cannot beat factor two

Research draft for **`ravi1998.2`**, the 1998 question about tree alignment on arbitrary trees using Steiner sequences of three input leaves as ancestral labels.

## Result

For **every fixed subset limit `p ≥ 2`**, this candidate strategy has worst-case approximation supremum **exactly 2 already on stars**, in the model with a supplied metric scoring table. The lower bound permits **every tied median of every nonempty subset of at most `p` leaves**, so it covers the original algorithm's choice of one median per subset.

All input strings have length exactly one. We prove from ordinary alignment columns that every subset median and every global optimum is one-letter, while allowing arbitrary finite ancestral strings in the definitions.

For integers `M ≥ 3` and `n ≥ 2p+2`, the construction has a distinguished letter `h`, `n` leaf letters and one decoy letter for every `p`-subset. Its exact values are:

| Quantity | Value |
|---|---|
| Unrestricted optimum | `nM`, uniquely attained by `[h]` |
| Cost of any leaf label | `2(M−1)(n−1)` |
| Cost of any decoy label | `2Mn−(M+1)p` |
| Best candidate cost | Minimum of the preceding two values |
| Complete candidate pool | All leaf and decoy one-letter labels; `[h]` is excluded |

For `p=3`, `M=n`, and every `n≥8`, the exact ratio is **`2−4/n+2/n²`**. For arbitrary `p≥2` and `q≥1`, the explicit choice `n=M=(p+4)(q+1)` makes every candidate cost strictly more than `(2−1/q)OPT`. The classical medoid averaging bound supplies the matching upper bound on stars; it is credited rather than claimed as a new algorithm.

The scoring table satisfies the triangle inequality, including its uniform gap cost `3M`. Every positive cost lies in `[M−1,3M]`, a ratio at most `9/2`.

## Scope

This is an **unconditional limitation of the candidate set**, not an NP-hardness or computational inapproximability result. Giving the algorithm every permitted median for free does not remove the obstruction. The unrestricted optimum on the explicit family is easy to recognize.

The alphabet and the supplied scoring table grow with the instance; for fixed `p` their size is polynomial in `n`. Fixed DNA/protein alphabets and a scoring table fixed independently of input remain outside the claim. Algorithms introducing labels beyond medians of the original small leaf subsets are also outside it. The exact factor-two supremum statement concerns stars, and the star family rules out a universal factor below two for the candidate restriction on arbitrary trees. It does not replace the published bounds for bounded-degree or regular trees.

## Files and formal boundary

- `docs/paper.tex`, `docs/paper.pdf`: complete manuscript and rendered PDF.
- `lean/MedianBarrier/Defs.lean`: shared canonical definitions only, including finite words, actual gap columns, the one-letter edit DP, metric letters and all-ties median pool.
- `lean/MedianBarrier/Alignment.lean`: proves that the DP is attained and is a lower bound on every ordinary alignment of the stated rows. Empty columns are allowed and cost zero.
- `lean/MedianBarrier/{Metric,Candidates,Optima,Ratio,UpperBound,Main}.lean`: metric proof, all candidate/optimizer characterizations and quantitative bounds.
- `lean/palomar/MedianBarrier/{Challenge.lean,Solution.lean,comparator.json,formalization.yaml}`: independent **14-target** Palomar package. Challenge imports only theorem-free `Defs`; Solution imports the implementation. Shared nominal types remain identical.
- `checks/check_reduction.py`, `checks/verification.json`: independently written metric and literal weighted-edit checks.
- `checks/check_package.py`, `checks/package_checks.json`: static statement, dependency-pin, placeholder and metadata checks.
- `SOURCE_NOTES.md`, `ATTEMPTS.md`: source interpretation, earlier results, selection and mathematical pivots.

All finite new statements in the manuscript have matching Lean targets. The supremum and limiting prose follow from universal finite inequalities and explicit integer-factor witnesses; no separate analytic supremum formalization is claimed. No external hardness theorem is assumed or needed.

### Theorem map

| Paper | Submitted target(s), namespace `MedianBarrierChallenge` |
|---|---|
| Theorem 1 | `scoring_is_metric`, `scoring_range` |
| Lemma 2 | `edit_to_is_column_minimum`, `nonsingleton_edit_lower` |
| Theorem 3 | `every_subset_median_is_singleton`, `hub_is_no_small_subset_median`, `candidate_characterization` |
| Theorem 4 | `star_leaf_cost`, `star_decoy_cost`, `hub_is_unique_global_optimum`, `exact_pool_optimum` |
| Corollary 5 | `triple_star_obstruction` |
| Theorem 6 | `no_factor_below_two` |
| Theorem 7 | `star_medoid_upper` |

## Verification status

**Source-reviewed, uncompiled draft.** No Lean compilation, runtime axiom audit, Palomar Comparator run or NanoDa run was performed. The proof library and Solution contain no `sorry`, `admit` or custom `axiom`; only the independent Challenge contains its 14 intentional placeholders. Static scans are not kernel verification.

Lean and Mathlib are pinned to **`v4.37.0-rc1`**, with a resolved manifest. Official Palomar **v0.4** metadata validation passes. The static checker also confirms exact implementation/Challenge/Solution statement signatures and the theorem-free local import boundary.

The independent checker passed **27** parameter settings with `6≤n≤10`, `2≤p≤4`, `M∈{3,n,2n}`, and `n≥2p+2`:

- **44,306,826** metric triangle checks, including the gap.
- **2,898** leaf subsets and **12,510** tied-median memberships.
- **33,677** literal words, **280,376** standard edit-DP distances, and **3,377,576** word/subset comparisons.

Every finite alphabet and eligible leaf subset in these settings was enumerated. Word checks used all lengths 0–2 when `n≤8`; for larger `n`, all lengths 0–1 plus seeded words of lengths 2–3. Seeded length-three words were also checked for smaller instances. The unrestricted and restricted formulas, exact candidate pool and triple specialization all passed.

### Reproduction

From this directory:

```bash
python3 checks/check_reduction.py
python3 checks/check_package.py
```

To include official schema validation, supply a local copy of the v0.4 schema:

```bash
python3 checks/check_package.py --schema /path/to/formalization-v04-schema.json
```

Future compilation and audit, not run for this draft:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Credit and review

Ravi–Kececioglu's model and question, Wang–Gusfield and Wang–Jiang–Gusfield's approximation schemes, and Lancia–Ravi's GESTALT work are cited in the manuscript and source notes. GPT-6 Astra Pro agents developed the construction, wrote the paper and proof scripts, and performed independent source and computational review. Human mathematical review, exhaustive novelty certification, source-author endorsement and Palomar acceptance remain unclaimed.
