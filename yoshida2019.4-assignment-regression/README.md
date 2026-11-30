# Exact finite Stiefel regression through assignment certificates

**Question:** `yoshida2019.4` — Yoshida, Zhang, and Zhang (2019), best-fit Stiefel tropical linear spaces of arbitrary prescribed dimension under the **sum of tropical distances**.

**Status:** substantive research draft; source-reviewed Lean proof scripts, **uncompiled**. The exact finite-presentation formulation is established mathematically with explicit classical assignment/LP background. Efficient general solution, scalability, independent novelty review, and kernel verification remain open.

## Result

For `m` observations in `R^e / R1` and any finite `r × e` presentation, `1 ≤ r ≤ e`, the original regression objective has an exact native-indicator formulation with:

- **`m r e²` Boolean variables**;
- `r e + m(r e + r + 2e + 1)` real variables;
- `O(m r e² + r e)` affine constraints and indicators;
- no explicit list of Plücker coordinates or circuit subsets;
- no guessed big-M constant or artificial box on presentation entries, fitted points, or dual prices.

The model introduces fitted points, certifies each through maximum-weight rectangular assignments, and shares one assignment dual across the column-covering witnesses for that observation. Actual one-hot selectors and selected-edge values are included; this is not an abstract optimization promise.

Fixing the matching choices gives a rational LP. Exhaustive enumeration uses at most `(e! / (e-r)!)^(m e) ≤ e^(m e r)` branches, with a polynomial-size LP per branch. Standard LP theory then gives rational attainment and membership of the rational-budget decision problem in NP. **The polynomial model size is not a polynomial running-time bound.**

The formulation addresses the original finite Stiefel sum-distance problem. It does not change to tropical-polytope fitting, worst-case distance, or rows restricted to observed data.

## Why this question, and what is new

The 2019 source asks for a general construction after treating a special exact hyperplane case and approximate sample-row search. Its Remark 4.3 identifies the complexity of the Stiefel projection map as an obstacle to a mixed-integer formulation. This package avoids that map altogether.

The loop-free initial-matroid characterization and Stiefel matching representation are classical. They are credited to [Fink–Rincón (2015)](https://doi.org/10.1016/j.jcta.2015.06.001) and reproved here to make the regression encoding reviewable. No novelty is claimed for Hungarian duality, finite LP enumeration, or standard rational-LP facts. The proposed new contribution is their explicit polynomial assignment-indicator application to arbitrary-rank Stiefel regression.

The session excluded previously worked targets `lin2018.1`, `lin2018.2`, `lin2018.3`, `yoshida2019.1`, `yoshida2019.5`, `page2020.1`, and `comaneci2024.1`. The 2017 hyperplane-regression hardness direction takes priority in this batch, followed by this complementary exact model. No earlier PR for `yoshida2019.4` was found in the reviewed repository history.

## Proof and source fidelity

For `w_ij = A_ij - y_j`, a point `y` belongs to `L(A)` exactly when every column occurs in some globally maximum-weight row-complete injection. The paper gives both directions of expanding maximal-minor circuits, using

`sum_i A[i,f(i)] + y[j] = weight(A-y,f) + sum_{l in S} y[l]`

when `f` uses the columns `S \ {j}`. Lean defines `InStiefel` by this exact expanded circuit condition, not by an assumed membership promise.

The switching lemma takes rows reachable from a distinguished unmatched column in the alternating assignment graph. Switching those rows preserves both injections, inserts the column, and conserves the total weight. This proves the assignment characterization without an assumed valuated-matroid exchange theorem.

The indicator formulation uses shared row prices and nonnegative column prices, covering one-hot assignments, selected-edge value equalities, equality of assignment and dual values, and the exact tropical-distance epigraph. Column prices are retained because a loop-free initial matroid can have mandatory columns. The matrix `[[10,9,0],[10,0,9]]` has assignment optimum `19` with row prices `(9,9)` and column prices `(1,0,0)`.

### Explicit background boundaries

| Interface | Paper and Lean treatment |
|---|---|
| Literal minors to expanded assignment circuits | Both grouping directions appear in paper Section 2; the offset identity is a Lean target. The expanded condition is Lean's definition. |
| Nearest point in `L(A)` exists | Published Blue Rule, [Yoshida–Zhang–Zhang, arXiv v2, Theorem 2.7](https://arxiv.org/abs/1710.02682). The introduced-point distance epigraph is formalized. |
| Assignment strong duality | Paper Background D and Lean `AssignmentDuality` are the same explicit hypothesis. The standard theorem is not separately reconstructed and is not a project axiom declaration. |
| Finite matching-branch reduction | Unconditional theorem with actual expanded circuit constraints and true tropical loss. |
| Dual/indicator soundness | Unconditional Lean theorems. |
| Dual/indicator completeness | Explicitly assumes Background D in both paper and Lean. |
| Rational LP attainment, small witnesses, NP membership, runtime accounting | Standard consequences cited to Schrijver; not separately formalized or claimed kernel-verified. |
| Python and the external optimizer | Outside Lean. Results are accepted only after exact rational primal/dual replay. |

Scope is finite presentations and finite coordinate data. Sparse extended-real presentations, arbitrary non-Stiefel spaces, and requiring the entire fitted space to remain in ultrametric tree space are outside this result.

## Paper-to-Lean map

| Paper statement | Lean declaration |
|---|---|
| Lemma 1: alternating switch | `alternating_switch` |
| Proposition 2: membership | `circuit_iff_loopFree` |
| Section 2: shifted weights and offset | `shifted_weight`, `circuit_term_shift` |
| Theorem 3: distance epigraph and total-loss sublevel | `lossBound_iff_distance_le`, `regression_iff_distance` |
| Theorem 3: exact matching branches | `regression_iff_branch` |
| Section 4: weak duality | `weak_duality` |
| Theorem 4: shared-price certificates | `dualCertificate_sound`, `dualCertificate_iff` |
| Theorem 5: Boolean selector encoding | `indicator_iff_dualCertificate`, `indicator_iff_circuit` |
| Theorem 5: exact regression model | `regression_iff_indicator`, `indicatorRegression_sound` |
| Section 4: nonnegative finite feasible cost | `distance_nonneg`, `row_mem_stiefel`, `regression_has_finite_bound` |
| Theorem 5: Boolean assignment count | `selector_assignment_count` |

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and rendered paper.
- `lean/StiefelRegression/`: definitions and complete proof scripts.
- `lean/palomar/StiefelRegression/`: independent Challenge, matching Solution, comparator, v0.4 metadata.
- `lean/scripts/Audit.lean`: prepared axiom-audit commands.
- `lean/scripts/prepare_package.py`: deterministic source/metadata synchronization.
- `checks/model.py`: general native-indicator exporter and small-instance exact-certificate solver.
- `checks/verify.py`: independent original-minor, switching, and global regression checks.
- `checks/audit_source.py`: read-only definition/signature correspondence and source-hole audit.
- `checks/results.json`: exact-check summary; `checks/fixture.lp`: exported 54-indicator fixture.
- Submission instructions and archive: prepared by the coordinating workflow.

## Checks performed

- **7,329** exhaustive original-minor versus assignment comparisons.
- **300** shifted higher-rank comparisons, including rank three.
- **606** exact rational alternating switches.
- The mandatory-column dual fixture above.
- **1,728** regression LP branches, each with exact rational primal feasibility, dual signs, stationarity, and zero gap.
- All **18** library/Challenge/Solution target signatures and copied definitions agree.
- No proof holes or added axioms in library/Solution; intentional Challenge placeholders only.
- Metadata validates against the official v0.4 schema.

The regression fixture is `[(0,0,0),(0,4,0),(0,0,4)]`, rank two. Its exact optimum is **4**: 448 branches have optimum 4 and 1,280 have optimum 8. One optimal finite presentation has two identical rows `(-4,0,0)`. This validates the implementation; it is not a new claim about the source paper's already tractable special case or evidence of general scalability.

**Lean was not compiled.** No kernel check, executable axiom audit, Comparator/NanoDa run, or Palomar submission was performed. Source audits do not replace elaboration.

## Reproduce

From this directory:

```sh
python -m pip install -r checks/requirements.txt
python checks/audit_source.py
python checks/verify.py
python checks/model.py checks/fixture.json --rank 2 --lp checks/fixture.lp
python checks/model.py checks/fixture.json --rank 2 --solve-small
```

`--lp` exports a general-rank model and does not invoke a solver. Its native indicator syntax requires a supporting optimizer; no commercial indicator solver was run here. `--solve-small` is an exhaustive validation implementation with a branch cap. It fails instead of accepting an uncertified rational reconstruction. Recorded NumPy/SciPy versions are pinned in `checks/requirements.txt`; exact certificate acceptance does not use floating-point tolerances.

Prepared verification commands, **not run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StiefelRegression/comparator.json
```

The comparator must be installed in the verification environment. Only `propext`, `Quot.sound`, and `Classical.choice` are permitted. Lean/Mathlib are pinned to the reference layout's `v4.37.0-rc1`.

## Remaining work

1. Compile and repair elaboration issues, then run axiom and comparator checks.
2. Obtain independent mathematical and novelty review of the encoding.
3. Benchmark native indicators on general-rank data; no scalability claim is made here.
4. Develop assignment-based branch-and-cut, smaller cover families, parameterized algorithms, or approximation guarantees.
5. Extend to sparse presentations only after checking support and finite-coordinate feasibility.

## Sources

- [Yoshida, Zhang, Zhang (2019), original problem](https://doi.org/10.1007/s11538-018-0493-4); [preprint](https://arxiv.org/abs/1710.02682).
- [Fink and Rincón (2015), Stiefel tropical linear spaces](https://doi.org/10.1016/j.jcta.2015.06.001); [preprint](https://arxiv.org/abs/1305.6329).
- [Kuhn (1955), Hungarian assignment method](https://doi.org/10.1002/nav.3800020109).
- [Schrijver, Theory of Linear and Integer Programming](https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326), Chapters 7, 10, 13, 19.

The maintainer requested the research and packaging. AI agents wrote the mathematical draft, implementation, Lean source, and manuscript. No source author was contacted and no human endorsement is implied.

## Submission bundle

[palomar-submission.zip](palomar-submission.zip) contains this question's paper, Lean project, metadata, and checks. [SUBMISSION.md](SUBMISSION.md) specifies the project path, review status, and verification commands. [MANIFEST.sha256](MANIFEST.sha256) covers the source files; [palomar-submission.zip.sha256](palomar-submission.zip.sha256) covers the archive.
