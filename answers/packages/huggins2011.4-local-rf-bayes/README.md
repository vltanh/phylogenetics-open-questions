# Exact local RF Bayes estimators

**Question:** `huggins2011.4`, Huggins et al. (2011), *Bayes Estimators for Phylogenetic Reconstruction*, [doi:10.1093/sysbio/syr021](https://doi.org/10.1093/sysbio/syr021).

**Result:** an exact characterization and two algorithms for capped Robinson–Foulds Bayes estimators, for an arbitrary finite weighted posterior on any number of taxa. Input and output trees may be unresolved.

**Status:** The pinned Lean build, axiom audit, and default-kernel Comparator passed for all 15 targets. The independent exact checks also passed. The local Comparator run used a temporary configuration with NanoDa disabled because the executable was unavailable.

## Main result

Write `D(T,U)` for split symmetric difference, and cap it at `C`. Huggins et al.'s half-distance convention has `d_RF=D/2` and `K=C/2`, with identical minimizers.

For any retained subset `A` of posterior trees, let `w_A` be its total weight, `q_A(s)` its split supports, and `b_A = sum_s min(q_A(s), w_A-q_A(s))`. The exact optimal risk is the minimum over retained subsets of

`L_A(C) = b_A + C(W-w_A)`.

Every optimal tree is a compatible weighted-majority consensus of its active subset, with all compatible choices at exactly half support allowed. The active subset consists of sampled trees at distance strictly below `C`.

For small caps, the estimator returns a posterior mode. For caps at least the maximum tree distance, it returns an ordinary RF median. At an intermediate cap, the objective rewards posterior mass in a neighborhood of each candidate, with weight decreasing linearly to zero at the cap.

The result gives three reductions:

- **Only cliques are needed.** Join sampled trees when their raw distance is `< 2C`. Enumerate all nonempty cliques, not just maximal cliques; form their weighted-majority consensuses. A winning clique also describes every compatible half-support refinement belonging to that family of optima.
- **Only observed splits are needed.** Every optimum uses observed splits and lies at raw distance `< C` from a positive-weight input. Enumerating these finite Hamming balls finds **all** optimizers. For each fixed cap, its running time is polynomial in sample size and taxon count; the exponent depends on the cap.
- **The whole cap path is explicit.** It is the lower envelope of retained-set lines. Retained mass increases monotonically with the cap. An equally weighted sample of size `m` has at most `m` open affine risk regimes, although many trees can tie within a regime or at a boundary.

The ordinary weighted-majority RF theorem is credited background and is reproved in the Lean draft. The proposed new scope is the complete capped-loss characterization, clique and observed-split locality, and their exact algorithms. General polynomial-time complexity and a cap-only FPT result are not established.

## Run the exact solver

Python 3, standard library only:

```sh
python solver.py examples/quartet.json --cap 1 --method cliques --path
python solver.py examples/quartet.json --cap 3/4 --method radius
python checks/verify.py
python lean/scripts/sync_submission.py --check
```

`--cap` uses **half** split symmetric difference. The JSON input supplies at least four distinct named taxa, nonnegative rational weights, and each tree's nontrivial splits, listing either side of a split. Identical trees are merged and weights normalized. Zero-weight inputs are discarded. Incompatible input split sets are rejected. The output uses exact rational risk values.

The clique solver returns canonical strict-majority optimizers and retained-set certificates. In each certificate, include `strict` splits and any compatible subset of `ties`; these families collectively contain every optimum. The radius solver lists every optimal split system explicitly. The `--path` output gives the risk on each open cap interval and lists canonical trees. Run either solver at a breakpoint to recover all its ties. Internal certificate masks and `cap_path_raw_D` use raw distance.

The example gives weight `1/3` to each binary quartet. The three binary modes win for `0<K<3/4`; the star and three binary trees tie at `K=3/4`; the star wins for `K>3/4`. At `K=1`, its expected loss is `1/2`.

## Paper and formal scope

The draft is [docs/paper.tex](docs/paper.tex); its PDF is generated from that file. The Lean project models trees directly as compatible finite split systems. `CanonicalSplit` and `SplitCompatible` give the concrete anchored-taxon representation. Its standard equivalence to graph representations of phylogenetic trees is cited background, not a newly formalized graph theorem.

| Paper result | Lean declarations |
|---|---|
| Lemma 1: majority feasibility and every RF median | `majority_feasible`, `medianCost_le`, `linearRisk_eq_iff`, `rule_iff_between` |
| Theorem 2: every capped-loss optimum | `optimal_active_certificate`, `optimal_iff_clique_consensus`, `active_clique` |
| Corollary 3: no unseen split; strict posterior ball | `optimal_observed_ball` |
| Proposition 4: retained mass along the cap path | `retained_mass_monotone`; `uniform_mass` gives the integer slopes |
| Proposition 5: exact quartet crossover | `quartet_star_risk`, `quartet_binary_risk`, `quartet_boundary` |

`Optimal` is the risk-comparison predicate; the main theorem separately requires the candidate to be feasible. The operation counts and risk-envelope segment bound are direct finite algorithmic consequences discussed in the paper. The Lean draft does not formalize Python execution, bit complexity, or a general machine-cost semantics.

## Verification

`checks/verify.py` independently enumerates all 4, 26, and 236 unrooted compatible split systems on four, five, and six taxa, including unresolved trees. It checks 214 posterior/cap cases, 277 optimal trees, and 93 open cap regimes against literal exhaustive objective evaluation. It verifies all ties, both solvers, locality, active cliques, and exact rational cap boundaries.

The separate integration review in `checks/independent_tree_audit.py` checks another 720 posterior/cap cases without importing the solver. `docs/research-selection.md` records cross-question priority and prior-work exclusions.

`lean/scripts/sync_submission.py --check` checks exact source agreement of the independent Challenge definitions, all 15 exported theorem signatures, Solution wrappers, comparator target list, and audit script. It rejects admissions and custom axioms in proof files and Solutions. The separate Lean build and Comparator verify the proofs.

To reproduce the pinned build and axiom audit:

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 scripts/Audit.lean
```

Only the independent Challenge contains intentional `sorry` statements. All 15 audited proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The handoff below gives the Comparator command and the configuration used for the local default-kernel run.

## Layout

- `docs/`: manuscript and research/audit notes.
- `solver.py`, `examples/`, `checks/`: exact rational algorithms and independent checks.
- `lean/LocalRF/`: finite split definitions and proof drafts.
- `lean/palomar/LocalRF/`: independent Challenge, matching Solution, comparator, formalization metadata.
- `lean/scripts/`: source synchronization check and kernel axiom audit.

## Prior work and remaining questions

The source proposal and ordinary RF-majority result are credited to Huggins et al. (2011) and Holder, Sukumaran, and Lewis (2008). Repository work on `huggins2011.1` and `holder2008.1` was explicitly excluded. Targeted searches did not locate this exact retained-clique result, but no exhaustive novelty certification is claimed.

The unrestricted finite posterior objective is characterized. Still open in this package: general polynomial-time complexity, cap-only fixed-parameter tractability or hardness, binary-only actions, statistical posterior approximation guarantees, and empirical performance on biological samples. No source authors were contacted.

The-Anh Vu-Le directed the work. OpenAI Codex wrote the mathematical draft, Lean sources, and implementation; a separate agent reviewed mathematical scope and checked the result against exhaustive tree spaces. No human line-by-line review is claimed. Apache-2.0; see the repository license.

## Submission bundle

[Review record and submission fields](docs/SUBMISSION.md) · [Portable source archive](submission/huggins2011.4-local-rf-bayes-palomar.tar.gz) · [Archive checksum](submission/SHA256SUMS).
