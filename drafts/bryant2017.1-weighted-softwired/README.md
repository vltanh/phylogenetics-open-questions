# Weighted softwired parsimony: exact penalties and a uniform-weight reversal

**Verification, 29 November 2026.** The pinned Lean build and axiom audit passed. Sandboxed Comparator accepted all 23 targets. The draft notes below record the original review.

**Question:** `bryant2017.1`, Bryant–Fischer–Linz–Semple (2017), concluding weighted-parsimony conjecture.

**Result:** for the source's fixed-weight, maximum-over-displayed-trees criterion, use

\[
Q(N)=\sum_i\min_{T:\,w_i(T)>0}\{\operatorname{PS}(\chi_i,T)-\log_r w_i(T)\}.
\]

The profiled likelihood is `exp(-(Q(N)+m) log r)` for `m` independent characters. This preserves all rankings and ties, allows different distributions at every site, handles zero weights through their positive support, and imposes no bound on network size or number of displayed trees. The classical Tuffley–Steel tree profile is an explicitly cited input. The logarithmic transformation is elementary; the package makes the conjecture's interpretation and normalization consequences precise.

**Verification status:** mathematical and Lean-source review, exact executable checks, and statement/definition fidelity checks completed. The Lean code is a complete **draft with no proof placeholders in the library or Solution**. Lean compilation, the kernel axiom audit, Comparator and NanoDa have **not been run**, as requested. No machine verification or external submission is claimed.

## Strong consequences

| Result | Exact scope |
| --- | --- |
| Fixed-weight characterization | Arbitrary finite candidate sets, integer parsimony scores, nonnegative weights of positive total mass, and arbitrary independent sites. The source model is obtained using its classical tree-profile/attainment input. |
| Uniform correction | Uniformity separately within each network gives `PS_soft(N) + m log_r |D(N)|`. Equal display-set size is a safe case for the original unweighted ranking. |
| Strict binary counterexample | A four-taxon binary level-1 network with one reticulation has softwired score **2** versus **3** for a displayed tree, but uniform weighted likelihood **1/64** versus **1/32** on two binary characters. The reversal persists for every positive repetition count. |
| Multiplicative obstruction | A fixed multiplier of the unshifted mutation count cannot preserve all component rankings under unequal weights: constant characters already give zero-score ties with unequal likelihoods. This does not rule out additive corrections or data-dependent multipliers. |
| Switching aggregation | If a tree has at most `M` switchings, then `L_switch ≤ L_tree ≤ M L_switch`. The factor is sharp for arbitrary finite quotients. Duplicate switching probabilities must be summed before a tree's profile is maximized. |
| Freely optimized weights | Allowing an independent full-simplex weight vector at each site recovers the unweighted optimum by point masses. A constrained inheritance model need not allow those choices. |

The source's uniform-weight observation is safe for tree comparisons within a fixed network. The counterexample concerns distributions normalized **separately in networks with different displayed-tree counts**. It does not assert failure when all compared choices have the same common weight.

## Literal network witness

Vertices are `(r,u,v,w,h,1,2,3,4)` with edges

`r→u, r→v, u→1, u→h, v→3, v→w, w→2, w→h, h→4`.

The only reticulation is `h`; the two incoming choices have probability `1/2`. Suppression gives `T0=((1,4),(2,3))` and `T1=(1,(3,(2,4)))`.

| Character on taxa 1,2,3,4 | T0 | T1 |
| --- | ---: | ---: |
| `(0,1,1,0)` | 1 | 2 |
| `(1,0,1,0)` | 2 | 1 |

The Lean draft includes the literal finite edge sets, binary degree checks, unique reticulation, rooted switching trees, explicit unary suppressions and injective label-preserving maps, a proof of rooted nonisomorphism, and parsimony minima over **all ancestral assignments**. The suppression-score check covers all 16 binary characters, not only the two used for the reversal.

## Paper and formal correspondence

The manuscript is [PDF draft](docs/paper.pdf) ([TeX source](docs/paper.tex)). Its numbered claims map as follows; all names below are in `WeightedSoftwired` and are restated in `WeightedSoftwiredChallenge`.

| Paper | Lean targets |
| --- | --- |
| Proposition 1: attained-profile transfer | `profile_transfer` |
| Theorem 2: support, exact rankings, sequence identity and optimal independent choices | `weighted_order`, `weighted_best_iff`, `weighted_best_exists`, `sequence_identity`, `sequence_selection_optimal`, `sequence_order` |
| Proposition 3: uniform correction and multiplier obstruction | `uniform_cost`, `uniform_sequence_cost`, `no_multiplicative_scaling` |
| Proposition 4: literal graph and strict reversal | `example_network_shape`, `example_switching_shape`, `example_reduced_shape`, `example_suppression`, `example_nonisomorphic`, `example_parsimony_reduction`, `example_score_table`, `example_reversal`, `example_reversal_all_lengths` |
| Theorem 5: probability pushforward and multiplicity bound | `treeWeight_total`, `aggregation_bound`, `constant_fibre_sharp` |
| Proposition 6: freely fitted full-simplex weights | `free_weights_collapse` |

The Challenge imports only Mathlib and copies `Defs.lean` literally. No source theorem, project module, or existing proof is imported by the Challenge. The Solution repeats its **23** headers exactly and proves them from the library. Intentional proof holes occur only in the independent Challenge. The graph's finite proofs use ordinary `decide`, not `native_decide`.

### Formal and scientific boundaries

The general mathematics is about a finite parsimony/profile table. `profile_transfer` explicitly states the per-tree upper-bound and attainment hypotheses required to obtain that table from a substitution model. The classical Tuffley–Steel theorem and the general embedding-to-network parameter lift are explained and cited in the manuscript; this package does not reprove them in Lean or add them as axioms. The graph counterexample itself is represented literally.

The objective is the source's maximum over trees. Mixture likelihood, a tree shared across all characters, correlated sites, a common substitution mechanism, ILS, and statistical consistency require other arguments. Weights are fixed during substitution optimization. Aggregation requires the likelihood factor to be constant on each switching fibre; the profiled NCM factors meet this condition, while embeddings with shared branch lengths need not do so before profiling. Quotient-bound sharpness is not a realization theorem for every network class.

The log transform and probability pushforward are standard. We claim a precise draft answer to the fixed-weight reading of the 2017 conjecture, together with the explicit normalization counterexample and extensions, not a new general log-likelihood principle. A targeted literature check found no explicit later resolution; independent publication-priority review remains appropriate.

## Executable checks and scorer

Run from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/review_source.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/score.py checks/example.json
```

Checks completed:

- **32** raw-switching/reduced-tree parsimony comparisons, covering both switchings and all 16 binary patterns.
- **32** independent N2 likelihood calculations, each maximizing over all **64** endpoint edge-parameter vectors. Likelihoods are computed by ancestral-state summation, without using the parsimony formula in that calculation.
- **162** exact rational weighted-ranking cases, **200** exact quotient-bound cases, and **20** repeated alignment examples.
- Exact copied definitions, all **23** library/Challenge/Solution headers, intended comparator targets, and absence of proof holes or custom axioms in the proved sources.

`checks/score.py` accepts exact rational site tables, aggregates repeated tree labels, retains all optimal ties, and rejects invalid normalization or inconsistent scores for a repeated tree. It expects the scores and displayed-tree map as input; it neither enumerates networks nor estimates weights. The reference implementation is independently checked Python, not extracted Lean code.

## Palomar package and future replay

Project path: `bryant2017.1-weighted-softwired/lean`.

- `palomar/WeightedSoftwired/Challenge.lean`: independent statements and canonical definitions.
- `palomar/WeightedSoftwired/Solution.lean`: matching proved draft statements.
- `palomar/WeightedSoftwired/comparator.json`: 23 targets; NanoDa enabled for future replay.
- `palomar/WeightedSoftwired/formalization.yaml`: v0.4 metadata, claim alignment and explicit verification boundary.
- `scripts/Audit.lean`: intended axiom audit, prepared but not executed.

The toolchain and dependency manifest match the reference package: Lean `v4.37.0-rc1`, Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. After checkout at a published commit, the optional `bash scripts/verify_lean.sh` inside `lean/` runs a full build, axiom audit and comparator. No output of that script is represented as already obtained. Palomar submission and acceptance are not claimed.

## Sources

- Bryant, Fischer, Linz and Semple (2017), *On the quirks of maximum parsimony and likelihood on phylogenetic networks*, [DOI](https://doi.org/10.1016/j.jtbi.2017.01.013); [author manuscript](https://www.math.canterbury.ac.nz/~c.semple/papers/BFLS17.pdf), Sections 4.1 and 5.
- Tuffley and Steel (1997), *Links between maximum likelihood and maximum parsimony under a simple model of site substitution*, [DOI](https://doi.org/10.1007/BF02459467): classical profiled tree likelihood.
- Lutteropp et al. (2022), *NetRAX: accurate and fast maximum likelihood phylogenetic network inference*, [DOI](https://doi.org/10.1093/bioinformatics/btac396), Section 2.1: displayed-tree probabilities, duplicate embeddings and alternative likelihood criteria.

The agents wrote the arguments, source, draft manuscript and checks. No source author was contacted, and no human mathematical endorsement is implied.
