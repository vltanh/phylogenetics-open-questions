# Claimed: branching number does not extend Mossel's below-Kesten–Stigum theorems

Question [`mossel2001.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv)
asks whether Theorems 1 and 2 of Mossel (2001) extend from regular trees to general
trees with branching number replacing the number of children. Remark 13 of the
original paper anticipates a negative answer.

This directory gives an explicit counterexample. **One fixed, spherically symmetric
tree has branching number 2 and out-degrees in `{1,16}`, yet every finite-state
channel `M = λI + (1−λ)1π` with full-support stationary vector `π` and
`0 ≤ λ ≤ 3/5` is nonreconstructible on it.** At `λ = 3/5`, Mossel's theorems give
reconstruction on the regular binary tree for sufficiently asymmetric binary
channels and for sufficiently large symmetric alphabets. Thus both proposed
extensions fail, even with parameter cutoffs allowed to depend on the whole tree.

The mathematical result is **Claimed**, pending external review. The Lean files
are a source-reviewed draft with proof bodies and no library/Solution holes;
**Lean has not been compiled**, and neither the kernel axiom audit nor Palomar's
comparator has been run. Do not describe these files as kernel verified.

## The construction and proof

Stage `j` has `16^j` levels of 16-fold branching followed by `3·16^j` unary
levels. If `S_j = Σ_{i=0}^j 16^i`, the stage ends at depth `4S_j` with
`16^S_j = 2^(4S_j)` vertices. Every intermediate level has at least `2^depth`
vertices. Equal flow and the endpoint cutsets therefore certify branching
number 2. The maximum undirected degree is 17.

For `N` independent terminal paths of length `ell`, the joint distribution of
their heads may have arbitrary correlations. If `O(w)` is the terminal law
with head law `w`, the finite-channel theorem proves

```
TV(O(u), O(v))² ≤ 4 N Cπ λ^(2 ell),     Cπ = Σ_x 1/π(x).
```

This bound follows from explicit finite sums: reset channels form a semigroup;
their squared Hellinger distance from stationarity is quadratic in their
retained signal; Hellinger distance tensorizes; mixtures preserve the resulting
squared L1 bound. No entropy contraction or statistical envelope is assumed.

At the stage ends the information budget is
`B_j = 16^S_j (3/5)^(6·16^j)`. It satisfies
`B_(j+1) = B_j R^(16^j)`, where
`R = 16^16 (3/5)^90 < 1` is an exact rational inequality.
Consequently `B_j ≤ B_0 R^j → 0`. Root-conditioned endpoint laws become
indistinguishable, and total-variation contraction extends this to all depths.

## Files

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) | Self-contained research draft and source |
| [lean/BurstPipes/Defs.lean](lean/BurstPipes/Defs.lean) | Explicit finite probability laws, channels, observations and stage counts |
| [lean/BurstPipes/Finite.lean](lean/BurstPipes/Finite.lean) | Finite Hellinger, mixture and stochastic-processing inequalities |
| [lean/BurstPipes/Channels.lean](lean/BurstPipes/Channels.lean) | Reset semigroup and arbitrary-head terminal-path bound |
| [lean/BurstPipes/Geometry.lean](lean/BurstPipes/Geometry.lean) | Growth certificates and exact geometric decay |
| [lean/BurstPipes/Main.lean](lean/BurstPipes/Main.lean) | Stage bound and vanishing for every `0 ≤ λ ≤ 3/5` |
| [lean/palomar/BurstPipes](lean/palomar/BurstPipes) | Independent Challenge, Solution, comparator and metadata |
| [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) | Exact rational checks and source-package checks |
| [RESEARCH.md](RESEARCH.md), [VERIFICATION.md](VERIFICATION.md) | Novelty search and precise verification record |
| [STATUS.md](STATUS.md), [SUBMISSION.md](SUBMISSION.md) | Claim scope and submission instructions |
| [submission/palomar-package.zip](submission/palomar-package.zip) | Self-contained submission archive, with checksums and contents manifest alongside |

## Paper and Lean correspondence

The probability theorems use the same finite definitions and hypotheses in the
manuscript and Lean. `pipeObservation` is the actual mixture of product path
kernels, with `chain` defined by repeated transitions. It is not an abstract
variable constrained by an information bound.

| Paper result | Lean declarations |
| --- | --- |
| Lemma 2.1 | `l1_sq_le_four_hsq`, `hsq_tensor_le`, `l1_sq_mix_le`, `tv_kernel_le` |
| Lemma 2.2 | `reset_comp`, `chain_eq_reset`, `reset_chi_identity`, `reset_hsq_le` |
| Lemma 2.3 | `pipe_observation_l1_sq` |
| Theorem 2.4 | `pipe_observations_tv_sq` |
| Lemma 3.1, level-count assertions | `phase_level_bound`, `endpoint_level_identity`, `endDepth_unbounded` |
| Lemma 3.2 | `budget_step`, `budget_geometric`, `budget_tendsto_zero` |
| Theorem 3.3 | `stage_tv_bound`, `stage_tv_tendsto_zero` |

The graph is represented formally by its stage and level counts. Interpreting
their unit flow and endpoint cutsets as branching number, and applying Mossel's
published positive reconstruction theorems on regular trees, are stated
background applications outside the finite-law formal interface. No new axioms
encode these applications. The manuscript discloses this boundary explicitly.

## Scope and prior work

The tree is fixed independently of the finite alphabet and of the positive
stationary masses. The constant `Cπ` may grow when masses become small; it
remains finite for every fixed channel, which is sufficient for nonreconstruction.
Unary vertices are essential to this construction. No claim is made under a
minimum out-degree of two, or about species-tree topology sample complexity.

Mossel's regular-tree reconstruction theorems and his prediction of failure on
general trees are prior work, not contributions of this draft:
[original paper](https://doi.org/10.1214/aoap/998926994),
[author manuscript](https://www.stat.berkeley.edu/~mossel/publications/second.pdf).
[RESEARCH.md](RESEARCH.md) records the repository and literature search,
including related general-tree and robust-reconstruction results. No prior
answer of this strength was located; this is not a guarantee of priority.

## Verification and submission

Run the completed exact checks with:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/validate_metadata.py  # requires PyYAML and jsonschema
python3 checks/package.py
```

The first reports 32 reset-row checks, 1,112 pipe-law pair checks, exact
arithmetic for the stage certificates and decay ratio, six matching
Challenge/Solution signatures, and no library/Solution proof holes.

The following are **future verification commands**, not commands already run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BurstPipes/comparator.json
```

Toolchain, Mathlib and comparator dependency pins follow the requested
`fischer2025-perfect.3-fixing-taxon-extremum` reference layout. Palomar's
intentional Challenge stubs are the only six `sorry` occurrences; the Solution
imports only the proof library. [SUBMISSION.md](SUBMISSION.md) gives the project
path and precise unrun gates. No external submission has been made.

## Credits and license

The user directed question selection and preparation. OpenAI Codex generated
the proof, manuscript, source draft and checks; the review record identifies
the checks actually performed. No author endorsement or human review is
implied. Apache-2.0, under the repository license.
