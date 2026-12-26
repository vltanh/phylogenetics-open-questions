# Two coalescent lengths from three collapsed-tree counts

**Catalogue question: `rosenberg2002.2` (2002). Overall status: Partial. Scoped results: Claimed.**

For the known species tree `((A,B),C)`, sample two copies from A, one from B, and any positive number `q` from C. At each locus retain only the species pair involved in the **chronologically first interspecific coalescence**. These three outcome probabilities globally identify both finite coalescent lengths `T3` and `T2`.

For the minimum case `q=1`, with `x = exp(-T3)` and `y = exp(-T2)`, define

```text
U = 8 pBC - 2 pAC = y(2-x)
V = 6(pAC-pBC)    = x y³.
```

The full feasible region is `U>0`, `V>0`, `V≤U³`, `U+V≤2`. There is exactly one root of

```text
2y³ - Uy² - V = 0
```

in `(U/2,min(U,1)]`; then `x=2-U/y`. Positive lengths correspond exactly to strict inequalities in the last two feasible-region constraints.

The [paper](docs/paper.pdf) contains the finite coalescent derivation, complete proofs, an exact inverse, the minimum sampling classification, certified bisection, and a uniform inverse for every outgroup sample size.

## What is established

| Result | Scope |
|---|---|
| Global identifiability, exact image and cubic inverse | All finite nonnegative lengths for `(2,1,1)` and `(1,2,1)` sampling |
| Infinite identifying family | Every `(2,1,q)` and `(1,2,q)`, for arbitrary positive integer `q`; complete global proof |
| Uniform algebraic inverse | Exact image/root certificate of degree at most 11, independent of `q`; exact Sturm inversion includes zero-length boundaries |
| Minimum design classification | All positive allocations with at most four sampled copies; the extra copy must come from a sister species |
| Complete outgroup fibres | For `(1,1,2)`, every interior point lies on an open interval of indistinguishable parameter points |
| Nonsingular Jacobian | Every finite positive parameter pair in the minimum four-copy identifying designs |
| Certified inverse algorithm | Exact rational feasibility, bisection and parameter intervals; explicit infeasible return |

The original question remains **Partial** because we have not classified the original three collapsed counts for every prescribed allocation `(r,s,q)` beyond the solved infinite families.

## Arbitrary outgroup size

Put `a=(q−1)/(q+1)`, `b=(q−1)(q−2)/((q+1)(q+2))`, and `z=xy`. The law depends on `q` only through `a,b`:

```text
F(z) = 1/3 + az/6
H(z) = 1/6 + 3az/20 + bz³/60
G(z) = 1/18 + az/30 − bz³/180
D = pAC − pBC = zy²H(z)
pBC = (y−z/2)F(z) + zy²G(z).
```

At fixed `D>0`, `pBC` decreases strictly with `z`; this gives a global inverse. Define `N(z)=H(z)pBC+zH(z)F(z)/2−DG(z)`. The unique physical root of `zN(z)²−DH(z)F(z)²=0` satisfies `N(z)>0`, `D≤zH(z)`, and `z³H(z)≤D`. Recover `y=N/(HF)` and `x=z/y`. The polynomial degree is at most 11 regardless of how many C copies were sampled. This uses the original full-sample collapsed counts, without downsampling.

## Observation and inference boundaries

Rosenberg's collapsed category requires the ordering of interspecific coalescences. Arbitrary unranked gene-tree topologies do not always supply this ordering. The result assumes these categories are known without error and does not establish sequence-based inference with estimated rankings.

For feasible empirical proportions, the inverse is the unique parameter point matching that law. Outside the image, the implementation returns `outside_model_image`; it does not claim a constrained maximum-likelihood fit or interpret infeasibility alone as a statistical model rejection. Printed logarithmic times are approximate; the rational survival-factor intervals are certified.

## Reproduce

```sh
python checks/verify.py
python checks/verify_many.py
python checks/infer.py 211 40 37 --bits 64
python checks/infer_many.py 20 20 50 30 --bits 48
python lean/scripts/sync_targets.py --check
python checks/package.py --check
```

The example has `x=y=1/2`, hence `T3=T2=log(2)`. Use `--duplicated-sister B` when B supplies the extra copy.

The independent labelled-block CTMC checker passes 144 complete-law comparisons, 36 exact inversions, 108 residual certificates, 25 outgroup fibre points, one exact ambiguity witness and four infeasibility checks. The separate arbitrary-outgroup oracle passes 320 complete-law checks through `q=20` and eight labelled cross-checks. The general inverter passes 80 rational/boundary cases, 12 algebraic-root cases, 18 infeasible inputs and two isolation regressions, including `q=1,000,000`. All probability and root decisions use exact rational arithmetic, not simulation.

## Lean and Palomar

The [Lean library](lean/CollapsedClock/Main.lean) follows the paper's arguments. The finite model explicitly records terminal survival, the internal transient states, all root pair races and early absorption. It proves kernel differential equations, semigroup composition and the complete law, followed by the inverse and design classification. The arbitrary-outgroup module verifies root races, pure-death eigenfunctions and backward equations before deriving the full law, positive secant certificates, global identification and the degree-11 image/inversion certificate.

**The Lean sources are source-reviewed, uncompiled proof drafts.** There are no admitted proofs or custom axioms in the library or Solution. The independent [Challenge](lean/palomar/CollapsedClock/Challenge.lean) imports only theorem-free canonical definitions; its deliberate target holes are separate. The [Solution](lean/palomar/CollapsedClock/Solution.lean) repeats exactly the same theorem statements. The pinned project follows `fischer2025-perfect.3-fixing-taxon-extremum`.

The package includes all proof targets, Comparator configuration, v0.4 metadata, pinned dependencies, an executable source/statement check, a future axiom audit, a deterministic [submission archive](submission.zip), and file hashes. No elaboration, compilation, kernel check, executed axiom audit, Comparator, NanoDa, external submission or acceptance is claimed. [VERIFICATION.md](VERIFICATION.md) states the exact checks and boundaries.

Future formal checks, not run here:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CollapsedClock/comparator.json
```

The process interpretation uses the standard exponential-race definition of the coalescent. A general stochastic-process construction, statistical estimation of genealogical rankings, the usual multinomial maximization fact, and formal refinement of the Python implementation are outside this proof library.

## Prior work

The [research audit](RESEARCH.md) records searches of 308 repository branches, the PR inventory, the source paper and later literature. The finite probability calculation is an explicit small case of Rosenberg's published framework. Allman, Degnan and Rhodes (2011) provide identifiability from a different, richer distribution of gene-tree topologies. Those results are credited; they are not presented as new. No prior compressed-law inverse matching the scoped result was located in the documented search.

## Layout

- `docs/`: manuscript and TeX source.
- `lean/CollapsedClock/`: theorem-free definitions and proof modules.
- `lean/palomar/CollapsedClock/`: independent Challenge, Solution, Comparator and metadata.
- `lean/scripts/`: exact target synchronization and future axiom audit.
- `checks/`: practical cubic and arbitrary-outgroup inverses, independent labelled and count-state coalescent oracles, package builder and recorded check totals.

The-Anh Vu-Le directed the work. OpenAI Codex developed the mathematics, code and manuscript; a second agent reviewed the mathematical statements and source. No independent human review or original-author endorsement is claimed. License: Apache-2.0.
