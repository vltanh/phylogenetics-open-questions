# STRIDE consistency with lossless histories and sufficiently small positive loss

**Question:** `qr-star.5`. **Status:** partial resolution: the STRIDE maximum-parsimony root is strongly consistent in an explicit nonempty region of a standard, branch-dependent gene duplication–loss model. Arbitrary loss rates, DISCO+QR and STRIDE's separate probability assignments remain open here.

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) prove two structural results and a quantitative statistical consequence:

1. On every lossless duplication/speciation genealogy, STRIDE's common-minimum-block detector can only report a true species clade. The proof follows literal gene-tree duplications and speciations and tracks the parent-directed component as a complement or the entire taxon set.
2. For any collection of true-clade calls, the correct root is the unique minimum-conflict edge **exactly when every nonsingleton root-child clade has been detected**. The necessity proof constructs a competing, genuine species-tree edge when a required root-child call is absent. A single isolated duplication on that edge passes STRIDE's actual occupancy and topology tests.
3. The result survives positive losses. Let `n` be the number of species, `H` the maximum root-to-tip duration, `L` total species-tree duration, `Λ` an upper bound on the edge-specific duplication rates, and `b > 0` the least duplication-rate × duration among nonsingleton root-child edges. Put

   `C = 12n`, `Q = n²(2 exp(2ΛH) − exp(ΛH))`,

   `δ = b exp(−2(Λ + ρ)L) − CρHQ`.

   If every loss rate is at most `ρ` and `δ > 0`, independent families yield the correct unique MP root eventually almost surely. A concrete positive sufficient radius is

   `ρ ≤ min(Λ, b exp(−4ΛL)/(2CHQ))`.

   With `M ≥ 1` families, the wrong-root-or-tie probability is at most

   `min(1, (2n−4) C²Q/(Mδ²))`.

The species topology is given and correct. Gene trees are observed without error; there is no ILS or transfer. Only nonsingleton root-child edges require positive birth exposure; other edges may have zero birth rate. The constants are deliberately conservative and are not empirical performance predictions.

## Why the loss argument is substantive

The number of duplication calls per family is unbounded. Bounding only the probability of a loss would not control expected scores. The proof couples a family to its full lossless genealogy with `N` tips, bounds all calls by `CN`, and weights the loss event by this count:

`E[CN 1{some dominating loss mark}] ≤ CρH E[N²] ≤ CρHQ`.

The second moment bound holds despite dependence between species. A genuine isolated-duplication event supplies the positive score margin. This proves consistency of the returned MP topology; it does not prove calibration or posterior consistency of STRIDE's probability model.

## Lean and Palomar status

The pinned Lean project follows `fischer2025-perfect.3-fixing-taxon-extremum`, using Lean/Mathlib `v4.37.0-rc1`. Its sixteen targets have independent [Challenge](lean/palomar/StrideConsistency/Challenge.lean) and [Solution](lean/palomar/StrideConsistency/Solution.lean) interfaces, a Comparator configuration, official v0.4 metadata, and an axiom-audit script.

**These are source-reviewed, uncompiled proof drafts.** No Lean elaboration, kernel verification, Comparator, NanoDa run, or external Palomar submission is claimed. Canonical definitions and theorem headers are synchronized, and proof sources contain no admissions or custom axioms. The Challenge's sixteen holes are intentional.

The formal source includes the actual recursive lossless genealogy induction, local witness, exact edge-certificate equivalence, candidate-count and duration bounds, integrals for the loss budget, signed score gap, explicit radius, Chebyshev/union bounds, and a call to Mathlib's strong law for actual score differences. See [PROOF_MAP.md](PROOF_MAP.md).

**Formal boundary:** continuous-time GDL is not instantiated as a Lean probability space. Its Poisson-marking, Yule marginal and path no-event identities, and the correspondence of STRIDE source to the stated local tests, are explicitly described mathematical inputs. The paper derives their consequences; the Lean analytic theorems expose their hypotheses rather than hiding them in a purported end-to-end verification.

## Verification

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package.py --check
```

An optional upstream replay uses an existing unmodified checkout:

```sh
python checks/verify.py --upstream /absolute/path/to/STRIDE
```

Inspected upstream commit: `4bc570b3a1efffe96215eab185ef89b4271c375c`. No upstream source is redistributed. The checker is an independent graph implementation plus an original adapter.

Passed checks: 2,748 literal lossless histories, 52,112 support subsets, 33 isolated root-child witnesses, and 377 original-detector output comparisons. A positive-loss numerical example verifies that the explicit sufficient region is nonempty. These checks supplement the uniform proofs.

Future compilation and submission checks, not executed in this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StrideConsistency/comparator.json
```

The submission package is [submission.zip](submission.zip); [PALOMAR.md](PALOMAR.md) records the exact contents and review boundary.

## Prior work and scope

The source question is QR-STAR §6 ([2023](https://doi.org/10.1089/cmb.2023.0185)); the detector and objective are from Emms–Kelly ([2017](https://doi.org/10.1093/molbev/msx259)). This package does not replace those algorithms. [RESEARCH.md](RESEARCH.md) records the selection, prior-work search and stopped extensions.

Full arbitrary-rate GDL consistency, GDL+ILS, uncertain input topology, gene-tree error, STRIDE posterior calibration and DISCO+QR remain open in this package. The structural and positive-loss statements are new research drafts awaiting specialist review.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the mathematical draft, Lean sources, independent checks and packaging. No person has checked the proof line by line. Apache-2.0; see [LICENSE](LICENSE).
