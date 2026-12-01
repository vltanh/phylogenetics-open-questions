# Verification record

Status: **Partial research result; independently source-reviewed, uncompiled Lean draft.**

## Mathematical review

The reviewed proof uses the model's actual latent-root summation, not a surrogate tensor family. Each positive stationary witness is constructed explicitly. The leaf perturbations have zero coordinate sums, the root perturbation has zero π-mean, and the chosen radius is at most half the smallest stationary weight. These facts establish stochasticity, stationarity and strict entry positivity before any span argument.

The alternating product identity is proved without model assumptions. It cancels all proper subsets of the chosen interaction coordinates. A centered indicator of any state with probability below `1/2` has nonzero moments in every order at least two. This generates all higher centered coordinate products. The separate finite-product expansion reconstructs every tensor; the model's linear marginal conditions remove precisely the singleton terms. These two steps establish an unconditional completeness theorem.

The binary uniform exception was reviewed separately: its kernels are globally complement-symmetric, odd centered interactions vanish, and even interactions are generated. For varying composition, explicitly tilted positive compositions span all constant-pattern diagonal tensors; subtracting the diagonal tensor of a common marginal leaves a tensor with zero mass and zero singleton marginals. The fixed-composition theorem then applies.

The parent researcher independently derived the perturbation argument. A separate agent reviewed the mathematical and Lean-source argument, including `FiniteTensor.lean`, `Variable.lean` and `Binary.lean`. One source-robustness improvement was applied: the even-exponent rewrite in the binary moment proof now precedes numerical simplification. No mathematical counterexample was found. This is agent review within one research session, not independent human peer review.

## Source review and paper correspondence

The pinned Mathlib source at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` was inspected for the finite sum/product, parity, span-witness and order APIs used in the proofs. Reviewed APIs include `Fintype.prod_sum`, `Fintype.prod_add`, `Finset.prod_sub`, complement/product partition identities, `Submodule.mem_span_iff_exists_finset_subset`, `Function.Bijective.sum_comp`, `Even.neg_pow`, and `Fintype.one_lt_card`.

The two independent Palomar suites contain **43 targets: 25 SBD and 18 ATR**. Definitions and statement headers are copied exactly from canonical source. Each Challenge imports only Mathlib; the ATR Challenge includes the recursive finite rooted tree, actual latent-state likelihood, positive commuting reversible kernels and explicit nonsingular model set. The Solutions import the substantive proofs. Both synchronization scripts compare source bytes; neither executes Lean.

The paper has twelve numbered results: the original SBD statements, full ATR fixed/variable-composition characterizations, explicit cubic basis and genuine tree generators, and nonsingular-domain bridges for both models. The headline theorems instantiate every witness. No desired span, generic basis existence or marginal/path formula is assumed as part of the model. The signed-affine predicates use finite real coefficients summing to one. General dimension formulas, convex hull equality and statistical calibration are not formal claims.

All substantive sources and Solution files have zero admissions or custom axioms. The 43 Challenge holes are intentional. Both metadata files pass the archived official v0.4 schema. Status fields explicitly distinguish source review from compilation and kernel replay.

The independent ATR review in `ATR_REVIEW.md` covers the explicit basis, tensor assembly, actual-tree upper constraints, span assembly, varying compositions and both nonsingular bridges. The comb/mode construction and root-to-leaf marginal derivations were reviewed against pinned Mathlib APIs. A controlled finite-sum expansion replaced an elaboration-sensitive rewrite in the pruning proof. No mathematical counterexample was found. This remains agent review, not independent human review.

## Independent exact checks

`verify_stars.py` builds and evaluates raw positive stationary star kernels with integer/rational arithmetic. It checks row sums, stationarity, positivity, normalization and singleton marginals. It does not create distributions from the desired span formula. It then computes modular ranks over the prime `1,000,000,007`; these certify lower bounds on rational ranks. Matching elementary linear-constraint bounds give exact ranks for the checked instances.

| Composition weights | Leaves | Actual stars | Linear rank | Affine dimension |
|---|---:|---:|---:|---:|
| `(1,1)` fixed | 5 | 32 | 16 | 15 |
| `(1,2)` fixed | 5 | 32 | 27 | 26 |
| `(1,1,1)` fixed | 3 | 27 | 21 | 20 |
| `(1,1,2)` fixed | 3 | 27 | 21 | 20 |
| `(1,1,1,1)` fixed | 3 | 64 | 55 | 54 |
| `(1,2,3,4)` fixed | 3 | 64 | 55 | 54 |
| Two states, varying composition | 4 | 32 | 13 | 12 |
| Three states, varying composition | 3 | 81 | 23 | 22 |
| Four states, varying composition | 3 | 256 | 58 | 57 |

Total: **615 distributions across nine cases, all checks passed**. These are computed examples, not additional all-order dimension theorems.

`verify_identities.py` independently evaluates both sides of **1,456 exact finite-difference coefficient identities**, including positive witness checks, rare-state moments and uniform binary odd/even moments. A binary regression example has uniform singleton marginals but lacks global-complement symmetry; the residual evaluator correctly rejects it. All checks passed. The CLI example in `checks/example.json` produces zero complete fixed-composition residuals. Results are stored in `checks/results/`.

## Exact ATR and nonsingular-domain checks

- `verify_atr_basis.py`: **183 rational unit-weight compositions** with three through eight states, verifying **34,573 exact identities and signs**. Square roots are rational by construction; no floating-point tolerances are used.
- `verify_atr_trees.py`: the likelihood engine enumerates complete vertex-state assignments and does not use the pruning or cubic-product formula. It checks **122 actual tree likelihoods**, **273,832 latent assignments**, **3,007 tensor-coordinate identities**, **98 positive commuting kernel families**, **four complete edge finite-difference reconstructions**, and **three exact reconstructions from positive nonsingular ATR laws**.
- `atr_tree_upper.py`: **2,021 rational assertions** on six shapes and 4,890 latent assignments per ordinary/signed root family. It checks mass, pruning, path marginals, pair symmetry and kernel properties. A positive individually reversible but noncommuting control violates pair symmetry, checking that the commutation assumption has real content.
- `verify_sbd_nonsingular.py`: **6,294 exact assertions**, reconstructing **85 actual SBD star laws from 255 positive nonsingular laws**, including nonreversible kernels and **nine singular interpolation values that must be excluded**. Explicit Lagrange interpolation differs from the Lean annihilator proof and provides an independent check.
- `verify_atr_residuals.py`: equal-marginal cyclic pair data passes SBD and fails ATR; fixed versus varying composition is distinguished; the binary ATR case is explicitly rejected as outside the theorem; a one-taxon ATR case is handled correctly. The original binary SBD regression still passes.

Reports are included next to the corresponding checkers. They supplement, rather than replace, the symbolic proofs and source review.

## PDF and archive checks

The joint LaTeX manuscript compiles to nine pages. All pages were rendered for visual review; equations, references, theorem text and page boundaries were inspected. There are no overfull boxes; one benign underfull bibliography line remains. The date is November 29, 2026. The deterministic archive contains the complete paper, canonical sources, two Palomar suites, literature/review records and exact checks. Source and archive SHA-256 manifests are verified against the packaged bytes.

## Research-note boundary

`COVARION_RESEARCH.md` gives an ordinary mathematical transfer argument from the ATR theorem to specified stationary homogeneous GTR/covarion families, with primary model definitions and qualifications. The required matrix-exponential and limiting-model formal bridges are still open. That note is not a numbered paper result or Palomar target. The final ATR citation-chain search is recorded in `ATR_LITERATURE_ADDENDUM.md`, including known results and limits of accessible early full texts.

## Not executed

Lean elaboration or compilation; Lean kernel replay; `#print axioms`; Palomar Comparator; NanoDa; external Palomar upload or acceptance; independent human/expert review. The permitted standard axiom set is recorded, but dependencies have not been extracted from an elaborated environment. Exact checks and source inspection do not substitute for these steps.
