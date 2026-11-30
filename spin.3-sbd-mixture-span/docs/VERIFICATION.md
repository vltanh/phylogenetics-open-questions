# Verification record

Status: **Partial research result; independently source-reviewed, uncompiled Lean draft.**

## Mathematical review

The reviewed proof uses the model's actual latent-root summation, not a surrogate tensor family. Each positive stationary witness is constructed explicitly. The leaf perturbations have zero coordinate sums, the root perturbation has zero π-mean, and the chosen radius is at most half the smallest stationary weight. These facts establish stochasticity, stationarity and strict entry positivity before any span argument.

The alternating product identity is proved without model assumptions. It cancels all proper subsets of the chosen interaction coordinates. A centered indicator of any state with probability below `1/2` has nonzero moments in every order at least two. This generates all higher centered coordinate products. The separate finite-product expansion reconstructs every tensor; the model's linear marginal conditions remove precisely the singleton terms. These two steps establish an unconditional completeness theorem.

The binary uniform exception was reviewed separately: its kernels are globally complement-symmetric, odd centered interactions vanish, and even interactions are generated. For varying composition, explicitly tilted positive compositions span all constant-pattern diagonal tensors; subtracting the diagonal tensor of a common marginal leaves a tensor with zero mass and zero singleton marginals. The fixed-composition theorem then applies.

The parent researcher independently derived the perturbation argument. A separate agent reviewed the mathematical and Lean-source argument, including `FiniteTensor.lean`, `Variable.lean` and `Binary.lean`. One source-robustness improvement was applied: the even-exponent rewrite in the binary moment proof now precedes numerical simplification. No mathematical counterexample was found. This is agent review within one research session, not independent human peer review.

## Source review and paper correspondence

The pinned Mathlib source at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` was inspected for the finite sum/product, parity, span-witness and order APIs used in the proofs. Reviewed APIs include `Fintype.prod_sum`, `Fintype.prod_add`, `Finset.prod_sub`, complement/product partition identities, `Submodule.mem_span_iff_exists_finset_subset`, `Function.Bijective.sum_comp`, `Even.neg_pow`, and `Fintype.one_lt_card`.

The 20 Palomar target signatures are copied from the canonical theorem declarations. Their actual model definitions are duplicated verbatim in an independent Challenge importing only Mathlib. The Solution imports the substantive proof modules and proves the same targets. `sync_palomar.py --check` checks both definitions and statement headers by exact source comparison. It does not infer mathematical equivalence from different statements.

The paper has six numbered results: three theorems and three lemmas. All parts have corresponding Challenge targets, as listed in the README and metadata. Its affine hull is the finite signed-mixture predicate in Lean. The formal core contains no general dimension formula, arbitrary-tree theorem, invertible-kernel assertion, convex-hull theorem or statistical calibration claim.

Source scanning found zero admissions or custom axioms in implementation and Solution files. The 20 `sorry` tokens in the Challenge are intentional theorem holes. The formalization metadata passes the archived official v0.4 schema. Its status explicitly distinguishes source review from compilation and kernel checking.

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

## PDF and archive checks

The LaTeX manuscript compiles to five pages. All pages were rendered and visually reviewed; equations, references, theorem text and page boundaries are legible with no overfull boxes. One benign underfull bibliography line remains. The final date is November 29, 2026. The archive is deterministic, includes the complete source/PDF/checks/metadata package, and is accompanied by source and archive SHA-256 manifests. Archive integrity checks compare the source bytes, embedded manifest and archive contents.

## Not executed

Lean elaboration or compilation; Lean kernel replay; axiom extraction through `#print axioms`; Palomar Comparator; NanoDa; external Palomar upload or acceptance; independent human/expert review. The expected permitted standard axiom set is recorded, but it has not been extracted from an elaborated environment. Finite checks and source inspection are not substitutes for these steps.
