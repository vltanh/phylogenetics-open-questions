# Open quartet ambiguity for every fixed k ≥ 2

**Question:** `durden2019.3` (Durden–Sullivant, 2019).

**Result:** for **every fixed finite word length k ≥ 2**, the six expected
k-mer-distance images of quartet splits **12|34** and **14|23** overlap on a
nonempty open set. Both representations have all five branch lengths strictly
positive and finite, and positive population parameters. An open set of source
parameters is therefore topologically ambiguous. This answers the catalogue's
four-taxon generic-identifiability question for the source's non-ultrametric
parameterization with an unknown common population parameter.

The proof quantifies over arbitrary k. Finite checks of sample word lengths
are diagnostics, not the argument for the universal statement. The earlier
exact k=2 certificate and its independent proof chain remain in the package.

## Scope

The observation consists of six **expected** squared Euclidean distances
between k-mer count vectors. The population parameter is shared across pairs
within each representation but can differ between the competing topologies.
The theorem concerns one fixed k at a time; it does not give one parameter pair
that works for several k simultaneously. No ultrametric constraint, equality
of full sequence laws, or practical estimation guarantee is asserted.

The positive parameter domain is `(0,1)^4 × (0,1) × (0,∞)`, in coordinates
`(a1,a2,a3,a4,h,s)`, where `ai = exp(-4wi/3)`, `h = 1-exp(-4w0/3)`, and
`s = 8θ/3`. The exact source signal is

```text
F(k,s,x) = Σ(j=1..k) binomial(k,j) 3^j x^j / (1+j s).
```

For sequence length m ≥ k the expected distance is
`2(m-k+1) (4^k-1-F(k,s,x))/4^k`. Its fixed affine normalization is a
homeomorphism, so the open overlap holds for normalized expected distances
as well as for the signal. The coalescent expectation formula is credited
source input; its stochastic derivation is not reconstructed in Lean.

## Why the proof works uniformly

At population coordinate s=1, write `A = ∂xF` and `C = (∂sF)/x`. Both are
exact finite polynomials, and `A(x)>0` for x≥0. Their first two coefficients
give the removable ratio `w=C/A` the derivative

```text
w(0) = -1/2,     w'(0) = (k-1)/3 > 0.
```

Choose small pendant fidelities `ε,2ε,3ε,4ε`. The opposite-pair sums of w
then have leading linear coefficients 14,11,10 in ε². Their two successive
differences are positive for sufficiently small ε>0, for every k≥2.

Opposite-pair contrasts eliminate all four pendant columns of the Jacobian.
If the population column has quotient coordinates α,β, these inequalities are
`α>0` and `β-α>0`. They make both quartet Jacobians invertible. The inverse
resolving-edge coordinates of a common observation direction are exactly
`1` and `(β-α)/α`, both positive. The inverse function theorem supplies an
open overlap with positive resolving edges. Continuity then supplies an open
set of ambiguous source parameters.

## Deliverables

- [Manuscript](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Canonical all-k definitions](lean/QuartetKmer/AllKDefs.lean).
- [Exact finite-sum expansion](lean/QuartetKmer/AllKExpansion.lean).
- [Finite quotient geometry](lean/QuartetKmer/AllKGeometry.lean).
- [Actual strict derivatives](lean/QuartetKmer/AllKDerivatives.lean).
- [Small-fidelity bridge](lean/QuartetKmer/SmallFidelity.lean),
  [local inverse bridge](lean/QuartetKmer/LocalOverlap.lean), and
  [integrated all-k results](lean/QuartetKmer/AllKMain.lean).
- Independent k=2 [definitions](lean/QuartetKmer/Defs.lean),
  [certificates](lean/QuartetKmer/Certificates.lean),
  [derivatives](lean/QuartetKmer/Derivatives.lean), and
  [results](lean/QuartetKmer/Main.lean).
- [Symbolic all-k checks](checks/verify_all_k.py),
  [two-mer checks](checks/verify.py), and [verification record](checks/VERIFICATION.md).
- Palomar [Challenge](lean/palomar/QuartetKmer/Challenge.lean),
  [Solution](lean/palomar/QuartetKmer/Solution.lean),
  [comparator](lean/palomar/QuartetKmer/comparator.json), and
  [metadata](lean/palomar/QuartetKmer/formalization.yaml).

## Paper–Lean correspondence

| Manuscript | Main declarations in `QuartetKmer` |
|---|---|
| Theorem 1 | `all_k_open_overlap`, `all_k_open_parameter_ambiguity` |
| Lemma 2 | `exists_open_overlap_of_inward_direction` |
| Lemma 3 | `slopeX_pos`, `slopeX_zero`, `slopeS_zero`, `slopeX_hasDerivAt_zero`, `slopeS_hasDerivAt_zero`, `populationRatio_hasDerivAt` |
| Lemma 4 | `quotient12`, `quotient14`, `normal12_injective`, `normal14_injective`, `normal14_inward_coordinate`, `mer_inverse12_inward`, `mer_inverse14_inward` |
| Lemma 5 | `exists_fidelity_below_of_deriv_pos` |
| Corollary 6 | `mer_normalized_distance_eq_iff`, `all_k_distance_open_overlap`, `all_k_distance_collision` |
| Strict derivative bridge | `merChart12_hasStrictFDerivAt`, `merChart14_hasStrictFDerivAt` |
| Two-mer example | `inverse12_left/right`, `inverse14_left/right`, `inward12_certificate`, `inward14_certificate` |

There are **16 independent Palomar targets**. The Challenge imports only the
canonical theorem-free definition chain; its deliberate placeholders do not
occur in the proof library or Solution. The former all-k continuation route
is now closed; [development notes](docs/continuation.md) record the transition.

## Reproduce the completed checks

From this directory:

```bash
python checks/verify.py
python checks/verify_all_k.py
```

The project pins Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Future formal checks are:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

**Verification status:** independently source-reviewed, uncompiled Lean proof
draft. Exact algebra checks and Palomar v0.4 metadata validation have run.
Lean elaboration, kernel checking, the axiom audit, and the Palomar comparator
have not run. Source review corrected the inherited constant-derivative API
argument order while adding the all-k proof. No kernel or Palomar acceptance
is claimed; submission files are prepared for those checks.

## Attribution and remaining work

The model and question are from [Durden and Sullivant](https://doi.org/10.1007/s11538-018-0399-1),
with [arXiv source](https://arxiv.org/abs/1705.06993). The model-specific
uniform application is proposed as a new result; the inverse function theorem
and finite linear algebra are standard. Targeted primary-source searches
found no direct later resolution, but publication priority and independent
human review remain outstanding. Prepared with GPT-6 Astra Pro/OpenAI Codex.

Quantitative overlap sizes, ultrametric restrictions, and additional
observations restoring identifiability remain outside this package.
