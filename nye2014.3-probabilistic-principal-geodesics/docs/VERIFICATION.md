# Verification record

**Question:** `nye2014.3` — **Status:** Partial research draft.
**Source review:** 2026-11-30.
**Lean:** source-reviewed, **uncompiled**; the 31 exported target proof bodies have no development source admissions. This does **not** establish Lean elaboration, kernel verification, absence of nonstandard axioms at runtime, or Comparator/NanoDa success.

## Reproducible mathematical and numerical checks

Run `python3 checks/verify.py` from any working directory; all tests use a fixed PRNG seed. The script imports the independent SciPy quadrature/optimization implementation alongside the reference algorithm.

| Check | Cases | Reason |
|---|---:|---|
| Exact rational pointwise projection/energy identities | 3,000 | Independently constructs energies for random ray pairs, rates, signed offsets and radii |
| Full density normalization by independent numerical quadrature | 144 | Integrates every ray separately for 3–8 rays, four rates and six locations; checks to 1e-9 |
| Likelihood, derivative, Fisher information and scalar inverse comparison | 350 | Compares direct pointwise density sums to reduced likelihood; checks finite-difference derivatives and root recovery |
| Complete ray-pair global likelihood vs independent SciPy optimizers | 150 | Numerically optimizes every candidate pair over a broad interval and compares the global maxima |
| Product model rank selection vs exhaustive subset search | 335 | Checks every rank, sorted-gain objective and nestedness in 60 independent product datasets |
| Simulation consistency demonstrations | 3 sample sizes | 100, 1,000 and 5,000 observations from the actual specified generative sampler |

These checks support the paper but are **not** an exact proof of the Gaussian integral, identifiability, iid asymptotics, or algorithm correctness.

## Source correspondence

`python3 checks/package.py --check` independently checks literal source-to-Solution replay, identical Challenge theorem signatures, metadata synchronization, a fixed Lean/Mathlib pin and absence of explicit admissions/custom axioms in development proof sources. It does **not** elaborate the Lean files. The Challenge's target placeholders are intentional and do not count as solved proofs.

The paper includes full mathematical proofs of normalization, profile convexity, pairwise identifiability, strong consistency, asymptotic normality, deterministic stability and product rank sorting. The Lean layer formalizes the actual coordinate/moment algebra and carefully limited conditional implications; the measure-theoretic and calculus bridges remain separate as documented in `FORMAL_SCOPE.md`. No stronger mechanization should be inferred from the target count.

The rendered five-page PDF was inspected for page boundaries, equations, tables, and visible reference labels. The generated ZIP is deterministic and includes source checksums and a separate archive SHA-256. A successful ZIP integrity check and member-hash replay verifies transmission integrity, not mathematical truth.

## Pending actions

No `lake build`, Lean kernel axiom replay, Comparator/NanoDa, human mathematical peer review, independently checked literature-priority decision, or external Palomar submission was performed. Resolve any future elaboration errors before claiming kernel-verified results; add full spider-quotient and actual probability-measure instances before claiming a mechanized probability model.
