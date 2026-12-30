# Verification record

**Question:** `nye2014.3` — **Status:** Partial research draft.
**Source review:** 2026-11-30.
The pinned Lake build and axiom audit passed for all 31 analytic targets in both the library and the standalone Solution. Comparator passed with Lean's default kernel. The local run used a copy of the shipped configuration with NanoDa disabled because its executable was unavailable.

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

The exact rational tests and floating-point checks were rerun. The arguments for normalization, identifiability and iid asymptotics are in the manuscript.

## Source correspondence

`python3 checks/package.py --check` independently checks literal source-to-Solution replay, identical Challenge theorem signatures, metadata synchronization, a fixed Lean/Mathlib pin and absence of explicit admissions/custom axioms in development proof sources. The Challenge contains 31 intentional theorem placeholders.

The paper includes full mathematical proofs of normalization, profile convexity, pairwise identifiability, strong consistency, asymptotic normality, deterministic stability and product rank sorting. The Lean layer formalizes the actual coordinate/moment algebra and carefully limited conditional implications; the measure-theoretic and calculus bridges remain separate as documented in `FORMAL_SCOPE.md`.

The rendered PDF was inspected for page boundaries, equations, tables, and visible reference labels. The generated ZIP is deterministic and includes source checksums and a separate archive SHA-256. The ZIP passed integrity and member-hash checks.

The full spider quotient and probability-measure model remain outside Lean. The manuscript details the current formal boundary in `FORMAL_SCOPE.md`.
