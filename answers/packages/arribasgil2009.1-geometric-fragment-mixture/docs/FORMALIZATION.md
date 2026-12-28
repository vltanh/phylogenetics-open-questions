# Verification and Lean scope

Run `python -B checks/verify.py` from the package root and compare its output with [results.json](../checks/results.json). The checks include exact forward and posterior comparisons, zero-time and zero-birth boundary laws, an empty prefix, zero continuation, the complete-gap confounding example, exact two-node moment arithmetic and a stationary GEM run.

| Manuscript result | Lean coverage |
| --- | --- |
| Fragment lift | TKF92 row nonnegativity and normalization, and stationary occupation of the lifted column states |
| Exact finite calculations | Dense and compressed forward likelihood equality, and aggregated posterior boundary count |
| Generalized EM | Finite monotonicity on the positive complete-data support |
| Finite observation window | One-node beta quadrature and the two-node example for Beta(1,2), fresh-weight normalization, and matched censoring factors on fixed runs |
| Complete geometric gaps | Reduction to a single combined continuation |

The general Gauss quadrature existence theorem, the continuous tail, the bound on arithmetic work, the backward statistics beyond the boundary aggregate, and the full sum over all latent paths are manuscript results. [Verified declarations](../lean/FragmentMixture/Main.lean) · [Manuscript](paper.pdf)

From `submission/`, run `sha256sum -c SHA256SUMS` before extracting [the archive](../submission/palomar-submission.tar.gz). The archive factors in its root directory name. Run `python -B checks/package_submission.py` from the extracted project to regenerate it.

From the extracted `lean/` directory, run `lake build` and `lake env lean -DwarningAsError=true scripts/Audit.lean`. The package pins Lean `leanprover/lean4:v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Comparator](../lean/palomar/FragmentMixture/comparator.json) · [Palomar metadata](../lean/palomar/FragmentMixture/formalization.yaml)
