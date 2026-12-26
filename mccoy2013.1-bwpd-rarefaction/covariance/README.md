# Exact covariance under phylogenetic rarefaction

Follow-up to **`mccoy2013.1`**, extending the existing expectation result in [PR #7](https://github.com/vltanh/phylogenetics-open-questions/pull/7) to **exact variance and cross-covariance**. This is one standalone extension inside the existing question directory, so it can merge alongside the prior work.

## Result

For arbitrary finite populations, arbitrary real-valued edge count responses, and any finite laminar cut family, the full covariance is a sum of exact nested/disjoint two-cut hypergeometric transforms. This covers BWPD at every real exponent, with the explicit occupied-edge convention at exponent zero. Choosing descendant sides of edges in a rooted reference tree gives the required laminar family.

For disjoint counted sides of sizes `a,b`, the mixed moment is

`sum_{k=0}^m sum_{j=0}^{m-k} C(a,k) C(b,j) C(N-a-b,m-k-j) f(k) g(j) / C(N,m)`.

For an inner side of size `b` contained in an outer side of size `a`, it is

`sum_{k=0}^m sum_{j=0}^k C(b,j) C(a-b,k-j) C(N-a,m-k) f(k) g(j) / C(N,m)`.

Subtract the product of the two edge means, multiply by the two edge lengths, and sum over ordered edge pairs. All edge dependence is retained. A finite-population Chebyshev bound turns the computed variance into a conditional tail certificate.

After cut counts and ancestor relationships are preprocessed, the computation uses **O(E² m²) arithmetic operations**, with two bounded count loops per pair. This assumes response values are available and does not bound bit complexity or arbitrary real-power evaluation costs. The Python implementation uses O(m) temporary binomial storage per pair, plus any retained score data and covariance matrix. These implementation bounds are source-reviewed, not Lean theorems.

The result is conditional on the observed individuals, their fixed placements and the fixed reference tree. It does not estimate biological abundance uncertainty or uncertainty of soft placement distributions. It does not cover nonlinear functions of the entire edge sum, such as exponentiated entropy.

## What is new here

PR #7 already proves the expectation transform, sampling-depth monotonicity, and a sharp BWPD1 unbiasedness criterion. Those are not claimed as new. This package copies three baseline modules unchanged from commit `3c5b01f53ff2685c45985d1d6de82a17f644ee1f`, credited in [`lean/Rarefaction/UPSTREAM.md`](lean/Rarefaction/UPSTREAM.md).

The extension proves a weighted subset-splitting identity, derives two-cut mixed moments from actual uniformly sampled subsets, and combines them into arbitrary-response covariance and BWPD variance. The use of classical multivariate hypergeometric counting and Chebyshev is explicit. Publishable novelty and practical biological value need independent review.

## Draft and verification status

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex): six numbered mathematical results, exactly mapped to ten Lean targets.
- [`lean/RarefactionCovariance/`](lean/RarefactionCovariance/): new definitions and proof bodies; source-reviewed **uncompiled draft**.
- [`lean/palomar/RarefactionCovariance/`](lean/palomar/RarefactionCovariance/): independent Challenge, Solution, comparator configuration, and submission metadata.
- [`checks/verify.py`](checks/verify.py): reusable numerical kernel and independent subset enumeration.
- [`lean/scripts/sync_challenge.py`](lean/scripts/sync_challenge.py): literal definition/signature comparison and banned-token source scan.
- [`lean/scripts/Audit.lean`](lean/scripts/Audit.lean): enforcing transitive axiom audit, supplied for execution after compilation.

**Checks actually run:** 12,597 independent comparisons and tail checks passed. Integer-exponent calculations use exact `Fraction`; the fractional-exponent checks use double precision with tolerance `3e-12`. Literal definitions and all ten Challenge/Solution signatures match their source. The library and Solution source have no `sorry`, `admit`, `unsafe`, or custom axiom declarations. The ten deliberate Challenge holes are excluded. A source-token scan is not a transitive axiom audit.

**Not run:** Lean elaboration, kernel checking, the enforcing transitive axiom audit, or the Lean/NanoDa comparator for the new code. No claim of kernel verification or Palomar submission is made. The package is prepared for those release gates; the user's requested no-compilation workflow is respected.

An exact example shows why covariance matters: for six individuals, sample depth three, three unit-length cut sides `{0,1}`, `{2,3}`, `{0,1,2,3}`, and exponent one, the mean is **8/5** and variance is **8/75**. Summing individual edge variances gives **16/75**, twice the correct result. Both the formula and direct enumeration of all twenty samples agree.

## Reproduce

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
```

To compile and validate the draft in a Lean-enabled environment:

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RarefactionCovariance/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. Comparator execution also requires its sandbox and compatible NanoDa installation. The project path for Palomar is
`mccoy2013.1-bwpd-rarefaction/covariance/lean`.

Rebuild the manuscript with two runs of `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` from `docs/`.

## Paper-to-proof map

| Paper | Lean declaration(s) in `RarefactionCovariance` |
| --- | --- |
| Lemma 1 | `sum_split_fiber`, `sum_split_samples` |
| Theorem 2 | `sampleMean_pair_disjoint`, `sampleMean_pair_nested`, `sampleMean_pair` |
| Theorem 3 | `expected_product`, `exact_covariance` |
| Corollary 4 | `exact_bwpd_variance` |
| Lemma 5 | `sampleVar_centered` |
| Corollary 6 | `rarefaction_chebyshev` |

## Sources and credits

- [McCoy and Matsen (2013), PeerJ e157](https://doi.org/10.7717/peerj.157): BWPD and the original rarefaction question.
- [Nipperess and Matsen (2013)](https://doi.org/10.1111/2041-210X.12042): exact mean and variance for ordinary phylogenetic diversity.
- [Repository PR #7](https://github.com/vltanh/phylogenetics-open-questions/pull/7): reused expectation definitions and proofs.

The-Anh Vu-Le directed the research. OpenAI Codex agents derived and source-reviewed the extension, wrote the draft proofs and paper, and ran the independent checks. No human mathematical review is claimed. The repository's Apache-2.0 license applies.
