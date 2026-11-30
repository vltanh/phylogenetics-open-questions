# Canonical phylogenetic binomials in arbitrary characteristic

This directory addresses [`szekely1993.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), the polynomial algebraic-independence conjecture in Székely, Steel and Erdős, [*Fourier calculus on evolutionary trees* (1993), p. 211](https://doi.org/10.1006/aama.1993.1011).

The [paper](docs/paper.pdf) gives a direct proof for all nontrivial character binomials together with the normalization polynomial. It proves a stronger statement: for every normalized Hadamard matrix, the corresponding binomials are algebraically independent over any nontrivial commutative coefficient ring, and the nontrivial binomials remain independent after setting the trivial Fourier coordinate to **any scalar**, including zero. The full-family proof treats order two by a separate explicit inverse.

For the actual Walsh matrix, the result transfers to the original site-pattern coordinates over every field of characteristic different from two (the formal corollary assumes `d ≥ 2`). In characteristic two the original nontrivial pattern-coordinate binomials all vanish. The independent-Fourier-coordinate theorem remains valid there.

**Verification status:** these are mathematically reviewed, source-reviewed Lean proof drafts. No Lean compilation, kernel verification, axiom audit, Comparator, or NanoDa execution has been performed. The library and Solution contain complete proof scripts without admissions or new axioms. The independent Challenge contains the twelve intended theorem holes. This is a prepared submission package, not a claim of Palomar acceptance or successful formal verification.

## Why this answers the source question

Write `H` for the normalized Walsh matrix of order `N = 2^d`, with distinguished row and column zero. In independent variables `R`, define

- `F₀ = R₀ − 1`;
- `Fᵢ = ∏_{Hᵢⱼ=+1} Rⱼ − ∏_{Hᵢⱼ=−1} Rⱼ` for nonzero `i`.

The source's canonical invariants for any fixed tree form a subset of the nontrivial `Fᵢ`. Proving independence for the whole family therefore proves independence for every tree-selected subset, with normalization if desired. This identification is the definition from the cited source; the formalization proves every subset theorem without assuming a tree-specific rank conclusion.

Over characteristic zero, independence also follows from the ordinary Jacobian criterion at `R = 1`. We make no priority claim for that classical consequence. The contribution here is the coefficient-ring theorem, the Hadamard generality, arbitrary normalization slices, an exact characteristic boundary, and a source-aligned proof package. Independence does not imply ideal generation or a correct global model zero set; [Sturmfels and Sullivant, Section 7](https://arxiv.org/abs/q-bio/0402015) explain the distinction.

## Proof and formal alignment

Delete row and column zero and let `B = (1 + H)/2` be the positive incidence matrix. With `y = cᵀB`, exact rational identities give

```text
2 Σⱼ Bᵢⱼ = N − 2
4 Σⱼ Bᵢⱼ Bₖⱼ = N [i = k] + N − 4
N(N − 2)cᵢ = 4(N − 2)Σⱼ Bᵢⱼyⱼ − 2(N − 4)Σⱼyⱼ.
```

Thus the leading exponents of the full family, under a lexicographic order prioritizing `R₀`, have an injective additive exponent map. In a nonzero polynomial relation, its greatest substituted leading monomial has a unique nonzero coefficient. This argument works over rings with zero divisors.

For normalization slices, use `C = (1 − H)/2` on the same deleted core. Its Gram matrix satisfies `4CCᵀ = N(I + J)`. Its rows are independent over the rationals. After removing `R₀`, the negative monomial has degree one greater than the positive monomial. A degree-lexicographic order therefore proves independence for every specialization scalar, including zero.

| Paper result | Lean declarations | Module |
| --- | --- | --- |
| Theorem 1 | `canonical_independent`, `canonical_subfamily_independent`, `two_family_independent` | `Independence`, `Leading` |
| Proposition 2 | `incidence_row_sum`, `incidence_gram`, `incidence_recovery`, `incidence_injective` | `Incidence` |
| Lemma 3 | `independent_of_injective_leading_exponents` | `Leading` |
| Theorem 4 | `sliced_canonical_independent`, `negative_incidence_gram`, `negative_incidence_kernel`, `tail_exponent_injective`, `tail_degree_gap` | `Slices` |
| Proposition 5 | `inverse_fourier_on_generator`, `fourier_substitution_injective`, `pattern_coordinates_independent` | `Fourier` |
| Proposition 6 | `walsh_signs`, `walsh_zero_left`, `walsh_zero_right`, `walsh_orthogonal`, `walsh_order`, `walshHadamard` | `Walsh` |
| Corollary 7 | `walsh_canonical_independent`, `walsh_pattern_independent`, `walsh_pattern_subfamily_independent` | `Walsh` |
| Proposition 8 | `balanced_exponents`, `pattern_binomial_char_two`, `walsh_pattern_char_two` | `Fourier`, `Walsh` |

All declarations are in namespace `CanonicalIndependence`. The central statements use Mathlib's actual `AlgebraicIndependent`, not a substitute independence predicate. The Walsh matrix and its orthogonality are constructed from binary-coordinate sums. No independence, rank, or desired coefficient recovery is assumed in the Hadamard structure.

## Exact checks

Run from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

The recorded run in [`checks/results.json`](checks/results.json) passed **8 exact matrix certificates and 40 independent polynomial-expansion/rank checks**. Matrices include Walsh orders 2 through 64 and non-Walsh Paley orders 12 and 20. The checks validate orthogonality, both incidence Gram identities, rational recovery, determinants, and independent sparse substitution over the fields of orders 2, 3 and 5. Slices include normalization scalars zero, one and minus one. Original-coordinate checks confirm the characteristic-two collapse. These finite computations support the uniform proofs and do not replace them.

The package checker verifies that Challenge imports only Mathlib, the shared definitions are identical, the twelve target statement headers match Solution, the target names match Comparator, and executable Lean source outside Challenge has no admissions or new axioms. These are static source checks; they do not elaborate Lean.

## Palomar package

The layout follows [`fischer2025-perfect.3-fixing-taxon-extremum`](../fischer2025-perfect.3-fixing-taxon-extremum). [`SUBMISSION.md`](SUBMISSION.md) gives the project path, toolchain pins and pending verifier commands. [`lean/palomar/CanonicalIndependence/`](lean/palomar/CanonicalIndependence/) contains the independent Challenge, Solution, Comparator configuration and `formalization.yaml` v0.4 metadata.

Lean is pinned to `v4.37.0-rc1`; Mathlib is pinned by `lake-manifest.json` to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The source-to-paper table is also included in the paper.

To rebuild the paper, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice in `docs/`. Its five rendered pages were visually checked. Build logs and auxiliary files are excluded.

## Scope and provenance

The choice of question and duplicate-route checkpoints are recorded in [`SELECTION.md`](SELECTION.md). This package settles the stated algebraic-independence claim as a mathematical draft; efficient ideal generators, stochastic membership and statistical performance are separate questions. Novelty beyond the explicitly described strengthening still requires normal literature and referee review.

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro) prepared the mathematics, Lean drafts, exact checks and manuscript, with coordinating-agent and independent-agent mathematical and source review. No human line-by-line review, source-author endorsement, formal kernel acceptance or external submission is claimed.

License: Apache-2.0, as in the repository's [`LICENSE`](../../docs/LICENSE).

## Complete submission archive

[palomar-submission.zip](submission/palomar-submission.zip) contains the paper, complete Lean project, checks, license, and a file-by-file SHA-256 manifest. The project directory is `szekely1993.1-canonical-independence/lean`.

Rebuild and check the archive from this question directory:

```sh
python3 checks/make_submission.py
sha256sum -c submission/SHA256SUMS
```

The archive is prepared for review; no external submission has been made.
