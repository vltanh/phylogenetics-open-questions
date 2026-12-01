# Mathematical and source review record

**Status:** reviewed proof drafts, with no compilation or kernel-verification claim.

The main mathematical claims were checked in three roles: the research agent,
independent manuscript/proof agent, and coordinating research agent. The latter
two are independent agent reviews, not human peer review.

## Reviewed dependencies and exact scope

- `SpectralCertificate` contains actual matrices and both inverse identities.
  `spectral_power` proves the matrix-power formula by induction; `table_eval`
  identifies spectral sums with actual normalized matrix entries.
- `eval_product` uses the monoid-algebra evaluation homomorphism, so products are
  expanded and coefficients at identical product bases are genuinely grouped.
- `subsequence` combines opposite signed bases at their common square and deletes
  base zero by the positive offset. This is needed before choosing a leading term.
- `tail_error`, `tail_exists` and `tail_sign` prove the geometric certificate from
  raw support, coefficient, ratio and strict-inequality data. An eventual-sign
  conclusion is not assumed in the certificate.
- A finite maximum of comparison cutoffs stabilizes the complete order including
  equality. `optimizer_parity` and `optimizer_constant` preserve every tie.
  The `pam_optimizer_*` corollaries apply these facts to actual spectral products.
- Bellman attainment follows from a strictly decreasing natural rank and a tight
  successor at every nonterminal. The all-path bound follows by induction.
  Strictly positive edge weights are required to characterize every optimal path;
  nonnegative edges alone would be insufficient. `tail_bellman` obtains scalar
  inequalities and exact zero/nonzero margins from coefficient certificates.
- The witness has the actual two-state spectral certificate, stochasticity and
  reversibility. `canonical_words` and `words_exact` exhaust the literal H/V/D
  paths consuming one and two residues. `literal_likelihood` connects their gap
  and substitution weights to the five spectral products. `alternating_winners`
  characterizes the unique optimizer at every positive integer time.

The arbitrary finite alignment-to-product encoding, rational-weight denominator
preparation, concrete affine-state DAG construction, exact real-algebraic routines
and backwards certificate-generation implementation remain external preparation.
The executable prototype is rational, and is not claimed to be a formally verified
implementation. These boundaries appear in the paper and README.

## Source/API inspection

Selected APIs were checked against Mathlib `v4.37.0-rc1`, commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`: the current `MonoidAlgebra` wrapper and
`.coeff`, its lifted evaluation homomorphism, coefficient sums and products,
Finsupp supports, finite maximum and erased sums, nonnegative power monotonicity,
geometric convergence, finite simultaneous eventual predicates, and matrix
multiplication/diagonal identities. The independent reviewer rechecked the
Dominance and Bellman arguments and relevant API signatures. Source inspection
cannot replace a Lean build; elaboration/API issues may still need correction.

## Executable checks

`python3 checks/verify.py` records 33 alignment instances, 215 exact time checks,
872 comparisons of spectral entries with directly computed matrix powers,
468 polynomial checks and 20 rejected malformed certificates. Independent brute
force enumerates actual columns and scores them from `P^t`, without using the
prototype spectral products. Complete optimal path sets are compared, including
rational and zero pair weights, affine gaps, a nonuniform stationary vector,
negative/zero/positive eigenvalues, cancellations and a nonempty transient.

The coordinating agent additionally checked 18 entire reachable-state graph
comparisons on eigenvalues `±9/10` and `−1/2` at certificate indices `N,N+3,N+12`,
24 adversarial missing/duplicate-margin, missing-vertex and wrong-choice mutations,
and opposite-base cancellation. These extra checks were independent and are not
included in `checks/verification.json` counts.

The local certificate checker independently reconstructs the reachable graph,
requires exact potential/choice vertex coverage, and requires every edge margin
exactly once. Terminal values, child closure, tight choices, positive inputs,
step/offset/start values and local algebra are checked. Empty or truncated
certificates cannot pass.

## Reproducibility

`lean/scripts/sync_challenge.py --check` verifies independent definitions and
identical Challenge/Solution theorem signatures. Challenge placeholders are
intentional; all library and Solution proof drafts contain no `sorry`, `admit` or
new `axiom` declarations. `lean/scripts/Audit.lean` is supplied for later compiled
axiom review. Neither that audit nor Comparator/NanoDa was run here.
