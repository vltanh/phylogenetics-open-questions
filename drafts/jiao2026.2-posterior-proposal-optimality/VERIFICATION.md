# Verification and formal scope

The pinned Lean build passed. All 25 Solution targets passed the axiom audit. The notes below describe the checks at initial draft preparation.
**Mathematical status: Claimed. Lean status: source-reviewed draft, uncompiled.**

The manuscript and Lean code share the same bilinear energy, weak Poisson
equation, score comparison and completion-of-the-square proof. Source review
checks the hypotheses and proof algebra, and an independent agent reviews the
central argument. The independent review found no central mathematical gap and
requested an explicit off-diagonal qualifier for actual accepted model flows;
that qualifier is now in Lemma 2 and its proof. The library's pointwise accepted
proposal flow excludes rejected holds, and its diagonal-energy lemma explains
the distinction. This is not a Lean kernel certificate or human peer review.

## Statement alignment

| Paper | Lean declarations | Boundary |
|---|---|---|
| Lemma 2: accepted flow capacity | `flow_cap`, `mh_block_capacity`, `posterior_product_flow` | Finite proposal masses; scalar product identity for posterior proposals |
| Lemma 2: partition compression | `flowEnergy_compress`, `flowEnergy_ignore_diagonal`, `mh_energy_domination` | Exact finite sums; rejected self-loops have zero energy |
| Theorem 1: variational comparison | `score_lift_le`, `upper_bound_transfer`, `posterior_variance_optimality` | Arbitrary real vector spaces; the last declaration uses Poisson solutions |
| Lemma 3: square identity | `energy_sub`, `score_gap`, `score_le_poisson`, `score_at_poisson` | Exact nonnegative symmetric bilinear-form statement |
| Theorem 4: sharp loss/equality | `variance_gap`, `exact_variance_gap`, `variance_equality_iff` | Same Poisson/pairing hypotheses and two energy defects as the paper |

The parameter `stationaryVariance` is subtracted identically on both sides; it
is not assumed to give the desired inequality. `Poisson` is the weak linear
equation, not a postulated variance formula. `upper_bound_transfer` proves
containment of real upper-bound sets, hence also orders extended suprema without
assuming they are finite.

## Explicit external mathematical foundations

The Lean draft does **not** construct a stationary Markov process or its Hilbert
space operator. The standard reversible spectral asymptotic-variance formula,
its Poisson interpretation, the measurable MH construction and the general-state
integral version of the partition identity are proved/discussed in the manuscript
at the ordinary mathematical level and treated as external foundations. The
two-model scalar spectral evaluation is a stated corollary, independently checked
on exact rational examples, rather than a separate Lean target. These boundaries
are in the paper and metadata; there are no custom axioms concealing them.

## Checks actually performed

- `python checks/verify.py`: exact fraction arithmetic on 32 MH chains and 120
  chain/statistic certificates. Checks detailed balance, capacity attainment,
  finite Poisson systems, the variance inequality and exact loss identity.
- Nineteen rational two-model probabilities, including the periodic equal-weight
  endpoint, agree with the sharp formula.
- An example with only parameter-memory loss gives gap `5/84`; a nonindependent
  transport proposal attains equality, so uniqueness is not claimed.
- A nonreversible three-state example is below the reversible bound, confirming
  that dropping reversibility would change the result.
- Standalone Challenge definitions and all theorem headers are generated from
  canonical sources. Solution proofs delegate to the corresponding declarations.
- Metadata validates against the included official v0.4 schema. The script scans
  for proof admissions and custom axioms outside the deliberate Challenge holes.
- The PDF was rendered and every page visually inspected for clipping, missing
  equations and unreadable tables.
- Source/archive SHA-256 manifests are reproducible from the committed content.

See `checks/results.json` for exact certificates. Computations validate examples;
the universal proof is the manuscript and source-level Lean development.

## Checks still to run for kernel verification

From `lean/`, after obtaining the pinned dependencies:

```bash
lake build
lake env lean scripts/Audit.lean
```

Then run the Palomar Comparator with
`palomar/PosteriorOptimality/comparator.json`, including its requested NanoDa
check. No claim is made that these steps have run. The metadata lists the allowed
standard axiom envelope, not an observed compiled axiom report. The archive is
prepared for submission review; it has not been submitted to Palomar.
