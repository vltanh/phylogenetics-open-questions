# Exact finite sampling design for GLASS on rooted triples

This directory addresses [`glass.1`](https://doi.org/10.1109/TCBB.2008.66), the
finite comparison between sampling more alleles and more independent loci.
It provides an exact evaluator for **any finite number of loci and any positive
allele counts on a three-species tree**, plus an exact budget comparison where
the preferred design reverses with species-tree depth.

**Status: partial research result; source-reviewed, uncompiled Lean draft.**
The library has complete proof scripts without placeholders, but Lean compilation
and kernel verification have not been performed. The continuous-time MSC
probability-space construction is an explicit external boundary. The paper and
metadata distinguish that boundary from the finite count, polynomial, integral,
and design identities formalized here. No Palomar submission has been sent.

## Main result

For the species triple `AB|C`, an `AB` coalescence in the internal branch already
guarantees correctness. Otherwise the first mixed-colour root event across all
loci decides the GLASS topology. We retain the unnormalized probability of
reaching each pure-lineage root state and construct three polynomials per locus:
survival, correct-event density, and error-event density, evaluated at `exp(-t)`.

The all-count construction follows the actual Kingman rates: same-species
mergers have rate `choose(count, 2)`, a correct `AB` event has rate `a*b`, and
an incorrect event involving `C` has rate `c*(a+b)`. Decreasing total lineage
counts give distinct integer exponents. A proved triangular recurrence builds
the spectra and a uniqueness theorem characterizes them.

Independent loci combine by

```
(S,G,E) * (T,H,F) = (S*T, G*T + S*H, E*T + S*F).
```

The integral of the final error spectrum is the sum of each positive-degree
coefficient divided by its degree. Equal exponents are combined, so the evaluator
does not enumerate joint-locus count states. With `N_l` lineages and count-grid
size `C_l = a_l*b_l*c_l` at locus `l`, and `D = sum choose(N_l,2)`, the Python
implementation uses `O(sum C_l*N_l + D^2)` arithmetic operations. This is an
arithmetic-operation bound, not a bit-complexity claim or a Lean runtime theorem.

## A sharp six-sequence comparison

Assume equal population sizes, let `x = exp(-pendant age)` and
`y = exp(-internal length)`, and compare:

| Design | Loci | Alleles per species per locus | Total sequences |
| --- | ---: | ---: | ---: |
| More alleles | 1 | 2 | 6 |
| More loci | 2 | 1 | 6 |

At `y = 1/2`, the error difference (more alleles minus more loci) is exactly

```
(2*x^3 + 83*x^2 - 4080*x + 2880) / 17280.
```

The numerator is strictly decreasing on `[0,1]`, with a unique root between
`179/250` and `717/1000`. Thus the allele-rich design wins above that threshold
and the loci-rich design wins below it. Two exact examples with positive branch
lengths are:

| Parameters | More alleles: error | More loci: error | Preferred |
| --- | ---: | ---: | --- |
| `x=4/5, y=1/2` | `6641/45000` ≈ 0.14758 | `1/6` ≈ 0.16667 | More alleles |
| `x=1/2, y=1/2` | `1247/5760` ≈ 0.21649 | `1/6` ≈ 0.16667 | More loci |

The Lean comparison computes the first design from actual internal-branch
no-crossing masses and eight root-race states; it does not merely assume those
two numeric answers. The one-allele benchmark is credited to
[Roch (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/roch.pdf).

## Run the exact evaluator

Only Python's standard library is needed:

```bash
python checks/glass.py checks/example.json
python checks/verify.py
python lean/scripts/sync_package.py --check
```

The example JSON supplies one count triple per locus and common equal-population
factors `x,y`. Alternatively supply `branch_factors`, either a shared quadruple
or one quadruple per locus, in the order `A,B,C,AB`. Every factor is `exp(-branch
length in that population's coalescent units)`, entered as a rational string
such as `4/5`. Such inputs correspond to real logarithmic branch lengths and
produce exact rational probabilities. All root populations must share the same
coalescent clock across loci. Every species must be sampled at every locus.

The implementation uses `fractions.Fraction`; it avoids uncertified
floating-point cancellation in the signed exponential coefficients. Exact
arithmetic can become expensive as counts increase. No general optimal-design
search is claimed: the evaluator compares any specified finite candidate menu.

## What was already known

[Rosenberg (2002)](https://doi.org/10.1006/tpbi.2001.1568) derived arbitrary-count,
single-locus triple concordance laws and observed that extra outgroup samples
can reduce accuracy. [Jewett and Rosenberg (2012)](https://doi.org/10.1089/cmb.2011.0231)
derived two-species first-crossing distributions, including products across loci,
for iGLASS divergence-time correction. We retain those results as prior work.

The contribution here is the exact **three-colour competing topology race across
arbitrarily many heterogeneous loci**, its polynomial aggregation, and the
explicit finite equal-budget phase boundary. The supplementary outgroup result
extends the pathwise comparison to every locus count, with the root-rescue law
`2/[3(m+1)]` for counts `(1,1,m)`; it is not presented as a newly discovered
outgroup phenomenon. Novelty has not been confirmed by external peer review.

## Files and formal scope

The [paper source](docs/paper.tex) gives the model, proofs, literature boundary,
algorithm, and theorem-to-Lean table. The Lean project is pinned to Lean and
Mathlib `v4.37.0-rc1`; its manifest pins the exact Mathlib commit.

| File | Content |
| --- | --- |
| `lean/GlassSampling/Defs.lean` | Canonical definitions, actual count rates, constructive solver and finite-state design expressions |
| `lean/GlassSampling/Algebra.lean` | All-count triangular construction, degree bounds and uniqueness |
| `lean/GlassSampling/Model.lean` | Kingman instantiation, cause conservation and weighted root states |
| `lean/GlassSampling/Spectra.lean` | Derivative/integral identities and arbitrary-locus combination |
| `lean/GlassSampling/Design.lean` | Actual root-race examples, outgroup comparison and cubic phase boundary |
| `lean/palomar/GlassSampling/` | Independent Mathlib-only Challenge, matching Solution, comparator and v0.4 metadata |
| `checks/glass.py` | Exact evaluator and command-line entry point |
| `checks/verify.py` | Independent ordered-history and joint-race oracle |

Every numbered result in the paper maps to declarations with the same algebraic
hypotheses. The formalization does not contain a probability-space construction,
an MSC sampling-consistency theorem, or a kernel-checked complexity proof. The
paper states the standard finite-chain interpretation separately. It also does
not establish claims for arbitrary species trees, locus-specific root clocks,
gene-tree estimation error, or universally optimal laboratory allocation.

## Verification and Palomar package

Exact checks passed for **258 forward certificate states, 216 backward
certificate states, 156 ordered-history evaluations, 94 multilocus designs,
56 known single-allele benchmarks, and 24 outgroup root-race cases**. The
independent oracle enumerates merger paths and joint states, unlike the main
convolution evaluator. Results are recorded in `checks/results.json`.

`lean/scripts/sync_package.py` copies canonical definitions and exact theorem
headers into the standalone Challenge, supplies matching library references in
the Solution, and checks their hashes and absence of library placeholders.
`scripts/Audit.lean` records the commands for a future axiom audit; those commands
have not been run. `formalization.yaml` is explicitly marked
`source-reviewed-uncompiled`, and comparator execution remains pending.
The prepared package is for review and later submission, not an assertion of
Palomar acceptance or a completed submission.

## Submission files

- [Rendered draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Submission archive](submission.zip), [archive checksum](submission.sha256), and [file manifest](MANIFEST.sha256).
- [Verification record](checks/verification.json).

Run `python3 checks/package.py` to reproduce and verify the archive after rendering the paper. The package is ready for submission review; compilation and external submission remain separate.
