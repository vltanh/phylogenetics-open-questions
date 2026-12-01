# Verification and proof boundary

## Completed checks

- Independent derivation of the normalized matrix-log reconstruction and comparison of competing models through observables, without a common-eigenbasis assumption.
- Literal reversible two-tip pruning, finite CFC spectral integration, observable stationary marginals, whitening inverse and rate-normalization preservation.
- Strict scalar contrast derivative, finite population bracket, exact inverse age, complete one-rate fibre and invariant internal-age differences.
- Literal F81 transition/pruning derivation, two nested early/late coalescent observation integrals, all three equally likely late topologies, and cancellation valid at zero internal length.
- Closed square-root population inverse; guaranteed nonzero nucleotide indicator contrast for at least three positive states; the binary symmetric third-contrast obstruction is explicit.
- Seven exact SymPy identities, 20 direct-pruning GTR integrations, a repeated-spectrum K80 instance, six full F81 tensors, and five rejection cases. See `checks/verification.json`.
- A separate coordinating-agent implementation checked 12 further GTR instances using matrix exponentials and direct pair-pruning integration. Its record is `checks/independent_review.json`.
- Source API inspection at Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including exponential improper/interval integrals, finite integral sums, derivative monotonicity, matrix spectral decomposition, `cfc_comp'`, `cfc_sub`, `cfc_const_mul_id`, and `eqOn_of_cfc_eq_cfc`.
- Literal standalone definition and theorem-header synchronization for 73 targets; library and Solution contain no admissions, custom axioms, unsafe declarations, or implementation overrides.

The executable audit checks all declarations in project modules and every selected library/Solution theorem, rejecting any axiom dependency outside `propext`, `Classical.choice`, and `Quot.sound`. Its source is supplied; runtime execution remains pending.

## Explicit proof boundary

The standard finite-state CTMC semigroup, stationarity, detailed balance, spectral transition identity, and Kingman waiting-time/history densities define the model. `Model.lean` proves the actual pair-pattern integration from those structural facts and discharges finite spectral integrability. `Moments.lean` and `Histories.lean` derive the F81 triple formula from actual pruning and the two nested history integrals. No theorem assumes the integrated pair law, desired triple moment, generator recovery, or parameter identification as an unproved hypothesis.

The irreducible reversible-generator spectral classification uses the standard stationary zero mode and orthogonal spectral basis; its one-rate synthesis and normalization are proved explicitly. General reversible spectral decomposition itself is supplied by Mathlib. Sampling consistency of the MSC and standard ultrametric graph reconstruction are mathematical background; a new formal tree/process library is outside the package. The paper explicitly separates that scope.

The Python routine operates in floating point and is not extracted from Lean. It checks exact-population model equations and rejects off-model or ill-conditioned inputs. Its F81 branch validates the supplied marginals and reconstructed pair probabilities, but is not a full distributional goodness-of-fit test for arbitrary empirical triples.

## Coordination review

The coordinating agent independently checked the matrix-log and F81 mathematics and inspected source against pinned Mathlib. Review requested an observable marginal/transition bridge and explicit nested history integrals; both are present. It also identified finite-integral ring-normalization and namespace/cancellation source issues, which were corrected. The coordinating agent approved the paper/model scope. A second problem-owning agent independently reviewed the complete paper/model bridge and the source, including CFC entry sums, finite integral sums, interval scaling, nested moments and F81 cancellations, and found no mathematical blocker or concrete API mismatch. This remains source review without compilation. Seven rendered PDF pages were visually inspected; no clipping, overlap or overfull boxes were found. Official v0.4 metadata validation and all 73 target alignments passed.

## Not run

Lean compilation; kernel replay; executable axiom audit; Comparator; NanoDa; external Palomar submission; human peer review. This is a source-reviewed proof draft, not a kernel-verified formal result.
