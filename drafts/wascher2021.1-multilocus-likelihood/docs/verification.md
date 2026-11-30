# Verification record

## Mathematical review

The coordinating and research agents checked the likelihood proof. A separate research agent also reviewed all Lean modules, the manuscript, and the cited Allman–Long–Rhodes definitions/theorems and their proofs. The review specifically checked:

- The data law is a product of integrated whole-locus probabilities. No independence assumption is made among sites after marginalizing the gene tree.
- Choosing one candidate per finite empirical type is valid even for an infinite/noncompact candidate family. Neither an optimizer nor a finite covering net is assumed.
- `a²P ≤ Q` implies `aP ≤ sqrt(PQ)` also at zero-support coordinates.
- Marginalization contracts `L1` and the affinity bound follows by explicit Cauchy–Schwarz calculations.
- The symmetry separation coefficient is at most one even when the two events overlap.
- Correct-split invariants hold for every competitor; genericity is required only at the fixed true parameter.
- Equal candidate pair-event matrices give a determinant-difference margin. The 2019 published model has strict true pair-determinant differences at every admissible parameter, removing generic exceptions for that application.
- The common-rate JC example uses actual finite pruning probabilities and their exponential-density integral, not a named abstract pair formula. Its strict margin follows for every positive coalescence rate and strict pair-age inequality.
- Every conditional finite-site integrand is measurable and bounded by one. Finite sums commute with its Bochner integral, proving the one-site bridge.
- Polynomial type counts give explicit exponential constants. All constants can depend on the true point, taxon count, and allowed locus lengths.

## Lean source review

The library consists of complete proof-script drafts, with no `sorry`, `admit`, custom `axiom`, or `native_decide` in implementation or Solution. Intentional Challenge holes are the only admitted statements. Source statements and shared definitions are generated from the library by `lean/scripts/package.py`; `--check` compares them byte-for-byte.

Mathlib APIs used for finite products, Cauchy–Schwarz, matrix rank/determinants, Bochner finite sums, and geometric limits were looked up in the pinned source. Manual and cross-agent review identified and corrected decidability instances, a summation-parentheses issue, the summation normal form in the affinity proof, the current nonnegative-product inequality name, and the lambda-form measurable-product lemma. The paper now explicitly includes the nonnegative affinity envelope even for an empty competing family, and a separate mixed-certificate target matches its per-candidate certificate choice and varying matrix dimensions.

**Lean compilation/elaboration was not run.** Source review cannot certify successful elaboration or kernel correctness. The axiom-audit and Comparator commands are supplied for the next verification stage; no output from those commands is fabricated. The stated allowed axiom policy is `propext`, `Classical.choice`, and `Quot.sound`.

## Independent computations

`python checks/verify.py` passes **4,109 assertions**. `checks/results.json` records the exact breakdown. These include exact rational probabilities and likelihood decisions, 70-digit affinity calculations, continuous beta-mixture integrals, an infinite open Bernoulli candidate class whose profile supremum can be unattained, determinant telescoping bounds, and all event-pair symmetry checks on small rational laws. The JC flattening checks validate examples of the published limit construction only.

## Formal scope

The manuscript's numbered transfer/integration/certificate/JC/rate results have corresponding explicit source proofs and are mapped in its final section. The applications use published strict pair-determinant inequalities, UE/MSC inclusion, pair sampling consistency, analytic genericity, and rooted-triple/quartet characterization as named background. Those model-specific published theorems are not re-formalized, and no custom axiom is introduced to assert them. The finite bound supports the stated increasing-length interpretation; a full filter-based formalization of varying experimental designs is outside the package.

No independent human review or external Palomar submission has occurred.

## Manuscript and archive review

The final eight-page PDF was built twice without unresolved references or
overfull boxes. The coordinating agent rendered and visually inspected every
page, including the strengthened all-parameter application and correspondence
table. The official v0.4 metadata schema, exact source synchronization, archive
contents and every manifest/checksum entry were checked before publication.
