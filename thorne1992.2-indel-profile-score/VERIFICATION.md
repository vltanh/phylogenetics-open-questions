# Verification record

**Partial result; source-reviewed Lean draft, not kernel verified.**

The mathematical manuscript and the proof sources were reviewed by the research
agent, the coordinating agent, and an independent agent. The coordinating agent
independently derived the all-length scaling identity. The independent reviewer
checked the recurrence induction, the feasible-curve transfer of a local maximum,
the conditional derivative/sign calculation and the rational witness against the
pinned Mathlib source. The review found a missing `noncomputable section`; this
was corrected in the library and both independent Palomar files. A second review
checked the added physical conditional-domain bridge. These are source reviews,
not successful Lean elaboration or kernel execution.

## Executed checks

`python checks/verify.py` passed:

| Check | Scope |
| --- | --- |
| Positive lineage enumeration versus the signed word recurrence | 6,075 exact rational comparisons |
| Weighted homogeneity and full likelihood scaling | 12,150 exact rational comparisons |
| One-row positive-family marginal | 756 exact comparisons |
| Pooled empirical-composition formula | 230 exact cases |
| General conditional score cancellation | Symbolic identity with arbitrary row-length variable |
| Logarithmic remainder derivative | Symbolic identity |
| Finite conditional witness | Exact normalized likelihood `2615327/67528125` and gap `56311/13505625` |

The positive-family enumeration sums allocations of descendant residues to
ancestral link families. It does not reuse the signed recurrence as its own
reference calculation. The symbolic calculation supplements the source proofs;
it does not prove their successful translation into Lean. Results are recorded in
`checks/results.json`.

`python checks/profile.py --total-length 12 --rho 0.7 --b 0.2 --e 0.6` finds a
physical scale step with likelihood factor approximately `1.626752041934`.
This is a transparent floating-point research prototype. Its exact formula is
proved in the manuscript; its numerical implementation is not a certified
global optimizer.

`python lean/scripts/sync_palomar.py --check` checks exact generated Challenge
definitions and theorem headers, exact Solution replay of all proof modules,
all 21 Comparator targets, and absence of admissions or custom axioms in the
library and Solution. Challenge holes are intentional.

`python checks/package.py --check` validates both metadata copies against the
bundled official v0.4 schema, checks the target inventory and pinned dependency
hashes, verifies every manifest digest, and reproduces the deterministic archive
byte for byte. This checks packaging, not execution of the proofs.

The paper was typeset with pdfLaTeX, with cross-references resolved by a second
pass, then rendered with Poppler for visual inspection. The delivered PDF has
five pages. Bibliographic DOI corrections from source review are included.

## Paper-to-formal-source correspondence

| Paper | Formal content |
| --- | --- |
| Physical coordinates | `decay_bounds`, `physical_time_pos` |
| Lemma 1 | `kernel_homogeneous` for actual finite lists and the explicit recurrence |
| Theorem 2 | `likelihood_scale`, `scalePolynomial_derivative`, `scale_stationary_iff`, `scalePoint_eventually_feasible`, `interior_local_max_ratio` |
| Lemma 3 | `lineageSum_eq_oneRow` for the explicit finite positive-family expression |
| Theorem 4 | `survival_direction_derivative`, `oneRow_direction_derivative`, `oneRow_score_identity`, `logRemainder_neg`, `oneRow_score_ne_zero`, `conditionalCurve_eventually_physical`, `oneRow_not_local_max_on` |
| Corollary 5 | `empiricalContrast_formula`, `empiricalContrast_neg` |
| Proposition 6 | `conditional_witness_survival`, `conditional_witness_gap` |

The physical local-maximum targets use `IsLocalMaxOn` on the stated open parameter
domains. They do not assume the desired score identity or a local-maximum
transfer as an oracle. The stationary CTMC interpretation of the published
recurrence and of the positive lineage probabilities is cited background, not
newly formalized measure theory. The main theorem formalizes the recurrence and
all new algebraic and analytic work used to derive the profile condition.

## Reproducibility and limits

- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- All nine Lake packages have full commit hashes in `lean/lake-manifest.json`.
- Executed Python checks used Python 3.12.14, SymPy 1.14.0, PyYAML 6.0.3 and
  jsonschema 4.26.0; Python dependencies are pinned in `checks/requirements.txt`.
- The official schema source is
  <https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json>.
  Its schema text is included and covered by the source manifest; trailing blank
  lines were removed to satisfy the repository whitespace check.

Lean was **not compiled**. `lake build`, `#print axioms`, Comparator, NanoDa,
external Palomar submission and human peer review were **not run**. The audit
commands and independent Challenge/Solution files are supplied for those later
steps. No claim of kernel verification follows from textual synchronization,
schema validation, agent review or exact finite computation.
