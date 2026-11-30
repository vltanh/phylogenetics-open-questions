# Verification record

Status: **agent-reviewed, uncompiled Lean proof draft**. The catalogue result is
**Partial**. This distinction is reflected in the manuscript, README, metadata,
and submission guide.

## Mathematical review

Separate AI agents reviewed the count expansion, inclusion–exclusion
cancellation, cover/rank implication, actual ranked-parent root reachability,
prefix-count sampling proof, factorial rejection example, and actual cyclic
root-component restriction/gluing bijection. The sampling
proof was strengthened to define completion counts on actual feasible parent
maps, prove positivity and terminal count one, and identify each next-prefix
count with its corresponding choice class. No human referee review is claimed.
Two independent agents also reviewed the new actual two-profile chain/bundle
decomposition, zero-graft bijection, both inverse laws, and product cardinalities.
The production sampler's Lah weights, permutation/cut multiplicities, and weighted
Prüfer cancellation were separately reviewed. A source transport orientation was
corrected during review. No compilation was used for this review.

The formal development does not assume the main coefficient identity, parent/tree
bridge, sampling probabilities, or separation counts as hypotheses. These are
proof targets. The paper explicitly credits the external equivalence with the
original PPM matrix factorization; the Lean model is its constrained-parent form.

## Executed checks

`python3 checks/verify.py` independently enumerates increasing parent maps and
compares their counts with both implemented counting algorithms. The recorded
fixed-seed run checks:

| Check | Number |
| --- | ---: |
| Exact-frequency PPM instances | 84 |
| Exact rational probabilities of individual output trees | 2,007 |
| Exact edge marginals | 240 |
| Arbitrary local child-set filters, including nonmonotone filters | 252 |
| Required/forbidden edge count pairs | 72 |
| Factorial rejection instances | 8 |
| Invalid inputs rejected | 5 |
| Fast-sampler outputs under combined local restrictions | 8 |

The tests include the empty nonroot set, zero solution spaces after local
restrictions, and multiple-sample data. Exact arithmetic is used throughout.
Sampling is checked by multiplying exact conditional probabilities along every
small feasible outcome; statistical histograms are not used to certify
uniformity. See `checks/verification-results.json` for machine-readable output.

`python3 checks/verify_cyclic.py` independently checks 100 arbitrary local-filter
instances against all parent maps, six all-zero-profile Cayley regressions,
two empty-ground-set cases, and 36 exact-frequency instances, including equal
profiles, zero profiles, and observed roots with nonzero original row indices.
It checks 163 exact edge marginals, 73 exact path probabilities, and 81 generated
trees. Five additional tests allow self-loops in intermediate parent maps. A
combined required-edge, forbidden-edge, and exact-child-set test with a nonzero
original root checks four exact restricted probabilities and ten generated
trees. See `checks/cyclic-verification-results.json`.

`python3 checks/verify_two_profiles.py` independently enumerates all parent maps
on 52 frequency instances and checks 5,637 exact per-tree probabilities, along
with 260 generated samples validated by a separate bounded-walk/child-sum
routine. Twelve weighted-Prüfer cases enumerate every code and every positive
endpoint choice, checking 1,792 exact forest probabilities. There are also 210
Lah-recurrence cases and three unsupported-input rejections. A table-free
30,000-mutation instance counted, sampled, and passed the linear validator;
its exact count has 385,653 bits. No timing claim is attached to this example.
See `checks/two-profile-verification-results.json`.

`python3 checks/static_audit.py` verifies exact Challenge/Solution target
signatures, the definition-only Challenge imports, target/configuration
agreement, absent proof holes outside Challenge, metadata against the bundled
v0.4 JSON Schema, and the pinned project files. Its output is recorded in
`checks/static-audit-results.json`. This is a source check, not Lean elaboration.

The manuscript PDF was rendered and visually inspected. The package builder
creates a deterministic archive, records each archived file's SHA-256, and
verifies the archive's contents and path safety.

## Not executed

No `lake build`, Lean elaboration, axiom printing, Comparator execution, NanoDa
execution, or Palomar submission was performed. The axiom list in metadata is
the intended permitted standard set, not an observed kernel dependency audit.
The deliberate Challenge placeholders are not proofs and are excluded from the
reported zero proof-development hole count. No empirical large-instance speed
claim is made.

Arithmetic-operation bounds and bit-size accounting are mathematical analysis
in the paper. Python control-flow refinement, the matrix-factorization theorem
from the published sources, and the geometric expected-waiting-time formula
are outside the Lean target set, as stated in the paper's correspondence section.
For the structural extension, the actual finite PPM/tree/chain/bundle/zero-forest
bijections and count products are Lean targets. Classical Lah numbers, Cayley
and rooted-forest closed counts, list/Prüfer coding, and the stochastic-program
refinement are not. `full_profile_uniform_mass` is a reciprocal-cardinality
identity, not a formal probability-distribution theorem. The fixed-profile-count
generating-function checkpoint is retained separately and has no claimed Lean
formalization.
