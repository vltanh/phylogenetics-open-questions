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
