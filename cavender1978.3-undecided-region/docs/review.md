# Review and validation record

## Mathematical review

The question agent derived the literal probabilities and proof drafts. The root agent independently enumerated all 32 flip histories and confirmed the witness law `(2/3, 1/12, 1/6, 1/12)`, event risk `1/12`, corner maximum `5/64`, linear facet and coordinate TV constants. The root reviewed the full manuscript and the source proofs of rounding, topology relabeling, scale repair, objective comparison and minimax degeneracy.

Two issues identified in source review were fixed: associativity normalization in the recursive interpolation bounds, and explicit coordinate hypotheses in the one-site corner certificate. The topology permutation is explicit before the common encoder; simply changing the true label in the loss would have described the wrong experiment.

## Executed checks

- 3,125 parameter vectors: closed-form probabilities versus independent enumeration of all five Bernoulli flips, nonnegativity, normalization, facet and event inequality.
- 32 corner laws plus the exact interior-internal-edge attaining witness.
- Coordinate TV sensitivity maxima, computed from literal corner laws.
- 648 exact nearest-grid rounding cases.
- 341 complete observation words, independently aggregated and compared with multinomial count probabilities.
- Exact primal/dual equality for the supplied rational grid-LP solutions; no numerical tolerance.
- Shared definitions and all 24 theorem signatures compared between production, standalone Challenge and Solution.
- Source admission scan and official v0.4 metadata-schema validation.
- Paper compiled with resolved references and no overfull boxes; all five pages rendered and visually inspected.
- Deterministic archive members, source hashes and archive checksum checked.

See `checks/verification.json` for the finite arithmetic results and `checks/certificate-*.json` for replayable LP certificates.

## Not executed

No Lean compilation/elaboration, kernel replay, executable axiom audit, Comparator/NanoDa execution, external Palomar submission or independent human scientific review. The supplied enforcing audit is for later execution. No claim of complete literature priority certification is made.
