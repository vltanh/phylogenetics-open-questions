# Equal-input invariants with one more leaf than states

**Question:** `casanellas2017.2` (theoretical).

**Status:** partial answer for every state count κ ≥ 3 with n = κ + 1 leaves and every positive, nonuniform stationary distribution. The binary dimension case is existing work and is credited.

## Result

Every one of the Bₙ partition distributions is needed in this regime. A two-character contrast recovers the discrete-partition coefficient, and a recursion over refinements recovers all other coefficients. This gives:

- A left inverse of the **actual random-cluster probability table**.
- Linear dimension Bₙ and affine dimension Bₙ − 1, without a generic-frequency assumption.
- An explicit, complete, generally redundant family of homogeneous linear model invariants.
- A rational reference program that reconstructs coefficients, computes residuals, and emits sparse equations.

For four states and five leaves, all 52 columns are independent. The exact certificate in `checks/rank52_certificate.json` has determinant

\[
\frac{3^{36}}{2^{78}5^{151}} > 0
\]

at π = (1, 2, 3, 4)/10. The numerical certificate is an independently checked example, not a kernel-checked computation.

### Why the extra contrast works

Use leaves `*` and one leaf for each state. A character that repeats state a at `*` has one doubleton equality block and all other blocks singleton. Swap labels a and b globally, with πₐ ≠ πᵦ. Only the one-pair partition and the discrete partition can contribute to either character. The pair contribution cancels, leaving

\[
c_{\bot} = \frac{x(\chi_a)-x((a\ b)\circ\chi_a)}
{(\pi_a-\pi_b)\prod_s\pi_s}.
\]

Every remaining partition has at most κ blocks, so its blocks admit distinct state labels. Evaluating those characters gives a triangular recursion with strictly positive diagonal. The Lean code proves the compatibility, block-labeling existence, and recursion from the concrete partition table; it does not assume full rank.

## Scope and source correction

The target is the **linear span** of equal-input distributions across all tree topologies. A zero residual does not certify a stochastic mixture decomposition or a particular topology. Coefficients in the linear span can be negative. The algebraic theorems require positivity of π; its additional normalization is the model restriction when interpreting the table as probabilities.

The result contradicts the generic κ < n assertion in **published Theorem 1** of Casanellas–Steel (preprint version 3: **Theorem 15**) for n = κ + 1. That assertion gives Bₙ − 1 as the linear dimension, while the result here gives Bₙ for every positive nonuniform π. The source's uniform-distribution result, its κ ≥ n result, and the independence of the restricted partition family are not challenged. The paper explains the rank-specialization issue precisely.

The all-topology equal-input/random-cluster span reduction is credited to the source. The Lean project formalizes the resulting exact partition probability table, not graph-level phylogenetic processes. The uniform rank calculation is prior work outside this formal draft. The arbitrary-n classification, a minimal symmetry-organized basis, statistical calibration, conditioning guarantees, and convex-mixture membership remain open here.

### Literature checked

- [Casanellas and Steel (2017)](https://doi.org/10.1007/s00285-016-1055-8), *Phylogenetic mixtures and linear invariants for equal input models*. Published theorem numbering was checked against the author-hosted published PDF; [arXiv version 3](https://arxiv.org/abs/1602.04671) uses different numbering.
- [Matsen, Mossel, and Steel (2008)](https://doi.org/10.1007/s11538-007-9293-y), Proposition 15, already gives the nonuniform binary dimension. That result is not claimed as new.
- Casanellas, Deligeorgaki, Dilaver, and Homs, [*Model invariants for the Equal Input model*, EACA 2026 proceedings, pp. 93–97](https://www.ugr.es/~eaca2026/EACA2026_proceedings.pdf). The full extended abstract gives complete tripod/quartet results in the stated state ranges and an all-n binomial family, and says it does not identify all equations. It does not give the n = κ + 1 full-rank result here.

No matching correction or general n = κ + 1 theorem was found in the targeted primary-source searches. This is a scoped research draft, not an exhaustive novelty certification.

## Files

- `docs/paper.tex`: complete manuscript, proofs, correction scope, and formal statement map.
- `docs/paper.pdf`: rendered five-page manuscript, visually checked on every page.
- `lean/ExtraTaxon/Defs.lean`: theorem-free canonical table, reconstruction, and residual definitions.
- `lean/ExtraTaxon/Table.lean`: compatibility, quotient-cardinality, contrast, and triangular evaluation proofs.
- `lean/ExtraTaxon/Recovery.lean`: left inverse, dimensions, and invariant completeness.
- `lean/palomar/ExtraTaxon/`: independent Challenge, submitted Solution, comparator, and v0.4 metadata.
- `checks/invariants.py`: exact rational reference implementation and equation generator.
- `checks/verify.py`: independent exact checks and reproducible rank-52 certificate.
- `checks/verify_source.py`: source/package integrity check.

## Paper–Lean correspondence

All seven Palomar statements are copied exactly from the library headers. The source comparison is not a type-checking or kernel result.

| Manuscript | Library theorem | Palomar target |
|---|---|---|
| Theorem 1, discrete coefficient | `ExtraTaxon.contrast_assemble` | `ExtraTaxonChallenge.contrast_assemble` |
| Theorem 2, full left inverse | `ExtraTaxon.recover_assemble` | `ExtraTaxonChallenge.recover_assemble` |
| Corollary 3, independence | `ExtraTaxon.columns_independent` | `ExtraTaxonChallenge.columns_independent` |
| Corollary 3, linear dimension | `ExtraTaxon.mixtureSpan_finrank` | `ExtraTaxonChallenge.mixtureSpan_finrank` |
| Corollary 3, affine dimension | `ExtraTaxon.affine_dimension` | `ExtraTaxonChallenge.affine_dimension` |
| Theorem 4, residual criterion | `ExtraTaxon.residual_iff_mem` | `ExtraTaxonChallenge.residual_iff_mem` |
| Theorem 4, all functionals | `ExtraTaxon.invariant_factorization` | `ExtraTaxonChallenge.invariant_factorization` |

## Verification status

Completed:

- Mathematical and source/API review by independent agents.
- **5,883** exact left-inverse identities over five frequency choices, including repeated unequal frequencies.
- **139** probability normalization checks, signed-span reconstruction, and explicit outside-span residual witnesses.
- **2,704** entries in the rank-52 square minor, triangularity, nonzero diagonal, and an independent SymPy exact determinant computation.
- Seven identical Challenge/Solution/library target signatures; no proof placeholders or custom axiom declarations in the proof library or Solution; no imported project proofs in the canonical definition module.
- Palomar metadata validated against the official v0.4 schema; the five-page PDF rendered without unresolved references or overfull boxes and passed page-by-page visual review.

**Not run:** Lean compilation, elaboration, kernel replay, axiom audit, or Palomar comparison. These are complete source-level Lean proof drafts, not compiler-verified proofs. The comparator permits the standard `propext`, `Quot.sound`, and `Classical.choice` axioms; the actual transitive axiom set has not been audited. Challenge placeholders are deliberate submission targets and do not appear in the Solution or proof library.

The pinned environment is Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference project layout.

## Run the exact reference program

The verification script requires Python 3 and SymPy; the reconstruction CLI itself uses only the standard library.

```bash
python checks/verify.py
python checks/verify_source.py
python lean/scripts/sync_targets.py --check
python checks/invariants.py checks/demo.json --output checks/demo_certificate.json
python checks/invariants.py checks/demo.json --equations /tmp/extra_taxon_equations.json
```

Input JSON contains `pi` and the κⁿ `values` in lexicographic character order. Encode rational numbers as strings for exact arithmetic. The output reports recovered coefficients, membership in the linear span, and every nonzero residual. Uniform frequencies are explicitly outside this reconstruction chart and produce an explanatory input error.

## Palomar handoff

The comparator is `lean/palomar/ExtraTaxon/comparator.json`. Build/replay instructions are supplied for the next validation stage; none were executed during preparation:

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

After successful compilation, invoke the Palomar comparator with the supplied Challenge and Solution module names, seven theorem names, and the standard-axiom allowlist in the JSON configuration. No Palomar submission or acceptance is claimed.

AI assistance in derivation, writing, source review, and reference checks is disclosed in the manuscript.
