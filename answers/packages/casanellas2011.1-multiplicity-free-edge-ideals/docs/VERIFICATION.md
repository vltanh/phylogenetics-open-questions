# Verification record

Status: **Partial result; source-reviewed, uncompiled Lean draft.** This record separates mathematical/source review from executed finite checks and future formal verification.

## Executed checks

`python checks/verify.py` independently enumerates every unordered degree-`d` table in each displayed finite domain and all legal two-row exchanges. A union–find graph computation compares connected components with equal vertex-marginal classes. Connectivity is decided without calling the constructive alignment algorithm. The constructor is then checked separately by replaying its certificates.

The final report in [`checks/verification.json`](../checks/verification.json) contains:

| Quantity | Count |
| --- | ---: |
| Finite cases | 23 |
| Tables | 26,545 |
| Legal exchange checks | 52,656 |
| Marginal fibres | 19,521 |
| Successfully replayed certificates | 26,545 |
| Nontrivial certificates | 7,024 |

The cases use actual zero-sum flows for `Z₂`, `Z₃`, `Z₄`, and `Z₂²`; quartet, five-leaf, nonbinary, and contracted trees; degree-zero and degree-one edge cases; structural-zero restrictions; and an independent local-colour grammar with fusion indices. Integer character inner products construct the actual `S₄`/JC69 and dihedral/K2P local fusion domains, including local multiplicities. Character orthogonality and multiplicity integrality are checked exactly. No floating-point computation is used.

The independent replayer checks input row counts, input edge legality, permutation validity, every non-root move, distinct row indices, matching incoming colours, the changed rows, preserved histograms, the final target, and the uniform move bound. Negative checks reject unequal marginals and a corrupted same-row move. The histogram implementation uses order-independent `frozenset` data and therefore does not assume arbitrary hashable payloads are orderable.

`python lean/scripts/sync_interfaces.py --check` checks the eight target signatures and their declaration contexts, independent copied definitions, the complete six-module Solution copy, absence of proof admissions/custom axioms, exact dependency revisions, and official v0.4 metadata-schema validity. It operates on source text and does not elaborate Lean.

The paper has been rendered with `pdflatex`; the PDF and source are included. LaTeX temporary files are excluded from the package. Rendering a paper is unrelated to compiling Lean.

## Mathematical and source review

Separate agents reviewed the mathematical exchange argument, the Lean definitions and source proof scripts, and the multiplicity-free representation application. The review checked these substantive points:

- Marginals retain the complete local cell, including fusion indices; edge-colour counts alone are insufficient.
- Flow completion is unique for arbitrary pendant lists, with root zero imposed only for the Fourier specialization.
- Actual group-based Fourier words and legal zero-root flows are in bijection.
- The initial root row reorder is free; each remaining vertex costs at most `max(d−1,0)` exchanges.
- Swaps move an entire subtree, preserve the fixed parent boundary, and leave previous ancestor/disjoint cells unchanged.
- Compatible cuts use one coherent tree-adapted fusion basis; representation dimensions are not confused with the multiplicities setting thin-block rank bounds.
- Opposite half-edges carry dual irreducibles, with the canonical pairing of the original state permutation representation.
- Unsupported colours remove complete rows or columns in every surviving block, so the coordinate-zero quotient creates no stray monomial relations.
- The edge-ideal sum is distinguished from the full phylogenetic model ideal.

Selected imported Mathlib declarations, including the permutation support-decrease lemmas and fibre-equivalence construction, were compared directly with the pinned source. This reduces source/API uncertainty but does not establish elaboration success.

## Exact paper/formal correspondence

| Paper | Target | Source |
| --- | --- | --- |
| Lemma 2.1 | `sameRows_iff_counts` | `Rows.lean` |
| Theorem 2.2 | `flow_leaf_correspondence` | `Flows.lean` |
| Corollary 2.3 | `flow_root_sum`, `zero_root_iff_total` | `Flows.lean` |
| Lemma 3.1 | `colored_factorization_card`; stronger support helper `colored_factorization` | `Rows.lean` |
| Lemma 3.2 | `exchange_sound` | `Main.lean`, with its proved components in `Moves.lean` |
| Theorem 3.3 | `tree_margin_iff_certificate` | `Connectivity.lean` |
| Corollary 3.4 | `flow_fiber_certificate` | `Flows.lean` |

The generic definitions allow arbitrary local domains, colours and arities. The actual Fourier specialization uses a commutative additive monoid, with a finite abelian group as its intended model instance. Assumptions are definitions of legal configurations and equal marginals, not assumptions of the desired connectivity conclusion.

## Formalization boundary and deferred checks

The fusion-basis theorem, the equality of the edge ideal with a monomial kernel, primeness of that ideal, and the algorithm's operation count are **paper-level proofs**. They are not present as Lean theorems. The package formalizes the precise combinatorial core and the abelian flow correspondence.

The proof library and independent `Solution.lean` contain no intended holes, custom axioms, `admit`, or `sorry`. The independent `Challenge.lean` contains exactly eight intentional `sorry` terms for the selected targets. Challenge and Solution use identical standalone definitions and matching declaration contexts; Solution copies the full proofs rather than importing the local proof library.

Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. **No Lean elaboration, compilation, kernel check, executed axiom audit, Comparator run, or NanoDa run was performed.** Therefore this is not a claim of formal verification or Palomar acceptance. The files are prepared for those subsequent checks:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The comparator configuration selects the eight targets, enables NanoDa, and permits only `propext`, `Quot.sound`, and `Classical.choice`. These are configuration choices, not executed audit results. No external Palomar submission was made.

## Rebuilding the bundle

From the question directory, `python checks/build_submission.py` regenerates `SHA256SUMS`, `submission.zip`, and `submission.zip.sha256`. It uses sorted paths and fixed ZIP entry timestamps, excludes caches and build artifacts, and verifies every included file digest after reading the archive back. The file manifest excludes itself and the generated archive/checksum files to avoid circular hashes. Rebuild after any source or PDF change.
