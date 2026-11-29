# Sequence-alignment research priorities

This batch addresses three theoretical entries from `questions.tsv`, in separate question directories. The catalogue is now at repository root; the request's `random-notes/` path refers to the earlier layout.

## Order and selection

| Priority | Catalogue entry | Reason to pursue | Precise scope of the draft result |
|---|---|---|---|
| 1 | `ukkonen1985.1` | An old characterization question with a sharp obstruction and an algorithmic consequence. | Exact all-string and all-script criteria for uniform ordinary costs and directed adjacent swaps, now including the sharp binary-alphabet threshold. |
| 2 | `kobayashi1998.2` | Improve an existing bound without solving higher-dimensional projections. | Metric and hypermetric compatibility, strict exact examples, and consistency of the full primal relaxation reoptimized at every suffix state. |
| 3 | `sate-ii.1` | Start with equal-input models, then test the full GTR obstruction. | A negative answer for homogeneous GTR after optimizing every alignment and parameter, with an explicit positive-rate, positive-branch witness; the complementary equal-input/F81 theorem is retained. |

The edit result settles a complete parameter class, and the bounds result provides a reusable refinement with a search-correctness guarantee. Both original questions remain partial. The GTR result answers its original homogeneous-model question negatively. Its catalogue status is `claimed`, the repository's designation for a research-draft answer rather than a later published resolution.

## Established work that changes the priority

- Carrillo and Lipman's 1988 request for higher-dimensional projection bounds (`carrillo1988.1`) was subsequently addressed by [Kobayashi and Imai (1998)](https://doi.org/10.11234/gi1990.9.120). Re-deriving the basic generalization would not be a new result.
- Arbitrary overlapping pattern bounds and their cost-partitioning LP are already developed in [Skjelnes, Gnad and Seipp (2024)](https://mrlab.ai/papers/skjelnes-et-al-ecai2024.pdf). The present bound package adds compatibility information satisfied by actual alignment columns.
- The familiar distinction between unrestricted Damerau–Levenshtein distance and optimal string alignment is established literature; the `CA` to `ABC` example is not claimed as new. The edit package credits [Zhao and Sahni (2019)](https://doi.org/10.1186/s12859-019-2819-0) and separates that counterexample from the proposed full cost characterization.
- Hypermetric inequalities are classical cut-metric mathematics. The bound package credits [Deza and Laurent (1992)](https://www.fq.math.ca/Scanned/30-1/deza.pdf). The alignment-specific separation examples and certificate integration are the contribution under study.
- LP heuristics and generic consistency methods are established in heuristic search; the extension credits [Pommerening et al. (2014)](https://ai.dmi.unibas.ch/papers/pommerening-et-al-icaps2014.pdf) and separates this background from its alignment-specific statements.
- [Liu et al. (2012)](https://doi.org/10.1093/sysbio/syr095), Appendix 1, already gives a single-site K2P topology preference. The new two-site GTR result compares every alignment and all fitted stationary frequencies and exchangeabilities. It does not claim the original K2P example as new.

The literature review supports these distinctions but does not establish exhaustive historical priority for the new statements. Human specialist review remains desirable before making a publication priority claim.

## Boundaries and next directions

For Ukkonen's question, put `theta = min(2*S, I+D)`. The exact distinct-pair condition is `tau(a,b) >= theta` for alphabets with at least three letters, and `2*tau(a,b) >= theta` for alphabets with at most two letters. These criteria apply both to every finite edit script and to equality of the two infimum distances for all strings. The binary witness is `aab -> aba -> baa`, with unrestricted cost `2*tau(a,b)` and restricted distance exactly `theta`. The finite-alphabet parameter validator implements both cases; its independent exact-rational checker covers 512 parameter/witness cases. Arbitrary editing operations and letter-dependent ordinary costs remain outside the classification.

For the A* question, the exact examples raise a projection bound from 17 to the metric bound 18 = OPT, and a metric bound from 13 to the full hypermetric value 40/3, whose ceiling is OPT = 14. A proved equivalence between column alignments and lattice paths makes both statements apply to every ordinary alignment. The full primal infimum over rational pair vectors is admissible, zero at the goal, and consistent under reoptimization at every suffix state, for arbitrary sequence counts and lengths. This requires no attained optimizer, finite certificate pool or LP duality assumption. Practical certificate selection, efficient hypermetric separation and biological runtime gains remain to be investigated.

For SATé-II, the four rows `AC, AC, GT, GT` separate the optimized homogeneous-GTR likelihoods of two quartets. Every alignment on split `13|24`, under every positive stationary vector, every shared reversible generator and all nonnegative branch lengths, has likelihood at most `15/1024`. The proof derives a pair-probability bound from reversibility and the half-time semigroup identity, then reduces arbitrary alignments to thirteen projected traces. Entirely gapped columns are removed without changing rows or scores.

On split `12|34`, the ungapped alignment has a feasible likelihood at least `(253/2048)^2 * (255/256)^8 > 15/1024`. Its K2P generator has diagonal entries `-1027`, transition rates `1025`, and other off-diagonal rates `1`. The middle length is `1/256`; each pendant length is `1/(256*2052)`. All required rates and lengths are strictly positive and finite. Lean proves the matrix-exponential formulas by explicit diagonalization, and the final statements use `exp(t*Q)` pruning directly. This answers the homogeneous-GTR question; no GTR+Gamma, statistical-consistency or empirical-inference claim is made. The separate equal-input/F81 theorem remains on its closed retention-parameter interval.

## Verification and delivery

The manuscripts, Lean projects, independent finite checks, and Palomar Challenge/Solution metadata are kept together in the three directories. All three expanded packages have passed full builds, 84 declaration audits allowing only the standard axioms, 47 exact Challenge/Solution theorem comparisons, and the Lean default, Nanoda and con-ron kernels. The GTR targets use explicit matrix-exponential pruning and pure numerical witness data, with the witness admissibility conditions proved as conclusions. Each package records its detailed verification scope. Intentional Challenge placeholders are separate from proved Solution modules; source-copy checks detect definition drift.

The existing monorepo contains unrelated older Lean files that do not satisfy Palomar's current whole-repository module-header rule. The exporter `.github/scripts/export_alignment_package.py` therefore prepares an isolated source snapshot for each question, retaining the `docs/` and `lean/` layout and the root Apache licence. Submission uses that snapshot's full commit SHA, selected project `lean`, and explicit Comparator and metadata paths. Preparing a package does not register it with Palomar.

Each question's `SUBMISSION.json` records its immutable isolated revision, download URL, selected project, metadata paths, and successful independent verification run. The catalogue retains `partial` for the edit-operation and A* estimator programs and uses `claimed` for the full homogeneous-GTR counterexample. Independent agents reviewed the mathematics and model-to-statement correspondence; no human mathematical review or exhaustive publication-priority claim is asserted.
