# Integration review — 30 November 2026

PR [#188](https://github.com/vltanh/phylogenetics-open-questions/pull/188), original head `1a92480052a2abfbb5364d17bcd90d0281383289`, addresses theoretical question `yoshida2019.4`. The result remains **Claimed**: it is an unpublished project answer. Kernel checks establish the listed formal statements; they do not turn an unpublished result into a literature solution.

## Source and scope

The [original source](https://arxiv.org/html/1710.02682v2) defines Stiefel spaces using maximal tropical minors, permits missing matrix entries, uses sum-distance fitting, and supplies an exact hyperplane special case and approximate methods. Remark 4.3 discusses the difficulty of encoding its projection map. The proposed construction instead certifies fitted-point membership through assignments.

The reviewed mathematical claim is an exact finite algorithm for any prescribed rank and finite observations, with a polynomial-size indicator formulation and exponential matching enumeration. It includes rank-valid presentations over the extended tropical semiring: an explicit completion preserves the entire fitted locus on a bounded coordinate box, and hence preserves any finite fitted tuple and its loss. The paper's epsilon argument then compares the original nested infima. It does not assert polynomial running time, scalability, arbitrary non-Stiefel spaces, or containment of the entire fitted space in ultrametric tree space.

The formal proof follows the manuscript's route: alternating reachable-row switches, circuit/maximum-assignment equivalence, the distance epigraph, shared prices and actual Boolean selectors, strict completion weight bounds, equality of maximizing families and loci, and unchanged fitted-point sublevels. No theorem hypotheses or conclusions were weakened during repair.

Assignment strong duality is the original, visible `AssignmentDuality` hypothesis of indicator completeness. Soundness and the finite-branch and completion/sublevel equivalences are unconditional within their stated finite-index assumptions. Literal-minor grouping, the original nested-infimum argument, rational LP attainment, witness bit bounds, and correctness of Python/LP implementations remain explicitly outside the formal targets. The separately cited PR #180 hardness reduction is not a dependency of any Lean target here and was not checked as part of this package.

## Repairs and statement preservation

All 35 original public library theorem headers in Exchange, Main and Sparse remain identical, and `Defs.lean` remains byte-identical to the original PR. The generator previously stopped a signature at the first `:=`, including occurrences inside `(R := R)`, and emitted seven incomplete Challenge/Solution declarations. It now locates the theorem's proof delimiter, so all 27 targets use the original complete library statements. The static correspondence checker was repaired in the same way. Challenge still copies only the original definitions and has exactly 27 intentional placeholders.

Proof repairs expose embedding applications with `change` before simplification, choose the compatible addition monotonicity lemma, close a distributive identity with `ring`, and provide explicit summands when applying finite-sum bounds. These preserve the manuscript's constructions and arguments. No project axiom, admitted proof, `native_decide`, new mathematical assumption, or alternative theorem was introduced.

## Executed verification

- Pinned Lean/Mathlib `v4.37.0-rc1` build passes. All 27 original targets pass their executable axiom audits.
- Independent copied-definition Challenge comparison passes all 27 targets with both the Lean default and NanoDa kernels.
- `lake env lean scripts/Audit.lean` enforces a whole-library/Solution dependency audit: **115 declarations**, only `propext`, `Classical.choice`, and `Quot.sound`. The audit is reproduced by the package generator.
- Static checks confirm complete target signatures agree in library, Challenge and Solution; copied definitions agree; only Challenge contains placeholders.
- With the pinned NumPy 2.3.5 / SciPy 1.17.0 environment: **7,329** exhaustive minor/assignment comparisons, **300** shifted higher-rank comparisons, **606** exact rational switches, and the mandatory-column dual fixture pass. All **1,728** regression LP branches pass exact rational primal feasibility, dual signs, stationarity and zero-gap replay; the optimum is 4.
- Independent exact completion checks cover **936** supports, **601** rank-valid supports, **833** missing maximal minors, **32,481** equality-of-optimal-family comparisons and **64,962** literal sparse/finite circuit comparisons. Uncapped rational basis enumeration returns 3/2 on the rank-one fixture after 924 bases and zero on the full-rank fixture; its two LP edge cases pass.
- Metadata schema, PDF and deterministic archive validation are performed after refresh. Palomar registry submission and independent human review are not claimed.

Build and machine-readable evidence are retained in disk scratch under `~/.local/state/agent-scratch/phylogenetic-pr-integration/stiefel-regression/` (successful build/audit batch 3519 and refreshed batch 3520, `comparator.log`, `full-audit.log`, `target-fidelity.json`, `source-audit.log`, `exact-checks.log`, `completion-checks.log`). The refreshed eight-page PDF has no overfull boxes or undefined references; all pages were visually inspected. Metadata validates against the official v0.4 schema, and the deterministic archive and both SHA-256 manifests pass integrity checks. Build products are excluded from the source archive.

## Literature and duplicate check

The [Fink–Rincón paper](https://arxiv.org/html/1305.6329v3) supplies established Stiefel/matching and initial-matroid background; this package does not claim those characterizations as new. [Miura–Yoshida (2023)](https://doi.org/10.1007/s41884-023-00098-w) treats Gaussian-mixture limits. [Akian–Gaubert–Qi–Saadi (2023)](https://arxiv.org/pdf/2106.01930), equation (2), minimizes the maximum residual for hyperplanes. These do not provide the all-rank, arbitrary finite-data sum-distance construction reviewed here. No complete published resolution was identified in the checked sources. The catalogue contains one canonical package for this question; PR #180 addresses a distinct hardness result and is complementary rather than a duplicate.

## Credits

The original research team wrote the mathematical draft, Lean scripts and exact computational checks. The integration review independently compared the source, manuscript and formal statements, repaired compatibility and generation errors, ran the pinned toolchain, independent kernels and rational checks, and refreshed the documentation and bundle. Work was performed through OpenAI Codex; no source author was contacted and no human endorsement is implied.
